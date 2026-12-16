#!/usr/bin/env python3
"""The EVM verifier of leanSPHINCS, its artifacts, test vectors, and measured gas.

    python3 evm/gen.py                   generates asm/, bytecode/, src/, test/ (needs pycryptodome + geas v0.3.3)
    python3 evm/gen.py --check-vectors   runs Foundry vector tests and checks live REVM gas against gas.json
    python3 evm/gen.py --measure         fits the exact 1,000-signature linear gas model and writes gas.json
    python3 scripts/check.py --write     writes all generated files (evm/ artifacts + formal/StatementsCheck.lean)

The scheme is sphincs.py's: hash values of 20 bytes, FORS of 17 trees of height 10, three layers of
trees of heights 5, 5 and 20 (bottom first) of WOTS+C keys of 40 chains of length 16 whose digits sum to 375,
messages of 40 bytes, signatures of 6,772 bytes. Every key and signature here is made and checked by sphincs.py,
run with pycryptodome's Keccak-256 and hashlib's SHAKE256 in place of its pure-Python sponge.

asm/main.eas is the standalone verifier runtime (`#pragma target "prague"`), assembled via asm/ctor.eas with
pinned `geas v0.3.3` into bytecode/leansphincs.hex (runtime) and bytecode/leansphincs_initcode.hex (creation
bytecode), with metadata and digests recorded in bytecode/leansphincs.json.

ABI:
    verify(bytes calldata pk, bytes calldata message, bytes calldata sig) external pure returns (bool)

- `pk` is the 40-byte public key `P || root` (20-byte public seed + 20-byte top Merkle root).
- `message` is the 40-byte message.
- `sig` is the 6,772-byte signature.
- Invalid inputs (wrong `pk`, `message`, or `sig` length, off-sum codeword, or root mismatch) return ABI `false`
  (32 zero bytes).
- Malformed calldata (non-zero `callvalue`, wrong selector, overflowing or truncated ABI offsets/lengths, or
  non-canonical offsets for valid 40/40/6,772 lengths) reverts.
- Both standard ABI-padded calls (7,108 bytes) and exact unpadded signature calls (7,096 bytes) are accepted,
  as well as extra trailing bytes past `0x144 + 6772`.

src/ provides typed Solidity wrappers for consumers:
- src/ILeanSphincs.sol: pure external interface matching bytecode/leansphincs.hex
- src/LeanSphincs.sol: internal library pinning RUNTIME_CODEHASH
- src/LeanSphincsDeployer.sol: CREATE / CREATE2 deployer embedding initcode and verifying extcodehash

The verifier's gas is measured on Prague for a warm call from a contract (a cold account adds 2,500):
a call whose three digit sums are T has constant cost plus a per-bit ordering cost in Merkle pairs and a per-digit
cost in the WOTS+C chain ladder, so `--measure` runs it on GAS_SAMPLE signatures, fits the exact integer costs
(verifying zero residual on every sample), and maximizes over all valid Merkle indices and WOTS+C digit vectors
summing to T to obtain the exact worst-case upper bound (gas.json). Any other call stops earlier (reverts upfront
on malformed calldata, returns false immediately for wrong length, or returns false before the chains of the first
layer whose sum is not T), so the bound holds for every input.
"""

from fractions import Fraction
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "scripts")]
import scheme
import sphincs

GEAS_VERSION = "v0.3.3"
EVM_VERSION = "prague"
ABI_SIG = "verify(bytes,bytes,bytes)"
ABI_FULL = f"{ABI_SIG}(bool)"

calls = 0       # the Keccak-256 calls sphincs.py has made


def H(data):
    return keccak.new(digest_bits=256, data=data).digest()


def counted(data):
    global calls
    calls += 1
    return H(data)


# sphincs.py's two sponges, fast: its functions look these names up at every call
sphincs.keccak256 = counted
sphincs.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)

N, K, A, V, W, T, LAYERS = sphincs.N, sphincs.K, sphincs.A, sphincs.V, sphincs.W, sphincs.T, sphincs.LAYERS    # the layers bottom first
assert (N, K, A, V, W, T, LAYERS[::-1], sphincs.MSG_LEN, sphincs.SIG) == (scheme.N, scheme.FORS_TREES, scheme.FORS_HEIGHT,
    scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM, scheme.LAYERS, scheme.MESSAGE, scheme.SIZE)

SELECTOR_BYTES = H(ABI_SIG.encode())[:4]
SELECTOR_HEX = "0x" + SELECTOR_BYTES.hex()


def foundry_config():
    """Returns `(solc_version, evm_version)` pinned in evm/foundry.toml."""
    text = open(os.path.join(HERE, "foundry.toml")).read()
    solc = re.search(r'^solc\s*=\s*"([^"]+)"', text, re.M).group(1)
    evm_ver = re.search(r'^evm_version\s*=\s*"([^"]+)"', text, re.M).group(1)
    return solc, evm_ver


def find_geas():
    """Finds pinned `geas v0.3.3`. Checks `$GEAS` strictly if set; otherwise PATH, evm/bin/geas-0.3.3, ~/go/bin/geas."""
    env = os.environ.get("GEAS")
    if env:
        if not (os.path.isfile(env) and os.access(env, os.X_OK)):
            raise RuntimeError(f"GEAS={env!r} is not an executable file")
        ver = geas_version(env)
        if ver != GEAS_VERSION:
            raise RuntimeError(f"GEAS={env!r} has version {ver!r}, expected {GEAS_VERSION!r}")
        return env
    candidates = [
        shutil.which("geas"),
        os.path.join(HERE, "bin", f"geas-{GEAS_VERSION.lstrip('v')}"),
        os.path.expanduser("~/go/bin/geas"),
    ]
    seen = []
    for cand in candidates:
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            ver = geas_version(cand)
            if ver == GEAS_VERSION:
                return cand
            seen.append(f"{cand} ({ver})")
    detail = f" (found wrong versions: {', '.join(seen)})" if seen else ""
    raise RuntimeError(
        f"`geas` {GEAS_VERSION} not found{detail}; install with "
        f"`go install github.com/fjl/geas/cmd/geas@{GEAS_VERSION}` or set GEAS"
    )


def geas_version(geas):
    """Version string reported by `geas -h`."""
    out = subprocess.run([geas, "-h"], capture_output=True, text=True)
    m = re.search(r"Version:\s*(\S+)", out.stdout + out.stderr)
    return m.group(1) if m else "unknown"


def format_eas(geas, source):
    """Formats a `.eas` source with `geas -f` and ensures `geas -f -check` passes."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "tmp.eas")
        open(path, "w").write(source)
        fmt = subprocess.run([geas, "-f", "-w", "tmp.eas"], cwd=tmp, capture_output=True, text=True)
        assert fmt.returncode == 0, f"geas -f failed:\n{fmt.stdout}{fmt.stderr}"
        chk = subprocess.run([geas, "-f", "-check", "tmp.eas"], cwd=tmp, capture_output=True, text=True)
        assert chk.returncode == 0, f"geas -f -check failed:\n{chk.stdout}{chk.stderr}"
        return open(path).read()


def assemble_sources(geas, main_eas, ctor_eas):
    """Checks formatting + stack safety and assembles `(runtime_bytes, initcode_bytes)` from `.eas` sources."""
    with tempfile.TemporaryDirectory() as tmp:
        open(os.path.join(tmp, "main.eas"), "w").write(main_eas)
        open(os.path.join(tmp, "ctor.eas"), "w").write(ctor_eas)
        for name in ("main.eas", "ctor.eas"):
            chk = subprocess.run([geas, "-f", "-check", name], cwd=tmp, capture_output=True, text=True)
            assert chk.returncode == 0, f"geas -f -check failed on {name}:\n{chk.stdout}{chk.stderr}"
        rt = subprocess.run([geas, "-a", "-bin", "main.eas"], cwd=tmp, capture_output=True)
        assert rt.returncode == 0, f"geas assemble main.eas failed:\n{rt.stderr.decode()}"
        ic = subprocess.run([geas, "-a", "-bin", "ctor.eas"], cwd=tmp, capture_output=True)
        assert ic.returncode == 0, f"geas assemble ctor.eas failed:\n{ic.stderr.decode()}"
        assert ic.stdout.endswith(rt.stdout), "initcode does not end with exact runtime bytecode"
        return rt.stdout, ic.stdout


def ones(lane, count):
    """`count` ones, one at the bottom of each lane of `lane` bits."""
    return sum(1 << (lane * i) for i in range(count))


def swar_params():
    """Shared SWAR lane-summation parameters used by both `main_eas_source()` and `digit_sum4()`."""
    return (
        256 - 4 * V,                 # shift_in (96)
        ones(8, V // 2) * 0x0f,      # mask_nibble
        ones(16, V // 4) * 0xff,     # mask_byte
        ones(16, V // 4),            # mul_sum16
        4 * V - 16,                  # shift_out (144)
    )


def digit_sum4():
    """The sum of the 40 digits of 4 bits, the first 160 bits of the word `digits`, in lanes: the Yul statements
    that set `d`, the Yul expression of the sum, and the same computation in Python, over 256-bit words.

    Shares `swar_params()` and mirrors the exact nibble-split SWAR sequence in `asm/main.eas`."""
    shift_in, m8, m16, one, top = swar_params()
    fold = ["let d := shr(%d, digits)" % shift_in,
            "let lo := and(d, %#x)" % m8,
            "let hi := and(shr(4, d), %#x)" % m8,
            "d := add(hi, lo)",
            "d := add(and(d, %#x), and(shr(8, d), %#x))" % (m16, m16)]

    def py(digits):
        word = (1 << 256) - 1
        d = digits >> shift_in
        lo = d & m8
        hi = (d >> 4) & m8
        d = (hi + lo) & word
        d = ((d & m16) + ((d >> 8) & m16)) & word
        return (((d * one) & word) >> top) & 0xffff
    return fold, "and(shr(%d, mul(d, %#x)), 0xffff)" % (top, one), py


def digit_patterns():
    """Words to check the sum of the digits on."""
    tail = (1 << (256 - 4 * V)) - 1
    code = ~tail & ((1 << 256) - 1)
    bases = [0, code, sum(15 << (252 - 4 * i) for i in range(0, V, 2))] + [int.from_bytes(H(bytes([i])), "big") for i in range(2)]
    for base in bases:
        for word in (base & code, (base & code) | tail):
            for at in range(248, 248 - 4 * V, -8):
                for xy in range(256):
                    yield (word & ~(255 << at)) | (xy << at)
    for i in range(4096):
        yield int.from_bytes(H(b"digits" + i.to_bytes(4, "big")), "big")


def ctor_eas_source():
    """Minimal non-payable 18-byte Prague constructor for the standalone leanSPHINCS verifier."""
    return f""";;; Minimal non-payable Prague constructor for the leanSPHINCS verifier (generated by evm/gen.py).

#pragma target "{EVM_VERSION}"

    ;; Reject non-zero callvalue.
    callvalue          ; [val]
    jumpi @do_revert   ; []

    ;; Copy and return runtime code.
    push len(code)     ; [len]
    dup1               ; [len, len]
    push @code         ; [offset, len, len]
    push 0             ; [dest, offset, len, len]
    codecopy           ; [len]
    push 0             ; [ptr, len]
    return             ; []

do_revert:             ; []
    push 0             ; [0]
    push 0             ; [0, 0]
    revert             ; []

#bytes code: .assemble("main.eas")
"""


def main_eas_source():
    """Standalone Geas verifier runtime (`#pragma target "prague"`), generated from scheme parameters."""
    assert (N, K, A, V, W, T, LAYERS) == (20, 17, 10, 40, 16, 375, (5, 5, 20))
    assert sphincs.MSG_LEN == 40 and len(sphincs.FRAME) == 20 and sphincs.SIG == 6772

    ad = N
    pl = N + 22
    aw = pl - 32
    pl1 = pl + N
    step_len = pl + N
    enc_len = step_len + 4
    node_len = pl + 2 * N
    leaf = 0x60
    leaf_aw = leaf + aw
    leaf_out = leaf + pl
    fors_pk_len = pl + K * N
    wots_pk_len = pl + V * N
    wots_buf = 0x3c0
    wots_bytes = V * N
    assert leaf_out + (V - 1) * N + 32 <= wots_buf

    at_fors = N
    fors_tree_bytes = (A + 1) * N
    at_l0_wots = at_fors + K * fors_tree_bytes
    at_l0_path = at_l0_wots + 4 + V * N
    at_l1_wots = at_l0_path + LAYERS[0] * N
    at_l1_path = at_l1_wots + 4 + V * N
    at_l2_wots = at_l1_path + LAYERS[1] * N
    at_l2_path = at_l2_wots + 4 + V * N
    assert at_l2_path + LAYERS[2] * N == sphincs.SIG

    frame_word = int.from_bytes(sphincs.FRAME.ljust(32, bytes(1)), "big")
    swar_shift_in, mask_nibble, mask_byte, mul_sum16, swar_shift_out = swar_params()
    digest_len = 3 * N + len(sphincs.FRAME) + sphincs.MSG_LEN
    md = (K * A + 7) // 8
    tree_bits, leaf_bits = sum(LAYERS[1:]), LAYERS[0]
    tb, lb = (tree_bits + 7) // 8, (leaf_bits + 7) // 8
    tree_shift = 256 - 8 * (md + tb)
    leaf_shift = 256 - 8 * (md + tb + lb)

    fors_calls = "    %fors_tree_0\n" + "".join(f"    %fors_tree({c})\n" for c in range(1, K))
    wots_calls = "    %wots_inline_even_0\n    %wots_inline_odd(1, 0)\n" + "".join(
        f"    %wots_inline_pair({k})\n" for k in range(1, V // 2)
    )
    fors_levels = "".join(
        f"""    ;; Level {z}: t' = t >> 1, ADRS = b{z} | t'
    %merkle_pair($base_off + {z * N}) ; [t', b9..b0]
    dup1                              ; [t', t', b9..b0]
    dup{12 - z}                       ; [b{z}, t', t', b9..b0]
    or                                ; [adrs, t', b9..b0]
    %adrs_and_hash                    ; [h, t', b9..b0]

"""
        for z in range(1, A)
    )
    path5_levels = "".join(
        f"    %merkle_level({z}, CD_SIG + $path_at + {(z - 1) * N})\n" for z in range(1, LAYERS[0])
    ) + f"    %path_last_level({LAYERS[0]}, CD_SIG + $path_at + {(LAYERS[0] - 1) * N})"
    path20_levels = (
        "".join(f"    %merkle_level({z}, CD_SIG + $path_at + {(z - 1) * N})\n" for z in range(1, 13))
        + "".join(f"    %merkle_level_byte({z}, CD_SIG + $path_at + {(z - 1) * N})\n" for z in range(13, LAYERS[2]))
        + f"    %path_last_level({LAYERS[2]}, CD_SIG + $path_at + {(LAYERS[2] - 1) * N})"
    )
    ladder_steps = "".join(f"    %inline_step({j})\n" for j in range(W - 1))
    rel_offsets = [3, 12] + [12 + 10 * j for j in range(1, W - 1)]
    rel_table_word = sum(off << (248 - 8 * idx) for idx, off in enumerate(rel_offsets))

    return f""";;; leanSPHINCS standalone EVM verifier (generated by evm/gen.py).
;;;
;;; Scheme: {scheme.BITS} bits (hash values of {N} bytes), layers = ({", ".join(map(str, LAYERS))}) bottom-first (H = {sum(LAYERS)}),
;;; FORS: K = {K} trees of height A = {A},
;;; WOTS+C: V = {V} chains of length W = {W} with target digit sum T = {T},
;;; {sphincs.MSG_LEN}-byte messages, {sphincs.SIG}-byte signatures, {scheme.VERIFY_CALLS} keccak256 calls.
;;;
;;; ABI:
;;;   {ABI_FULL}
;;;
;;; Calldata layout (canonical):
;;;   0x00..0x04   selector    .selector("{ABI_SIG}")
;;;   0x04..0x24   pk offset   0x60 (points to 0x64)
;;;   0x24..0x44   msg offset  0xc0 (points to 0xc4)
;;;   0x44..0x64   sig offset  0x120 (points to 0x124)
;;;   0x64..0x84   pk length   40 (other valid-ABI lengths return false)
;;;   0x84..0xac   pk          P ({N} B at 0x84) || root ({N} B at 0x98), padded to 64 B
;;;   0xc4..0xe4   msg length  40 (other valid-ABI lengths return false)
;;;   0xe4..0x10c  message     m0 (32 B at 0xe4) || m1 ({sphincs.MSG_LEN - 32} B at 0x104), padded to 64 B
;;;   0x124..0x144 sig length  {sphincs.SIG} (other valid-ABI lengths return false)
;;;   0x144..      sig         R ({N}) || FORS ({K * fors_tree_bytes}) || 3 x (WOTS+C ({4 + V * N}) || path)
;;;
;;; Invalid inputs (wrong pk/message/sig length, off-sum codeword, or root mismatch)
;;; return ABI `false` (32 zero bytes). Malformed calldata, non-zero callvalue, or
;;; non-canonical offsets for valid 40/40/{sphincs.SIG} lengths revert.
;;; Both standard ABI-padded calls ({scheme.CALLDATA} B) and exact unpadded signature calls
;;; ({scheme.CALLDATA_HEAD + sphincs.SIG} B) are accepted, as well as extra trailing bytes.
;;;
;;; Memory layout:
;;;   0x00..0x13: P ({N} bytes)
;;;   {aw:#04x}..{pl - 1:#04x}: P[10..19] (10 bytes) || ADRS (22 bytes)
;;;               {ad:#04x}: layer (1B), {ad + 1:#04x}..{ad + 8:#04x}: tree (8B), {ad + 9:#04x}: typ (1B),
;;;               {ad + 10:#04x}..{ad + 13:#04x}: keypair (4B), {ad + 14:#04x}..{ad + 17:#04x}: word2 (4B), {ad + 18:#04x}..{ad + 21:#04x}: word3 (4B)
;;;   {pl:#04x}..{pl1 - 1:#04x}: payload slot 0 ({N} bytes); 1-node hash length = {step_len:#04x} ({step_len}B)
;;;   {pl1:#04x}..{node_len - 1:#04x}: payload slot 1 ({N} bytes); 2-node hash length = {node_len:#04x} ({node_len}B)
;;;               (encoding hash length = {enc_len:#04x} ({enc_len}B): {pl1:#04x}..{pl1 + 3:#04x} holds 4-byte counter)
;;;   {node_len:#04x}..0x5f: scratch overrun room (mstore at {pl1:#04x} ends at {pl1 + 31:#04x} < {leaf:#04x})
;;;   {leaf:#04x}..{leaf_out + (V - 1) * N + 31:#04x}: LEAF/ROOTS buffer: P at {leaf:#04x}, ADRS at {leaf_aw:#04x}, outputs from {leaf_out:#04x}
;;;               FORS_ROOTS hashes {fors_pk_len} bytes ({fors_pk_len:#x}); WOTS_PK hashes {wots_pk_len} bytes ({wots_pk_len:#x})
;;;   {wots_buf:#04x}..{wots_buf + wots_bytes - 1:#04x}: WOTS chain-start copy buffer ({V} * {N} = {wots_bytes} bytes)

#pragma target "{EVM_VERSION}"

;;; ----------------------------------------------------------------------------
;;; CONSTANTS ------------------------------------------------------------------
;;; ----------------------------------------------------------------------------

#define SEL_VERIFY = .selector("{ABI_SIG}")

;;; Expected argument lengths (bytes).
#define PK_BYTES = {2 * N}
#define MSG_BYTES = {sphincs.MSG_LEN}
#define SIG_BYTES = {sphincs.SIG}

;;; Canonical calldata offsets.
#define CD_PK = 0x84          ; P (20 B)
#define CD_ROOT = 0x98        ; root (20 B)
#define CD_MSG = 0xe4         ; message (40 B)
#define CD_SIG = {scheme.CALLDATA_HEAD:#x}        ; signature ({sphincs.SIG} B)

;;; Scratch memory offsets and keccak256 input lengths.
#define MEM_ADRS = {aw:#04x}       ; mstore target for P[10..19] || ADRS (32 B)
#define MEM_ADRS_CHAIN_LO = {ad + 17:#04x} ; low byte of ADRS word2 (chain / tree height)
#define MEM_ADRS_STEP_LO = {ad + 21:#04x} ; low byte of ADRS word3 (step / tree index)
#define MEM_PAYLOAD_0 = {pl:#04x}  ; 20 B payload slot 0
#define MEM_PAYLOAD_1 = {pl1:#04x} ; 20 B payload slot 1 (or 4 B WOTS+C counter)
#define HASH_LEN_STEP = {step_len:#04x}  ; P || ADRS || 1 node ({step_len} B)
#define HASH_LEN_ENC = {enc_len:#04x}   ; P || ADRS || msg || counter ({enc_len} B)
#define HASH_LEN_NODE = {node_len:#04x}  ; P || ADRS || 2 nodes ({node_len} B)

;;; Leaf / roots aggregation buffer and WOTS chain-start copy buffer.
#define MEM_LEAF_BUF = {leaf:#04x}   ; P || ADRS || outputs
#define MEM_LEAF_ADRS = {leaf_aw:#04x} ; P[10..19] || ADRS inside leaf buffer
#define MEM_LEAF_OUT = {leaf_out:#04x}  ; first 20 B output slot inside leaf buffer
#define FORS_PK_LEN = {fors_pk_len}     ; P || ADRS || {K} FORS roots
#define WOTS_PK_LEN = {wots_pk_len}     ; P || ADRS || {V} WOTS chain ends
#define MEM_WOTS_BUF = {wots_buf:#04x} ; copied {V} * {N} B WOTS chain starts
#define WOTS_BYTES = {wots_bytes}      ; {V} * {N}

;;; ADRS type tags (byte 0x1d, shifted into bit position 96 of the 32 B ADRS word).
#define TYP_WOTS_PK = {sphincs.WOTS_PK} << 96
#define TYP_TREE = {sphincs.TREE} << 96
#define TYP_FORS_TREE = {sphincs.FORS_TREE} << 96
#define TYP_FORS_ROOTS = {sphincs.FORS_ROOTS} << 96
#define TYP_ENCODING = {sphincs.ENCODING} << 96

;;; SWAR WOTS+C digit-sum constants (40 nibbles, target sum T = {T}).
#define WOTS_TARGET_SUM = {T}
#define MASK_NIBBLE = {mask_nibble:#042x}
#define MASK_BYTE = {mask_byte:#042x}
#define MUL_SUM16 = {mul_sum16:#042x}

;;; Digest domain frame: 0x00 || {len(sphincs.CONTEXT):#04x} || "{sphincs.CONTEXT.decode()}" ({len(sphincs.FRAME)} bytes, left-aligned).
#define FRAME_WORD = {frame_word:#066x}

;;; Signature byte offsets (relative to CD_SIG).
#define SIG_FORS = {at_fors}
#define SIG_L0_WOTS = {at_l0_wots}
#define SIG_L0_PATH = {at_l0_path}
#define SIG_L1_WOTS = {at_l1_wots}
#define SIG_L1_PATH = {at_l1_path}
#define SIG_L2_WOTS = {at_l2_wots}
#define SIG_L2_PATH = {at_l2_path}

;;; Relative PC jump offsets for an inline 15-step WOTS fallthrough ladder:
;;;   pc(1B) + add(1B) + jump(1B) = 3B to step_0;
;;;   step_0 = 9B (uses push0); step_1..step_14 = 10B each (push1 j);
;;;   step_15 (fallthrough exit) is at offset 3 + 9 + 14*10 = 152 (< 256).
;;;   Bytes 0..15: [3, 12, 22, 32, 42, 52, 62, 72, 82, 92, 102, 112, 122, 132, 142, 152].
#define REL_TABLE = {rel_table_word:#066x}

;;; ----------------------------------------------------------------------------
;;; PROGRAM START: ABI DISPATCH AND VALIDATION ---------------------------------
;;; ----------------------------------------------------------------------------

    ;; Reject non-zero callvalue.
    callvalue                       ; [val]
    jumpi @do_revert                ; []

    ;; Require at least the 100-byte ABI head (selector + 3 dynamic offsets).
    calldatasize                    ; [cds]
    push 0x64                       ; [0x64, cds]
    gt                              ; [0x64 > cds]
    jumpi @do_revert                ; []

    ;; Match 4-byte function selector.
    push 0                          ; [0]
    calldataload                    ; [w0]
    push 224                        ; [224, w0]
    shr                             ; [sel]
    push SEL_VERIFY                 ; [SEL_VERIFY, sel]
    xor                             ; [diff]
    jumpi @do_revert                ; []

    ;; Fast-path check for canonical offsets (0x60, 0xc0, 0x120), valid lengths (40, 40, {sphincs.SIG}),
    ;; and calldatasize >= 0x144 + {sphincs.SIG}. Any mismatch falls back to @slow_validate.
    push CD_SIG + SIG_BYTES         ; [7096]
    calldatasize                    ; [cds, 7096]
    lt                              ; [cds < 7096]
    jumpi @slow_validate            ; []

    ;; Check canonical dynamic offsets (0x60, 0xc0, 0x120) and lengths (40, 40, {sphincs.SIG}).
    push 0x04                       ; [0x04]
    calldataload                    ; [pk_off]
    push 0x60                       ; [0x60, pk_off]
    xor                             ; [d0]

    push 0x24                       ; [0x24, d0]
    calldataload                    ; [msg_off, d0]
    push 0xc0                       ; [0xc0, msg_off, d0]
    xor                             ; [d1, d0]
    or                              ; [bad]

    push 0x44                       ; [0x44, bad]
    calldataload                    ; [sig_off, bad]
    push 0x120                      ; [0x120, sig_off, bad]
    xor                             ; [d2, bad]
    or                              ; [bad]

    push 0x64                       ; [0x64, bad]
    calldataload                    ; [pk_len, bad]
    push PK_BYTES                   ; [40, pk_len, bad]
    xor                             ; [d3, bad]
    or                              ; [bad]

    push 0xc4                       ; [0xc4, bad]
    calldataload                    ; [msg_len, bad]
    push MSG_BYTES                  ; [40, msg_len, bad]
    xor                             ; [d4, bad]
    or                              ; [bad]

    push 0x124                      ; [0x124, bad]
    calldataload                    ; [sig_len, bad]
    push SIG_BYTES                  ; [6772, sig_len, bad]
    xor                             ; [d5, bad]
    or                              ; [bad]
    jumpi @slow_validate            ; []

;;; ----------------------------------------------------------------------------
;;; 1. MESSAGE DIGEST ----------------------------------------------------------
;;; ----------------------------------------------------------------------------

    ;; Assemble keccak256(R | P | root | 0x00 | {len(sphincs.CONTEXT)} | context | m) at memory 0x00..0x77.
    push CD_SIG                     ; [0x144]
    calldataload                    ; [R]
    push 0                          ; [0, R]
    mstore                          ; []

    push CD_PK                      ; [0x84]
    calldataload                    ; [P_raw]
    dup1                            ; [P_raw, P_raw]
    push {N:#x}                     ; [0x14, P_raw, P_raw]
    mstore                          ; [P_raw]

    push CD_ROOT                    ; [0x98, P_raw]
    calldataload                    ; [root_raw, P_raw]
    push {2 * N:#x}                 ; [0x28, root_raw, P_raw]
    mstore                          ; [P_raw]

    push FRAME_WORD                 ; [FRAME_WORD, P_raw]
    push {3 * N:#x}                 ; [0x3c, FRAME_WORD, P_raw]
    mstore                          ; [P_raw]

    push CD_MSG                     ; [0xe4, P_raw]
    calldataload                    ; [m0, P_raw]
    push {3 * N + len(sphincs.FRAME):#x} ; [0x50, m0, P_raw]
    mstore                          ; [P_raw]

    push CD_MSG + 32                ; [0x104, P_raw]
    calldataload                    ; [m1_raw, P_raw]
    push {3 * N + len(sphincs.FRAME) + 32:#x} ; [0x70, m1_raw, P_raw]
    mstore                          ; [P_raw]

    push {digest_len:#x}            ; [0x78, P_raw]
    push 0                          ; [0, 0x78, P_raw]
    keccak256                       ; [d0, P_raw]

    ;; Store P at 0x00 and MEM_LEAF_BUF; tail = shl(176, shr(96, P_raw)) (P[10..19] || 0^22).
    swap1                           ; [P_raw, d0]
    dup1                            ; [P_raw, P_raw, d0]
    push 0                          ; [0, P_raw, P_raw, d0]
    mstore                          ; [P_raw, d0]
    dup1                            ; [P_raw, P_raw, d0]
    push MEM_LEAF_BUF               ; [0x60, P_raw, P_raw, d0]
    mstore                          ; [P_raw, d0]
    push {8 * (32 - N)}             ; [96, P_raw, d0]
    shr                             ; [P_raw>>96, d0]
    push 176                        ; [176, P_raw>>96, d0]
    shl                             ; [tail, d0]

    ;; Unpack tree ({tree_bits} bits) and leaf0 ({leaf_bits} bits) from d0.
    swap1                           ; [d0, tail]
    dup1                            ; [d0, d0, tail]
    push {tree_shift}               ; [48, d0, d0, tail]
    shr                             ; [d0>>48, d0, tail]
    push {(1 << tree_bits) - 1:#x}  ; [mask25, d0>>48, d0, tail]
    and                             ; [tree, d0, tail]
    swap1                           ; [d0, tree, tail]
    dup1                            ; [d0, d0, tree, tail]
    push {leaf_shift}               ; [40, d0, d0, tree, tail]
    shr                             ; [d0>>40, d0, tree, tail]
    push {(1 << leaf_bits) - 1:#x}  ; [0x1f, d0>>40, d0, tree, tail]
    and                             ; [leaf0, d0, tree, tail]
    swap1                           ; [d0, leaf0, tree, tail]

    ;; lay0 = tail | (tree << 104)
    dup3                            ; [tree, d0, leaf0, tree, tail]
    push 104                        ; [104, tree, d0, leaf0, tree, tail]
    shl                             ; [tree<<104, d0, leaf0, tree, tail]
    dup5                            ; [tail, tree<<104, d0, leaf0, tree, tail]
    or                              ; [lay0, d0, leaf0, tree, tail]
    swap1                           ; [d0, lay0, leaf0, tree, tail]

    ;; kp0 = lay0 | (leaf0 << 64)
    dup3                            ; [leaf0, d0, lay0, leaf0, tree, tail]
    push 64                         ; [64, leaf0, d0, lay0, leaf0, tree, tail]
    shl                             ; [leaf0<<64, d0, lay0, leaf0, tree, tail]
    dup3                            ; [lay0, leaf0<<64, d0, lay0, leaf0, tree, tail]
    or                              ; [kp0, d0, lay0, leaf0, tree, tail]

    ;; Write FORS_ROOTS ADRS at MEM_LEAF_ADRS.
    dup1                            ; [kp0, kp0, d0, lay0, leaf0, tree, tail]
    push TYP_FORS_ROOTS             ; [FORS_ROOTS, kp0, kp0, d0, lay0, leaf0, tree, tail]
    or                              ; [roots_adrs, kp0, d0, lay0, leaf0, tree, tail]
    push MEM_LEAF_ADRS              ; [0x6a, roots_adrs, kp0, d0, lay0, leaf0, tree, tail]
    mstore                          ; [kp0, d0, lay0, leaf0, tree, tail]

    ;; Precompute base_0 .. base_9 on stack: [base_9, ..., base_0, d0, kp0, lay0, leaf0, tree, tail]
    swap1                           ; [d0, kp0, lay0, leaf0, tree, tail]
    dup2                            ; [kp0, d0, kp0, lay0, leaf0, tree, tail]
    push TYP_FORS_TREE              ; [FORS_TREE, kp0, d0, kp0, lay0, leaf0, tree, tail]
    or                              ; [base_0, d0, kp0, lay0, leaf0, tree, tail]
    %next_fors_base                 ; [base_1, base_0, d0, ...]
    %next_fors_base                 ; [base_2, ...]
    %next_fors_base                 ; [base_3, ...]
    %next_fors_base                 ; [base_4, ...]
    %next_fors_base                 ; [base_5, ...]
    %next_fors_base                 ; [base_6, ...]
    %next_fors_base                 ; [base_7, ...]
    %next_fors_base                 ; [base_8, ...]
    %next_fors_base                 ; [base_9, ..., base_0, d0, kp0, lay0, leaf0, tree, tail]

;;; ----------------------------------------------------------------------------
;;; 2. FORS ({K} trees of height {A}) --------------------------------------------
;;; ----------------------------------------------------------------------------

{fors_calls}
    ;; Clean up precomputed FORS bases and d0.
    pop                             ; pop base_9
    pop                             ; pop base_8
    pop                             ; pop base_7
    pop                             ; pop base_6
    pop                             ; pop base_5
    pop                             ; pop base_4
    pop                             ; pop base_3
    pop                             ; pop base_2
    pop                             ; pop base_1
    pop                             ; pop base_0
    pop                             ; [kp0, lay0, leaf0, tree, tail]

    ;; Hash FORS public key ({fors_pk_len} bytes at MEM_LEAF_BUF).
    push FORS_PK_LEN                ; [382, kp0, lay0, leaf0, tree, tail]
    push MEM_LEAF_BUF               ; [0x60, 382, kp0, lay0, leaf0, tree, tail]
    keccak256                       ; [h0, kp0, lay0, leaf0, tree, tail]

;;; ----------------------------------------------------------------------------
;;; 3. HYPERTREE LAYER 0 (WOTS+C + height-{LAYERS[0]} path) -----------------------------
;;; ----------------------------------------------------------------------------

    ;; Call wots([sig_cd_off, wots_base, M, ret_pc]) -> [wots_pk]
    push @l0_after_wots             ; [@ret, h0, kp0, lay0, leaf0, tree, tail]
    swap2                           ; [kp0, h0, @ret, lay0, leaf0, tree, tail]
    push CD_SIG + SIG_L0_WOTS       ; [sig_off, kp0, h0, @ret, lay0, leaf0, tree, tail]
    jump @wots                      ; [sig_off, kp0, h0, @ret, lay0, leaf0, tree, tail]

l0_after_wots:                      ; [w0, lay0, leaf0, tree, tail]
    ;; path5(w0, leaf0, lay0 | TYP_TREE)
    swap1                           ; [lay0, w0, leaf0, tree, tail]
    push TYP_TREE                   ; [TREE, lay0, w0, leaf0, tree, tail]
    or                              ; [base0, w0, leaf0, tree, tail]
    swap2                           ; [leaf0, w0, base0, tree, tail]
    swap1                           ; [w0, leaf0, base0, tree, tail]
    %path5(SIG_L0_PATH)             ; [h1, tree, tail]

;;; ----------------------------------------------------------------------------
;;; 4. HYPERTREE LAYER 1 (WOTS+C + height-{LAYERS[1]} path) -----------------------------
;;; ----------------------------------------------------------------------------

    ;; tree1 = tree >> {LAYERS[1]}; leaf1 = tree & {(1 << LAYERS[1]) - 1:#x}
    swap1                           ; [tree, h1, tail]
    dup1                            ; [tree, tree, h1, tail]
    push {LAYERS[1]}                ; [5, tree, tree, h1, tail]
    shr                             ; [tree1, tree, h1, tail]
    swap1                           ; [tree, tree1, h1, tail]
    push {(1 << LAYERS[1]) - 1:#x}  ; [0x1f, tree, tree1, h1, tail]
    and                             ; [leaf1, tree1, h1, tail]

    ;; lay1 = tail | (1 << 168) | (tree1 << 104)
    dup2                            ; [tree1, leaf1, tree1, h1, tail]
    push 104                        ; [104, tree1, leaf1, tree1, h1, tail]
    shl                             ; [tree1<<104, leaf1, tree1, h1, tail]
    dup5                            ; [tail, tree1<<104, leaf1, tree1, h1, tail]
    or                              ; [t|tr1, leaf1, tree1, h1, tail]
    push 1 << 168                   ; [1<<168, t|tr1, leaf1, tree1, h1, tail]
    or                              ; [lay1, leaf1, tree1, h1, tail]

    ;; Call wots([sig_off, kp1, h1, @l1_after_wots]) -> [w1, leaf1, tree1, lay1, tail]
    swap3                           ; [h1, leaf1, tree1, lay1, tail]
    push @l1_after_wots             ; [@ret, h1, leaf1, tree1, lay1, tail]
    swap1                           ; [h1, @ret, leaf1, tree1, lay1, tail]
    dup3                            ; [leaf1, h1, @ret, leaf1, tree1, lay1, tail]
    push 64                         ; [64, leaf1, h1, @ret, leaf1, tree1, lay1, tail]
    shl                             ; [leaf1<<64, h1, @ret, leaf1, tree1, lay1, tail]
    dup6                            ; [lay1, leaf1<<64, h1, @ret, leaf1, tree1, lay1, tail]
    or                              ; [kp1, h1, @ret, leaf1, tree1, lay1, tail]
    push CD_SIG + SIG_L1_WOTS       ; [sig_off, kp1, h1, @ret, leaf1, tree1, lay1, tail]
    jump @wots                      ; [sig_off, kp1, h1, @ret, leaf1, tree1, lay1, tail]

l1_after_wots:                      ; [w1, leaf1, tree1, lay1, tail]
    ;; path5(w1, leaf1, lay1 | TYP_TREE)
    swap3                           ; [lay1, leaf1, tree1, w1, tail]
    push TYP_TREE                   ; [TREE, lay1, leaf1, tree1, w1, tail]
    or                              ; [base1, leaf1, tree1, w1, tail]
    swap2                           ; [tree1, leaf1, base1, w1, tail]
    swap3                           ; [w1, leaf1, base1, tree1, tail]
    %path5(SIG_L1_PATH)             ; [h2, tree1, tail]

;;; ----------------------------------------------------------------------------
;;; 5. HYPERTREE LAYER 2 (WOTS+C + height-{LAYERS[2]} path) ----------------------------
;;; ----------------------------------------------------------------------------

    ;; Since tree is {tree_bits} bits, tree1 = tree >> {LAYERS[1]} is already {LAYERS[2]}-bit leaf2, and tree2 = 0.
    ;; lay2 = tail | (2 << 168)
    swap2                           ; [tail, leaf2, h2]
    push 2 << 168                   ; [2<<168, tail, leaf2, h2]
    or                              ; [lay2, leaf2, h2]
    swap2                           ; [h2, leaf2, lay2]

    ;; Call wots([sig_off, kp2, h2, @l2_after_wots]) -> [w2, leaf2, lay2]
    push @l2_after_wots             ; [@ret, h2, leaf2, lay2]
    swap1                           ; [h2, @ret, leaf2, lay2]
    dup3                            ; [leaf2, h2, @ret, leaf2, lay2]
    push 64                         ; [64, leaf2, h2, @ret, leaf2, lay2]
    shl                             ; [leaf2<<64, h2, @ret, leaf2, lay2]
    dup5                            ; [lay2, leaf2<<64, h2, @ret, leaf2, lay2]
    or                              ; [kp2, h2, @ret, leaf2, lay2]
    push CD_SIG + SIG_L2_WOTS       ; [sig_off, kp2, h2, @ret, leaf2, lay2]
    jump @wots                      ; [sig_off, kp2, h2, @ret, leaf2, lay2]

l2_after_wots:                      ; [w2, leaf2, lay2]
    ;; path20(w2, leaf2, lay2 | TYP_TREE)
    swap2                           ; [lay2, leaf2, w2]
    push TYP_TREE                   ; [TREE, lay2, leaf2, w2]
    or                              ; [base2, leaf2, w2]
    swap2                           ; [w2, leaf2, base2]
    %path20(SIG_L2_PATH)            ; [h_root]

;;; ----------------------------------------------------------------------------
;;; 6. FINAL ROOT CHECK --------------------------------------------------------
;;; ----------------------------------------------------------------------------

    ;; Compare the top {N} bytes of h_root with calldata root (at CD_ROOT = 0x98) branchlessly.
    push CD_ROOT                    ; [0x98, h_root]
    calldataload                    ; [root_raw, h_root]
    xor                             ; [diff]
    push {8 * (32 - N)}             ; [96, diff]
    shr                             ; [diff>>96]
    iszero                          ; [ok]
    push 0                          ; [0, ok]
    mstore                          ; []
    push 32                         ; [32]
    push 0                          ; [0, 32]
    return                          ; []

;;; ----------------------------------------------------------------------------
;;; WOTS+C SUBROUTINE ({V} chains with inline relative-PC fallthrough ladders) --
;;; ----------------------------------------------------------------------------
;;;
;;; Input stack:  [sig_off, wots_base, M, ret_pc, ...]
;;; Output stack: [wots_pk, ...] (or jumps to @return_false on bad digit sum)

wots:                               ; [sig_off, wots_base, M, ret_pc, ...]
    ;; 1. Encode message + 4-byte counter -> digits.
    dup2                            ; [wots_base, sig_off, wots_base, M, ret_pc, ...]
    push TYP_ENCODING               ; [ENC, wots_base, sig_off, wots_base, M, ret_pc, ...]
    or                              ; [enc_adrs, sig_off, wots_base, M, ret_pc, ...]
    push MEM_ADRS                   ; [0x0a, enc_adrs, sig_off, wots_base, M, ret_pc, ...]
    mstore                          ; [sig_off, wots_base, M, ret_pc, ...]

    swap2                           ; [M, wots_base, sig_off, ret_pc, ...]
    push MEM_PAYLOAD_0              ; [0x2a, M, wots_base, sig_off, ret_pc, ...]
    mstore                          ; [wots_base, sig_off, ret_pc, ...]

    dup2                            ; [sig_off, wots_base, sig_off, ret_pc, ...]
    calldataload                    ; [ctr_word, wots_base, sig_off, ret_pc, ...]
    push MEM_PAYLOAD_1              ; [0x3e, ctr_word, wots_base, sig_off, ret_pc, ...]
    mstore                          ; [wots_base, sig_off, ret_pc, ...]

    push HASH_LEN_ENC               ; [0x42, wots_base, sig_off, ret_pc, ...]
    push 0                          ; [0, 0x42, wots_base, sig_off, ret_pc, ...]
    keccak256                       ; [digits, wots_base, sig_off, ret_pc, ...]

    ;; 2. Write WOTS_PK address at MEM_LEAF_ADRS and CHAIN address at MEM_ADRS.
    swap1                           ; [wots_base, digits, sig_off, ret_pc, ...]
    dup1                            ; [wots_base, wots_base, digits, sig_off, ret_pc, ...]
    push TYP_WOTS_PK                ; [WOTS_PK, wots_base, wots_base, digits, sig_off, ret_pc, ...]
    or                              ; [pk_adrs, wots_base, digits, sig_off, ret_pc, ...]
    push MEM_LEAF_ADRS              ; [0x6a, pk_adrs, wots_base, digits, sig_off, ret_pc, ...]
    mstore                          ; [wots_base, digits, sig_off, ret_pc, ...]
    push MEM_ADRS                   ; [0x0a, wots_base, digits, sig_off, ret_pc, ...]
    mstore                          ; [digits, sig_off, ret_pc, ...]

    ;; 3. Split digits into lo (odd nibbles) and hi (even nibbles).
    push {swar_shift_in}            ; [96, digits, sig_off, ret_pc, ...]
    shr                             ; [d, sig_off, ret_pc, ...]
    dup1                            ; [d, d, sig_off, ret_pc, ...]
    push MASK_NIBBLE                ; [M1, d, d, sig_off, ret_pc, ...]
    and                             ; [lo, d, sig_off, ret_pc, ...]
    swap1                           ; [d, lo, sig_off, ret_pc, ...]
    push 4                          ; [4, d, lo, sig_off, ret_pc, ...]
    shr                             ; [d>>4, lo, sig_off, ret_pc, ...]
    push MASK_NIBBLE                ; [M1, d>>4, lo, sig_off, ret_pc, ...]
    and                             ; [hi, lo, sig_off, ret_pc, ...]

    ;; SWAR digit-sum check: require sum of all 40 nibbles == WOTS_TARGET_SUM ({T}).
    dup2                            ; [lo, hi, lo, sig_off, ret_pc, ...]
    dup2                            ; [hi, lo, hi, lo, sig_off, ret_pc, ...]
    add                             ; [a, hi, lo, sig_off, ret_pc, ...]
    dup1                            ; [a, a, hi, lo, sig_off, ret_pc, ...]
    push MASK_BYTE                  ; [M2, a, a, hi, lo, sig_off, ret_pc, ...]
    and                             ; [a0, a, hi, lo, sig_off, ret_pc, ...]
    swap1                           ; [a, a0, hi, lo, sig_off, ret_pc, ...]
    push 8                          ; [8, a, a0, hi, lo, sig_off, ret_pc, ...]
    shr                             ; [a>>8, a0, hi, lo, sig_off, ret_pc, ...]
    push MASK_BYTE                  ; [M2, a>>8, a0, hi, lo, sig_off, ret_pc, ...]
    and                             ; [a1, a0, hi, lo, sig_off, ret_pc, ...]
    add                             ; [b, hi, lo, sig_off, ret_pc, ...]
    push MUL_SUM16                  ; [MUL, b, hi, lo, sig_off, ret_pc, ...]
    mul                             ; [prod, hi, lo, sig_off, ret_pc, ...]
    push {swar_shift_out}           ; [144, prod, hi, lo, sig_off, ret_pc, ...]
    shr                             ; [sum_hi, hi, lo, sig_off, ret_pc, ...]
    push 0xffff                     ; [0xffff, sum_hi, hi, lo, sig_off, ret_pc, ...]
    and                             ; [sum, hi, lo, sig_off, ret_pc, ...]
    push WOTS_TARGET_SUM            ; [375, sum, hi, lo, sig_off, ret_pc, ...]
    xor                             ; [diff, hi, lo, sig_off, ret_pc, ...]
    jumpi @return_false             ; [hi, lo, sig_off, ret_pc, ...]

    ;; 4. Copy {wots_bytes} bytes of WOTS chain starts into MEM_WOTS_BUF ({wots_buf:#x}).
    swap2                           ; [sig_off, lo, hi, ret_pc, ...]
    push 4                          ; [4, sig_off, lo, hi, ret_pc, ...]
    add                             ; [sig_off+4, lo, hi, ret_pc, ...]
    push WOTS_BYTES                 ; [800, sig_off+4, lo, hi, ret_pc, ...]
    swap1                           ; [sig_off+4, 800, lo, hi, ret_pc, ...]
    push MEM_WOTS_BUF               ; [0x3c0, sig_off+4, 800, lo, hi, ret_pc, ...]
    calldatacopy                    ; [lo, hi, ret_pc, ...]

    ;; 5. Push hot constants directly on top:
    ;;    [REL_TABLE, HASH_LEN_STEP, MEM_PAYLOAD_0, MEM_ADRS_STEP_LO, lo, hi, ret_pc, ...]
    push MEM_ADRS_STEP_LO           ; [0x29, lo, hi, ret_pc, ...]
    push MEM_PAYLOAD_0              ; [0x2a, 0x29, lo, hi, ret_pc, ...]
    push HASH_LEN_STEP              ; [0x3e, 0x2a, 0x29, lo, hi, ret_pc, ...]
    push REL_TABLE                  ; [rel, 0x3e, 0x2a, 0x29, lo, hi, ret_pc, ...]

    ;; 6. Run all {V} chains in ascending order (0..{V - 1}).
{wots_calls}
    ;; Clean up hot constants and digit words.
    pop                             ; pop REL_TABLE
    pop                             ; pop HASH_LEN_STEP
    pop                             ; pop MEM_PAYLOAD_0
    pop                             ; pop MEM_ADRS_STEP_LO
    pop                             ; pop lo
    pop                             ; [ret_pc, ...]

    ;; 7. Hash WOTS_PK leaf ({wots_pk_len} bytes at MEM_LEAF_BUF) and return.
    push WOTS_PK_LEN                ; [842, ret_pc, ...]
    push MEM_LEAF_BUF               ; [0x60, 842, ret_pc, ...]
    keccak256                       ; [wots_pk, ret_pc, ...]
    swap1                           ; [ret_pc, wots_pk, ...]
    jump                            ; [wots_pk, ...]

;;; ----------------------------------------------------------------------------
;;; COLD PATHS -----------------------------------------------------------------
;;; ----------------------------------------------------------------------------

slow_validate:                      ; []
    ;; Cold path: validate all 3 dynamic `bytes` arguments against calldatasize.
    ;; Wrong pk/message/sig length returns false; non-canonical offsets for valid 40/40/{sphincs.SIG} revert.
    %check_bytes_arg(0x04)          ; [pk_len]
    push PK_BYTES                   ; [40, pk_len]
    xor                             ; [pk_bad]

    %check_bytes_arg(0x24)          ; [msg_len, pk_bad]
    push MSG_BYTES                  ; [40, msg_len, pk_bad]
    xor                             ; [msg_bad, pk_bad]
    or                              ; [bad1]

    %check_bytes_arg(0x44)          ; [sig_len, bad1]
    push SIG_BYTES                  ; [6772, sig_len, bad1]
    xor                             ; [sig_bad, bad1]
    or                              ; [any_len_bad]
    jumpi @return_false             ; []
    jump @do_revert                 ; []

return_false:                       ; [...]
    push 0                          ; [0, ...]
    push 0                          ; [0, 0, ...]
    mstore                          ; [...]
    push 32                         ; [32, ...]
    push 0                          ; [0, 32, ...]
    return                          ; [...]

do_revert:                          ; [...]
    push 0                          ; [0, ...]
    push 0                          ; [0, 0, ...]
    revert                          ; [...]

;;; ----------------------------------------------------------------------------
;;; MACROS ---------------------------------------------------------------------
;;; ----------------------------------------------------------------------------

;;; Validate dynamic `bytes` ABI argument at head offset slot `off_slot` (assumes calldatasize >= 0x64).
;;; Stack: [...] -> [len, ...]; reverts on out-of-bounds offset or truncated data.
#define %check_bytes_arg(off_slot) {{
    ;; Bounds-check offset: require off <= calldatasize - 0x24.
    push $off_slot                  ; [slot, ...]
    calldataload                    ; [off, ...]
    push 0x24                       ; [0x24, off, ...]
    calldatasize                    ; [cds, 0x24, off, ...]
    sub                             ; [max_off, off, ...]
    dup2                            ; [off, max_off, off, ...]
    gt                              ; [off > max_off, off, ...]
    jumpi @do_revert                ; [off, ...]

    ;; Load byte length at (off + 4) and require len <= calldatasize - (off + 36).
    push 4                          ; [4, off, ...]
    add                             ; [len_ptr, ...]
    dup1                            ; [len_ptr, len_ptr, ...]
    calldataload                    ; [len, len_ptr, ...]
    swap1                           ; [len_ptr, len, ...]
    push 32                         ; [32, len_ptr, len, ...]
    add                             ; [data_ptr, len, ...]
    calldatasize                    ; [cds, data_ptr, len, ...]
    sub                             ; [avail, len, ...]
    dup2                            ; [len, avail, len, ...]
    gt                              ; [len > avail, len, ...]
    jumpi @do_revert                ; [len, ...]
}}

;;; Advance precomputed FORS base address on stack: [base_z, ...] -> [base_(z+1), base_z, ...]
#define %next_fors_base {{
    dup1                            ; [base_z, base_z, ...]
    push 1 << 32                    ; [1<<32, base_z, base_z, ...]
    add                             ; [base_(z+1), base_z, ...]
}}

;;; Load sibling from calldata, order (left, right) by t & 1, and store to MEM_PAYLOAD_0 / MEM_PAYLOAD_1.
;;; Stack: [h, t, ...] -> [t, ...]
#define %merkle_order(cd_off) {{
    push $cd_off                    ; [off, h, t, ...]
    calldataload                    ; [sib, h, t, ...]
    push 1                          ; [1, sib, h, t, ...]
    dup4                            ; [t, 1, sib, h, t, ...]
    and                             ; [bit, sib, h, t, ...]
    jumpi @ordered                  ; [sib, h, t, ...]
    swap1                           ; [h, sib, t, ...]
ordered:                            ; [left, right, t, ...]
    push MEM_PAYLOAD_0              ; [0x2a, left, right, t, ...]
    mstore                          ; [right, t, ...]
    push MEM_PAYLOAD_1              ; [0x3e, right, t, ...]
    mstore                          ; [t, ...]
}}

;;; Order Merkle pair and advance index t := t >> 1. Stack: [h, t, ...] -> [t', ...]
#define %merkle_pair(cd_off) {{
    %merkle_order($cd_off)          ; [t, ...]
    push 1                          ; [1, t, ...]
    shr                             ; [t', ...]
}}

;;; Write ADRS at MEM_ADRS and hash {node_len}-byte internal node. Stack: [adrs, ...] -> [h', ...]
#define %adrs_and_hash {{
    push MEM_ADRS                   ; [0x0a, adrs, ...]
    mstore                          ; [...]
    push HASH_LEN_NODE              ; [0x52, ...]
    push 0                          ; [0, 0x52, ...]
    keccak256                       ; [h', ...]
}}

;;; Generic hypertree Merkle level (non-last): [h, t, base, ...] -> [h', t', base, ...]
#define %merkle_level(z, cd_off) {{
    %merkle_pair($cd_off)           ; [t', base, ...]
    dup2                            ; [base, t', base, ...]
    push $z << 32                   ; [z<<32, base, t', base, ...]
    or                              ; [base_z, t', base, ...]
    dup2                            ; [t', base_z, t', base, ...]
    or                              ; [adrs, t', base, ...]
    %adrs_and_hash                  ; [h', t', base, ...]
}}

;;; Hypertree Merkle level where high 3 bytes of word2 and word3 are already 0 (t' < 256):
;;; updates only bytes MEM_ADRS_CHAIN_LO (height z) and MEM_ADRS_STEP_LO (index t'). Saves 3 gas/level.
#define %merkle_level_byte(z, cd_off) {{
    %merkle_pair($cd_off)           ; [t', base, ...]
    push $z                         ; [z, t', base, ...]
    push MEM_ADRS_CHAIN_LO          ; [0x25, z, t', base, ...]
    mstore8                         ; [t', base, ...]
    dup1                            ; [t', t', base, ...]
    push MEM_ADRS_STEP_LO           ; [0x29, t', t', base, ...]
    mstore8                         ; [t', base, ...]
    push HASH_LEN_NODE              ; [0x52, t', base, ...]
    push 0                          ; [0, 0x52, t', base, ...]
    keccak256                       ; [h', t', base, ...]
}}

;;; Last level of a hypertree Merkle path (z = height): t' is always 0; consumes [h, t, base] -> [root].
#define %path_last_level(z, cd_off) {{
    %merkle_order($cd_off)          ; [t, base, ...]
    pop                             ; [base, ...]
    push $z << 32                   ; [z<<32, base, ...]
    or                              ; [adrs, ...]
    %adrs_and_hash                  ; [root, ...]
}}

;;; FORS tree body using precomputed b9..b0 on stack:
;;; Stack in:  [t, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0]
;;; Stack out: [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0]
#define %fors_tree_body(c, base_off) {{
    ;; Level 0: hash FORS secret leaf.
    push $base_off                  ; [off, t, b9..b0]
    calldataload                    ; [sk, t, b9..b0]
    push MEM_PAYLOAD_0              ; [0x2a, sk, t, b9..b0]
    mstore                          ; [t, b9..b0]
    dup1                            ; [t, t, b9..b0]
    dup12                           ; [b0, t, t, b9..b0]
    or                              ; [adrs, t, b9..b0]
    push MEM_ADRS                   ; [0x0a, adrs, t, b9..b0]
    mstore                          ; [t, b9..b0]
    push HASH_LEN_STEP              ; [0x3e, t, b9..b0]
    push 0                          ; [0, 0x3e, t, b9..b0]
    keccak256                       ; [h, t, b9..b0]

{fors_levels}    ;; Level {A} (last): t' is constant c
    %merkle_order($base_off + {A * N}) ; [t, b9..b0]
    pop                             ; [b9..b0]
    dup10                           ; [b0, b9..b0]
    push ({A} << 32) | $c           ; [adrs_lo, b0, b9..b0]
    or                              ; [adrs, b9..b0]
    %adrs_and_hash                  ; [root_c, b9..b0]
    push MEM_LEAF_OUT + ({N} * $c)  ; [out, root_c, b9..b0]
    mstore                          ; [b9..b0]
}}

#define %fors_tree_0 {{
    dup11                           ; [d0, b9..b0, d0]
    push {256 - A}                  ; [246, d0, b9..b0, d0]
    shr                             ; [t, b9..b0, d0]
    %fors_tree_body(0, CD_SIG + SIG_FORS)
}}

#define %fors_tree(c) {{
    dup11                           ; [d0, b9..b0, d0]
    push 256 - ({A} * ($c + 1))     ; [sh, d0, b9..b0, d0]
    shr                             ; [d0>>sh, b9..b0, d0]
    push {(1 << A) - 1:#x}          ; [0x3ff, d0>>sh, b9..b0, d0]
    and                             ; [idx, b9..b0, d0]
    push $c << {A}                  ; [c<<10, idx, b9..b0, d0]
    or                              ; [t, b9..b0, d0]
    %fors_tree_body($c, CD_SIG + SIG_FORS + ({fors_tree_bytes} * $c))
}}

;;; Inline 15-step WOTS chain fallthrough ladder (exact 9B + 14*10B + 1B = 150B).
;;; Stack at every step: [v, REL_TABLE, HASH_LEN_STEP, MEM_PAYLOAD_0, MEM_ADRS_STEP_LO, lo, hi, ...]
#define %inline_step(j) {{
    jumpdest                        ; [v, ...]
    push $j                         ; [j, v, ...]
    dup6                            ; [0x29, j, v, ...]
    mstore8                         ; [v, ...]
    dup4                            ; [0x2a, v, ...]
    mstore                          ; [...]
    dup2                            ; [0x3e, ...]
    push 0                          ; [0, 0x3e, ...]
    keccak256                       ; [v', ...]
}}

#define %inline_chain_ladder {{
{ladder_steps}    jumpdest                        ; [v_end, ...]
}}

;;; Inline WOTS chain i (even: digit from hi at dup8; odd: digit from lo at dup7).
;;; Stack: [REL_TABLE, HASH_LEN_STEP, MEM_PAYLOAD_0, MEM_ADRS_STEP_LO, lo, hi, ...]
#define %wots_inline_even_0 {{
    ;; Chain 0: MEM_ADRS_CHAIN_LO is already 0 from mstore(MEM_ADRS, wots_base).
    push MEM_WOTS_BUF               ; [src, ...]
    mload                           ; [v, ...]
    dup2                            ; [REL_TABLE, v, ...]
    dup8                            ; [hi, REL_TABLE, v, ...]
    push {32 - N}                   ; [12, hi, REL_TABLE, v, ...]
    byte                            ; [d, REL_TABLE, v, ...]
    byte                            ; [rel_off, v, ...]
    pc                              ; [pc, rel_off, v, ...]
    add                             ; [target, v, ...]
    jump                            ; [v, ...]
    %inline_chain_ladder            ; [v_end, ...]
    push MEM_LEAF_OUT               ; [out, v_end, ...]
    mstore                          ; [...]
}}

#define %wots_inline_even(i, k) {{
    push $i                         ; [i, ...]
    push MEM_ADRS_CHAIN_LO          ; [0x25, i, ...]
    mstore8                         ; [...]
    push MEM_WOTS_BUF + ({N} * $i)  ; [src, ...]
    mload                           ; [v, ...]
    dup2                            ; [REL_TABLE, v, ...]
    dup8                            ; [hi, REL_TABLE, v, ...]
    push {32 - N} + $k              ; [12+k, hi, REL_TABLE, v, ...]
    byte                            ; [d, REL_TABLE, v, ...]
    byte                            ; [rel_off, v, ...]
    pc                              ; [pc, rel_off, v, ...]
    add                             ; [target, v, ...]
    jump                            ; [v, ...]
    %inline_chain_ladder            ; [v_end, ...]
    push MEM_LEAF_OUT + ({N} * $i)  ; [out, v_end, ...]
    mstore                          ; [...]
}}

#define %wots_inline_odd(i, k) {{
    push $i                         ; [i, ...]
    push MEM_ADRS_CHAIN_LO          ; [0x25, i, ...]
    mstore8                         ; [...]
    push MEM_WOTS_BUF + ({N} * $i)  ; [src, ...]
    mload                           ; [v, ...]
    dup2                            ; [REL_TABLE, v, ...]
    dup7                            ; [lo, REL_TABLE, v, ...]
    push {32 - N} + $k              ; [12+k, lo, REL_TABLE, v, ...]
    byte                            ; [d, REL_TABLE, v, ...]
    byte                            ; [rel_off, v, ...]
    pc                              ; [pc, rel_off, v, ...]
    add                             ; [target, v, ...]
    jump                            ; [v, ...]
    %inline_chain_ladder            ; [v_end, ...]
    push MEM_LEAF_OUT + ({N} * $i)  ; [out, v_end, ...]
    mstore                          ; [...]
}}

#define %wots_inline_pair(k) {{
    %wots_inline_even(2 * $k, $k)
    %wots_inline_odd(2 * $k + 1, $k)
}}

;;; Height-{LAYERS[0]} Merkle path: consumes [h, leaf, base] -> [root].
#define %path5(path_at) {{
{path5_levels}
}}

;;; Height-{LAYERS[2]} Merkle path: consumes [h, leaf, base] -> [root].
;;; For z = 13..19, t' < 128 and level 12 already zeroed high 3 bytes of word2 and word3.
#define %path20(path_at) {{
{path20_levels}
}}
"""


def manifest_source(main_eas, ctor_eas, runtime, initcode):
    """Manifest JSON matching `evm/bytecode/leansphincs.json`."""
    obj = dict(
        verifier="LeanSphincs",
        assembler="geas",
        geas_version=GEAS_VERSION,
        evm_version=EVM_VERSION,
        byte_length=len(runtime),
        sha256=hashlib.sha256(runtime).hexdigest(),
        keccak256=H(runtime).hex(),
        initcode_byte_length=len(initcode),
        initcode_sha256=hashlib.sha256(initcode).hexdigest(),
        initcode_keccak256=H(initcode).hex(),
        main_eas_sha256=hashlib.sha256(main_eas.encode()).hexdigest(),
        ctor_eas_sha256=hashlib.sha256(ctor_eas.encode()).hexdigest(),
        selector=SELECTOR_HEX,
        abi=ABI_FULL,
        n=N,
        layers=list(LAYERS[::-1]),
        fors=[K, A],
        wots=[V, W, T],
        public_key_bytes=2 * N,
        message_bytes=sphincs.MSG_LEN,
        signature_bytes=sphincs.SIG,
    )
    return json.dumps(obj, indent=1) + "\n"


def interface_source():
    """Generated `evm/src/ILeanSphincs.sol`."""
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanSPHINCS: {scheme.BITS} bits (hash values of {N} bytes), layers {" + ".join(map(str, LAYERS[::-1]))} (top first),
// FORS {K}x{A}; WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.20;

/// @title ILeanSphincs
/// @notice Interface of the standalone leanSPHINCS verifier runtime (`evm/bytecode/leansphincs.hex`).
/// @dev `pk` is the {2 * N}-byte public key `P || root`; `message` is {sphincs.MSG_LEN} bytes; `sig` is {sphincs.SIG} bytes.
///      Invalid inputs (including wrong lengths for `pk`, `message`, or `sig`) return `false`.
///      Malformed calldata, non-zero `callvalue`, or non-canonical ABI offsets (anything other than
///      `0x60, 0xc0, 0x120`) for valid 40/40/{sphincs.SIG} lengths revert. Calls made through Solidity
///      (`abi.encodeCall` or `LeanSphincs.verify`/`verifyMemory`) always emit canonical offsets;
///      raw calldata forwarders must not pass deduplicated or reordered ABI tails.
interface ILeanSphincs {{
    function verify(
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool);
}}
"""


def library_source(runtime):
    """Generated `evm/src/LeanSphincs.sol`."""
    codehash = "0x" + H(runtime).hex()
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanSPHINCS: {scheme.BITS} bits (hash values of {N} bytes), layers {" + ".join(map(str, LAYERS[::-1]))} (top first),
// FORS {K}x{A}; WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.20;

import {{ILeanSphincs}} from "./ILeanSphincs.sol";

/// @title LeanSphincs
/// @notice Typed internal library for verifying leanSPHINCS signatures against the canonical verifier runtime.
/// @dev Calls the standalone verifier runtime (`evm/bytecode/leansphincs.hex`, {len(runtime)} bytes, assembled from
///      `evm/asm/main.eas` with geas {GEAS_VERSION}). Callers should validate the verifier address once at
///      deployment via `requireValidVerifier` (or deploy via `LeanSphincsDeployer`) so `extcodehash` is pinned
///      to `RUNTIME_CODEHASH`. Deployed bytecode uses PUSH0 (EIP-3855, Shanghai+).
library LeanSphincs {{
    /// @notice Exact byte length of a leanSPHINCS public key: P ({N}) || root ({N}).
    uint256 internal constant PUBLIC_KEY_BYTES = {2 * N};

    /// @notice Exact byte length of a leanSPHINCS message.
    uint256 internal constant MESSAGE_BYTES = {sphincs.MSG_LEN};

    /// @notice Exact byte length of a leanSPHINCS signature: R ({N}) || FORS ({K * (A + 1) * N}) ||
    ///         three layers of (WOTS+C ({4 + V * N}) || Merkle path).
    uint256 internal constant SIGNATURE_BYTES = {sphincs.SIG};

    /// @notice Keccak-256 codehash of `evm/bytecode/leansphincs.hex` ({len(runtime)} bytes).
    bytes32 internal constant RUNTIME_CODEHASH = {codehash};

    /// @notice Thrown when a verifier address does not hold the exact expected runtime bytecode.
    error InvalidVerifierCodehash(address verifier, bytes32 actual, bytes32 expected);

    /// @notice Returns true iff `verifier` holds the exact pinned verifier runtime bytecode.
    function isValidVerifier(address verifier) internal view returns (bool) {{
        return verifier.codehash == RUNTIME_CODEHASH;
    }}

    /// @notice Validates that `verifier` holds the exact pinned runtime and returns it typed as `ILeanSphincs`.
    function requireValidVerifier(address verifier) internal view returns (ILeanSphincs) {{
        bytes32 actual = verifier.codehash;
        if (actual != RUNTIME_CODEHASH) {{
            revert InvalidVerifierCodehash(verifier, actual, RUNTIME_CODEHASH);
        }}
        return ILeanSphincs(verifier);
    }}

    /// @notice Verifies a {sphincs.SIG}-byte signature in calldata for a {sphincs.MSG_LEN}-byte message under a {2 * N}-byte public key.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanSphincsDeployer`);
    ///      this pure helper does not check `verifier.codehash`.
    function verify(
        ILeanSphincs verifier,
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) internal pure returns (bool) {{
        if (pk.length != PUBLIC_KEY_BYTES || message.length != MESSAGE_BYTES || sig.length != SIGNATURE_BYTES) {{
            return false;
        }}
        return verifier.verify(pk, message, sig);
    }}

    /// @notice Verifies `verifier.codehash == RUNTIME_CODEHASH` and then checks a calldata signature.
    /// @dev Convenience entry point when `verifier` is not a validated immutable; reverts with `InvalidVerifierCodehash`
    ///      if `verifier` does not hold the pinned runtime bytecode.
    function verifyChecked(
        address verifier,
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) internal view returns (bool) {{
        return verify(requireValidVerifier(verifier), pk, message, sig);
    }}

    /// @notice Verifies a {sphincs.SIG}-byte signature in memory for a {sphincs.MSG_LEN}-byte message under a {2 * N}-byte public key.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanSphincsDeployer`);
    ///      this pure helper does not check `verifier.codehash`.
    function verifyMemory(
        ILeanSphincs verifier,
        bytes memory pk,
        bytes memory message,
        bytes memory sig
    ) internal pure returns (bool) {{
        if (pk.length != PUBLIC_KEY_BYTES || message.length != MESSAGE_BYTES || sig.length != SIGNATURE_BYTES) {{
            return false;
        }}
        return verifier.verify(pk, message, sig);
    }}

    /// @notice Verifies `verifier.codehash == RUNTIME_CODEHASH` and then checks a memory signature.
    /// @dev Convenience entry point when `verifier` is not a validated immutable; reverts with `InvalidVerifierCodehash`
    ///      if `verifier` does not hold the pinned runtime bytecode.
    function verifyMemoryChecked(
        address verifier,
        bytes memory pk,
        bytes memory message,
        bytes memory sig
    ) internal view returns (bool) {{
        return verifyMemory(requireValidVerifier(verifier), pk, message, sig);
    }}
}}
"""


def deployer_source(runtime, initcode):
    """Generated `evm/src/LeanSphincsDeployer.sol`."""
    init_hash = "0x" + H(initcode).hex()
    ctor_len = len(initcode) - len(runtime)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity ^0.8.20;

import {{ILeanSphincs}} from "./ILeanSphincs.sol";
import {{LeanSphincs}} from "./LeanSphincs.sol";

/// @title LeanSphincsDeployer
/// @notice Minimal deployer for the canonical standalone leanSPHINCS verifier (`evm/bytecode/leansphincs.hex`).
/// @dev Uses raw non-payable {ctor_len}-byte Prague initcode + {len(runtime)}-byte runtime ({len(initcode)} bytes total,
///      requires PUSH0 / EIP-3855), avoiding any dummy Solidity `deployedBytecode` artifact. Intended for
///      deployment scripts or constructors; calling `initCode()` from a runtime contract embeds {len(initcode)} bytes
///      into that caller's runtime bytecode (EIP-170 limit is 24,576 bytes).
library LeanSphincsDeployer {{
    /// @notice Keccak-256 hash of `initCode()` (for CREATE2 address derivation).
    bytes32 internal constant INIT_CODE_HASH = {init_hash};

    /// @notice Thrown if deployment fails or produces an unexpected runtime codehash.
    error DeploymentFailed();

    /// @notice Returns the exact {len(initcode)}-byte creation code that deploys `evm/bytecode/leansphincs.hex`.
    function initCode() internal pure returns (bytes memory) {{
        return hex"{initcode.hex()}";
    }}

    /// @notice Deploys a fresh standalone verifier instance via CREATE and verifies its `extcodehash`.
    function deploy() internal returns (ILeanSphincs verifier) {{
        bytes memory code = initCode();
        address addr;
        assembly {{
            addr := create(0, add(code, 32), mload(code))
        }}
        if (addr == address(0) || addr.codehash != LeanSphincs.RUNTIME_CODEHASH) {{
            revert DeploymentFailed();
        }}
        verifier = ILeanSphincs(addr);
    }}

    /// @notice Deploys a standalone verifier instance via CREATE2 with `salt` and verifies its `extcodehash`.
    function deployDeterministic(bytes32 salt) internal returns (ILeanSphincs verifier) {{
        bytes memory code = initCode();
        address addr;
        assembly {{
            addr := create2(0, add(code, 32), mload(code), salt)
        }}
        if (addr == address(0) || addr.codehash != LeanSphincs.RUNTIME_CODEHASH) {{
            revert DeploymentFailed();
        }}
        verifier = ILeanSphincs(addr);
    }}

    /// @notice Computes the deterministic CREATE2 address for a given `deployer` and `salt`.
    function computeAddress(address deployer, bytes32 salt) internal pure returns (address) {{
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), deployer, salt, INIT_CODE_HASH)))));
    }}
}}
"""


# Solidity, in a test contract whose verifier is `v`: a call to it, its answer and its gas.
RUN = """    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {
        address a = address(v);
        uint256 g = gasleft();
        assembly {
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }
        used = g - gasleft();
    }
"""


def test_source(vectors, rejected):
    """The Foundry test of the standalone Geas verifier, Solidity library, and deployer."""
    at_sig = scheme.CALLDATA_HEAD               # 324 (0x144): selector, 3 offsets, pk, message, sig length
    pad = -sphincs.SIG % 32                     # zero bytes after the signature, to a whole word
    assert pad > 0

    def args(pk, m):                            # bytes pk, bytes message
        return f'hex"{pk.hex()}", hex"{m.hex()}"'

    cases = ""
    for label, pk, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {args(pk, m)},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        refused(abi.encodeCall(v.verify, ({args(pk, m)},
            hex"{sig.hex()}")), "{label}: accepted");
    }}
"""
    first_label, first_pk, first_m, first_sig = vectors[0]
    counters, at = [], N + N * (A + 1) * K      # where the counter of each layer is in a signature
    for height in LAYERS:
        counters.append(at)
        at += 4 + N * V + N * height
    solc_pin, _ = foundry_config()
    fold, total, py = digit_sum4()
    assert all(py(x) == sum((x >> (252 - 4 * i)) & 15 for i in range(V)) for x in digit_patterns())
    fold = ("\n" + " " * 12).join(fold)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity {solc_pin};

import {{ILeanSphincs}} from "../src/ILeanSphincs.sol";
import {{LeanSphincs}} from "../src/LeanSphincs.sol";
import {{LeanSphincsDeployer}} from "../src/LeanSphincsDeployer.sol";

interface Vm {{
    function readLine(string calldata path) external view returns (string memory);
    function parseBytes(string calldata s) external pure returns (bytes memory);
}}

contract LibraryHarness {{
    function callVerify(
        ILeanSphincs verifier,
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool) {{
        return LeanSphincs.verify(verifier, pk, message, sig);
    }}

    function callVerifyChecked(
        address verifier,
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external view returns (bool) {{
        return LeanSphincs.verifyChecked(verifier, pk, message, sig);
    }}

    function callVerifyMemory(
        ILeanSphincs verifier,
        bytes memory pk,
        bytes memory message,
        bytes memory sig
    ) external pure returns (bool) {{
        return LeanSphincs.verifyMemory(verifier, pk, message, sig);
    }}

    function callVerifyMemoryChecked(
        address verifier,
        bytes memory pk,
        bytes memory message,
        bytes memory sig
    ) external view returns (bool) {{
        return LeanSphincs.verifyMemoryChecked(verifier, pk, message, sig);
    }}

    function callRequireValid(address verifier) external view returns (ILeanSphincs) {{
        return LeanSphincs.requireValidVerifier(verifier);
    }}
}}

contract LeanSphincsTest {{
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    ILeanSphincs v;
    LibraryHarness harness;

    constructor() {{
        v = LeanSphincsDeployer.deploy();
        harness = new LibraryHarness();
    }}

{RUN}
    /// The call returns false: it neither returns true nor reverts.
    function refused(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        uint256 size;
        uint256 value;
        assembly {{
            mstore(0, 1)
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            value := mload(0)
        }}
        require(success, string.concat(what, " (the call reverts)"));
        require(size == 32 && value == 0, what);
    }}

    /// The call reverts.
    function reverted(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        assembly {{
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
        }}
        require(!success, what);
    }}

    /// The call with one bit of its calldata flipped (byte `pos`, bit `bit`) is rejected (returns false).
    function flipped(bytes memory cd, uint256 pos, uint256 bit) internal view {{
        cd[pos] ^= bytes1(uint8(1 << bit));
        refused(cd, "a tampered call is accepted");
        cd[pos] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, bytes memory pk, bytes memory message, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, (pk, message, sig));
        (bool ok,) = run(cd);                      // warms the account
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
        // Canonical calldata: selector (4B), 3 offsets (96B), pk len (32B) + pk (40B at 0x84 + 24B pad),
        // message len (32B) + message (40B at 0xe4 + 24B pad), sig len (32B at 0x124) + sig (at 0x144).
        // Every bit of pk (40B) and message (40B) returns false when flipped.
        for (uint256 i = 0; i < {8 * 2 * N}; i++) flipped(cd, 0x84 + i / 8, i % 8);
        for (uint256 i = 0; i < {8 * sphincs.MSG_LEN}; i++) flipped(cd, 0xe4 + i / 8, i % 8);
        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {at_sig} + i, i % 8);            // a bit of every byte
        uint256[{len(counters)}] memory counters = [uint256({counters[0]}), {", ".join(map(str, counters[1:]))}];
        for (uint256 c = 0; c < counters.length; c++) {{
            for (uint256 i = 0; i < 32; i++) flipped(cd, {at_sig} + counters[c] + i / 8, i % 8);   // every bit of a counter
        }}
        (ok,) = run(cd);
        require(ok);
        // Dirty ABI padding bytes in pk (0xac..0xc3), message (0x10c..0x123), and sig are ignored.
        cd[0xac] = 0xff;
        cd[0xc3] = 0x5a;
        cd[0x10c] = 0xff;
        cd[0x123] = 0x5a;
        cd[{at_sig} + sig.length] = 0x01;
        (ok,) = run(cd);
        require(ok, "a valid call with dirty ABI padding bytes is rejected");
        cd[0xac] = 0x00;
        cd[0xc3] = 0x00;
        cd[0x10c] = 0x00;
        cd[0x123] = 0x00;
        cd[{at_sig} + sig.length] = 0x00;
        // Exact unpadded call (0x144 + {sphincs.SIG} bytes) and extra trailing byte are accepted.
        bytes memory unpadded = new bytes({at_sig} + sig.length);
        assembly {{
            mcopy(add(unpadded, 32), add(cd, 32), add({at_sig}, mload(sig)))
        }}
        (ok,) = run(unpadded);
        require(ok, "exact unpadded valid call is rejected");
        (ok,) = run(bytes.concat(cd, hex"01"));
        require(ok, "a valid signature with a byte after the padding is rejected");
        // Wrong pk, message, or sig lengths (re-encoded via standard ABI) return false (do not revert).
        refused(abi.encodeCall(v.verify, (hex"", message, sig)), "empty pk accepted");
        refused(abi.encodeCall(v.verify, (bytes.concat(pk, hex"00"), message, sig)), "longer pk accepted");
        refused(abi.encodeCall(v.verify, (pk, hex"", sig)), "empty message accepted");
        refused(abi.encodeCall(v.verify, (pk, bytes.concat(message, hex"00"), sig)), "longer message accepted");
        refused(abi.encodeCall(v.verify, (pk, message, bytes.concat(sig, hex"00"))), "longer sig accepted");
        // Declared sig length one less / one more (within padded calldata) returns false; exceeding calldatasize reverts.
        uint256 len = sig.length;
        assembly {{
            mstore(add(cd, {at_sig}), sub(len, 1))
        }}
        refused(cd, "a signature declared one byte shorter is accepted");
        assembly {{
            mstore(add(cd, {at_sig}), add(len, 1))
        }}
        refused(cd, "a signature declared one byte longer is accepted");
        assembly {{
            mstore(add(cd, {at_sig}), add(len, {pad + 1}))
        }}
        reverted(cd, "a signature declared past calldatasize did not revert");
        assembly {{
            mstore(add(cd, {at_sig}), len)
        }}
        (ok,) = run(cd);
        require(ok);
        // Re-encoded shorter pk, message, and sig return false.
        bytes memory shortPk = new bytes({2 * N - 1});
        bytes memory shortMsg = new bytes({sphincs.MSG_LEN - 1});
        assembly {{
            mcopy(add(shortPk, 32), add(pk, 32), {2 * N - 1})
            mcopy(add(shortMsg, 32), add(message, 32), {sphincs.MSG_LEN - 1})
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (shortPk, message, sig)), "shorter pk + sig accepted");
        assembly {{
            mstore(sig, add(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (shortPk, message, sig)), "shorter pk accepted");
        refused(abi.encodeCall(v.verify, (pk, shortMsg, sig)), "shorter message accepted");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (pk, message, sig)), "shorter sig accepted");
    }}
{cases}
    function test_bytecode_and_deployer() public {{
        bytes memory expectedRuntime = vm.parseBytes(vm.readLine("bytecode/leansphincs.hex"));
        bytes memory expectedInit = vm.parseBytes(vm.readLine("bytecode/leansphincs_initcode.hex"));
        bytes memory liveRuntime = address(v).code;
        emit log_named_uint("geas: runtime bytes", liveRuntime.length);
        require(liveRuntime.length > 0 && liveRuntime.length <= 24576, "runtime size out of EIP-170 bounds");
        require(keccak256(liveRuntime) == keccak256(expectedRuntime), "deployed runtime differs from bytecode/leansphincs.hex");
        require(address(v).codehash == LeanSphincs.RUNTIME_CODEHASH, "runtime codehash mismatch");
        require(keccak256(LeanSphincsDeployer.initCode()) == keccak256(expectedInit), "initCode differs from bytecode/leansphincs_initcode.hex");
        require(keccak256(LeanSphincsDeployer.initCode()) == LeanSphincsDeployer.INIT_CODE_HASH, "initCode hash mismatch");

        // CREATE2 deterministic deployment matches computeAddress
        bytes32 salt = keccak256("leanSPHINCS-create2-test");
        address predicted = LeanSphincsDeployer.computeAddress(address(this), salt);
        ILeanSphincs det = LeanSphincsDeployer.deployDeterministic(salt);
        require(address(det) == predicted, "CREATE2 address mismatch");
        require(address(det).codehash == LeanSphincs.RUNTIME_CODEHASH, "CREATE2 runtime codehash mismatch");

        // Constructor is non-payable: direct deployment with ETH must revert
        address payableAttempt;
        assembly {{
            payableAttempt := create(1, add(expectedInit, 32), mload(expectedInit))
        }}
        require(payableAttempt == address(0), "non-zero value deployment did not revert");
    }}

    function test_library_helpers() public view {{
        require(LeanSphincs.isValidVerifier(address(v)), "valid verifier reported invalid");
        require(!LeanSphincs.isValidVerifier(address(this)), "wrong contract reported valid");
        require(!LeanSphincs.isValidVerifier(address(0)), "zero address reported valid");
        require(address(harness.callRequireValid(address(v))) == address(v), "requireValidVerifier failed");
        try harness.callRequireValid(address(this)) {{
            revert("requireValidVerifier accepted wrong contract");
        }} catch (bytes memory err) {{
            require(bytes4(err) == LeanSphincs.InvalidVerifierCodehash.selector, "wrong error selector");
        }}

        bytes memory pk = hex"{first_pk.hex()}";
        bytes memory message = hex"{first_m.hex()}";
        bytes memory sig = hex"{first_sig.hex()}";
        require(harness.callVerify(v, pk, message, sig), "library verify failed on {first_label}");
        require(harness.callVerifyChecked(address(v), pk, message, sig), "library verifyChecked failed");
        require(harness.callVerifyMemory(v, pk, message, sig), "library verifyMemory failed");
        require(harness.callVerifyMemoryChecked(address(v), pk, message, sig), "library verifyMemoryChecked failed");
        require(!harness.callVerify(v, hex"", message, sig), "library verify accepted empty pk");
        require(!harness.callVerify(v, pk, hex"", sig), "library verify accepted empty message");
        require(!harness.callVerify(v, pk, message, hex""), "library verify accepted empty sig");
        require(!harness.callVerifyMemory(v, pk, message, hex""), "library verifyMemory accepted empty sig");
        try harness.callVerifyChecked(address(this), pk, message, sig) {{
            revert("verifyChecked accepted wrong verifier");
        }} catch (bytes memory err) {{
            require(bytes4(err) == LeanSphincs.InvalidVerifierCodehash.selector, "wrong error selector");
        }}
        try harness.callVerifyMemoryChecked(address(this), pk, message, sig) {{
            revert("verifyMemoryChecked accepted wrong verifier");
        }} catch (bytes memory err) {{
            require(bytes4(err) == LeanSphincs.InvalidVerifierCodehash.selector, "wrong error selector");
        }}
    }}

    function test_abi_reverts() public {{
        // Empty and truncated calldata
        reverted(hex"", "empty calldata did not revert");
        reverted(hex"123456", "3-byte calldata did not revert");
        reverted(abi.encodePacked(v.verify.selector), "selector-only calldata did not revert");
        reverted(new bytes(0x63), "0x63-byte calldata did not revert");

        // Wrong selector with valid head length
        bytes memory badSel = new bytes(0x64);
        badSel[0] = 0xde;
        badSel[1] = 0xad;
        badSel[2] = 0xbe;
        badSel[3] = 0xef;
        reverted(badSel, "wrong selector did not revert");

        // Truncated sig with canonical offsets
        bytes memory truncSig = abi.encodePacked(
            v.verify.selector,
            uint256(0x60), uint256(0xc0), uint256(0x120),
            uint256({2 * N}), new bytes(64),
            uint256({sphincs.MSG_LEN}), new bytes(64),
            uint256({sphincs.SIG}), new bytes(100)
        );
        reverted(truncSig, "truncated sig did not revert");

        // Overflowing pk offset / msg offset / sig length
        reverted(abi.encodePacked(v.verify.selector, type(uint256).max, uint256(0x60), uint256(0x60), uint256(0)),
            "overflowing pk offset did not revert");
        reverted(abi.encodePacked(v.verify.selector, uint256(0x60), type(uint256).max, uint256(0x60), uint256(0)),
            "overflowing msg offset did not revert");
        reverted(abi.encodePacked(
            v.verify.selector,
            uint256(0x60), uint256(0xc0), uint256(0x120),
            uint256({2 * N}), new bytes(64),
            uint256({sphincs.MSG_LEN}), new bytes(64),
            type(uint256).max
        ), "overflowing sig length did not revert");

        // Non-canonical sig offset (0x140 instead of 0x120) with valid 40/40/{sphincs.SIG} lengths reverts
        bytes memory nonCanonValid = bytes.concat(
            abi.encodeWithSelector(v.verify.selector, uint256(0x60), uint256(0xc0), uint256(0x140)),
            abi.encode(uint256({2 * N})), new bytes(64),
            abi.encode(uint256({sphincs.MSG_LEN})), new bytes(64),
            abi.encode(uint256(0)), // 32B extra gap
            abi.encode(uint256({sphincs.SIG})), new bytes({sphincs.SIG})
        );
        reverted(nonCanonValid, "non-canonical offset with valid lengths did not revert");

        // Valid ABI empty args return false (not revert)
        refused(abi.encodeCall(v.verify, (hex"", hex"", hex"")), "all-empty args did not return false");

        // Non-payable check: sending 1 wei must revert
        bytes memory emptyCall = abi.encodeCall(v.verify, (hex"", hex"", hex""));
        (bool okVal,) = address(v).call{{value: 1}}(emptyCall);
        require(!okVal, "nonzero msg.value must revert");
    }}

    /// The sum of the digits as the verifier takes it (evm/gen.py: digit_sum4).
    function lanes(uint256 digits) internal pure returns (uint256 total) {{
        assembly {{
            {fold}
            total := {total}
        }}
    }}

    /// The sum of the {V} digits of 4 bits, the first {4 * V} bits of the word, one by one.
    function plain(uint256 digits) internal pure returns (uint256 total) {{
        for (uint256 i = 0; i < {V}; i++) total += (digits >> (256 - 4 * (i + 1))) & 15;
    }}

    /// For each lane of two digits (2i and 2i + 1), its 256 values, the other digits all 0, all 15, alternately
    /// 15 and 0, or those of two hashes, the {256 - 4 * V} bits past the code all 0 or all 1; and 4,096 words of hashes.
    function test_digit_sum() public pure {{
        uint256 code = ((uint256(1) << {4 * V}) - 1) << {256 - 4 * V};
        uint256 alternate;
        for (uint256 i = 0; i < {V}; i += 2) alternate |= uint256(15) << (256 - 4 * (i + 1));
        uint256[5] memory bases = [uint256(0), code, alternate, uint256(keccak256("base0")), uint256(keccak256("base1"))];
        for (uint256 b = 0; b < bases.length; b++) {{
            for (uint256 tail = 0; tail < 2; tail++) {{
                uint256 word = (bases[b] & code) | (tail == 0 ? 0 : (uint256(1) << {256 - 4 * V}) - 1);
                for (uint256 lane = 0; lane < {V // 2}; lane++) {{
                    uint256 shift = 256 - 8 * (lane + 1);
                    uint256 cleared = word & ~(uint256(255) << shift);
                    for (uint256 xy = 0; xy < 256; xy++) {{
                        uint256 w = cleared | (xy << shift);
                        require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
                    }}
                }}
            }}
        }}
        for (uint256 i = 0; i < 4096; i++) {{
            uint256 w = uint256(keccak256(abi.encode(i)));
            require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
        }}
    }}
}}
"""


def message(tag, j):
    """40 bytes of hashes: message `j` (bytes) of the series `tag`."""
    return (H(tag + j) + H(tag + b", end" + j))[:sphincs.MSG_LEN]


def sign_vector(sk, m):
    sig = sphincs.sign(sk, m)
    if sig is None:
        raise RuntimeError("reference signing failed while generating a test vector")
    return sig


def build_vectors():
    """Signs the accepted and rejected test vectors."""
    vectors = []
    for key, seed in enumerate((bytes([9]) * 32, bytes([7]) * 32)):
        pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
        for j in (2 * key, 2 * key + 1):
            m = message(b"message", bytes([j]))
            sig = sign_vector(sk, m)
            before = calls
            assert sphincs.verify(pk, m, sig) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_key%d_%d" % (key, j), pk, m, sig))

    S, P, prf, root, b, kept, surrogates = sk
    rejected = []
    index, indices = sphincs.digest(sig[:N], P, root, m)
    at = N + K * (A + 1) * N
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:at])
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        starts = sphincs.wots_secrets(P, S, layer, tree, leaf)

        def resigned(total, c):
            while sum(x := sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c))) != total:
                c += 1
            wots = sphincs.be32(c) + b"".join(sphincs.chain(P, layer, tree, leaf, i, starts[i], 0, x[i]) for i in range(V))
            return sig[:at] + wots + sig[at + len(wots):]

        assert resigned(T, 0) == sig
        for name, total in (("below", T - 1), ("above", T + 1)):
            off_sum = resigned(total, 0)
            assert not sphincs.verify(pk, m, off_sum) and len(off_sum) == sphincs.SIG
            rejected.append(("python_sum_%s_layer%d" % (name, layer), pk, m, off_sum))
        if layer == 0:
            second = resigned(T, int.from_bytes(sig[at:at + 4], "big") + 1)
            before = calls
            assert second != sig and sphincs.verify(pk, m, second) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_second_counter", pk, m, second))
            spread = resigned(T, 0xfedcba98)
            counter = spread[at:at + 4]
            before = calls
            assert len(set(counter)) == 4 and 0 not in counter
            assert sphincs.verify(pk, m, spread) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_counter_" + counter.hex(), pk, m, spread))
        wots = sig[at:at + 4 + V * N]
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        assert M is not None
        at += len(wots)
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at:at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    assert M == root and at == sphincs.SIG

    for bit in sorted({8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        forged = sign_vector((S, P, prf, other, b, kept, surrogates), m)
        assert not sphincs.verify(P + other, m, forged)
        rejected.append(("python_root_bit%d" % bit, P + other, m, forged))

    S_top = bytes([11]) * 32
    o = sphincs.shake256(sphincs.TAG + bytes(N - 12) + bytes([sphincs.AUTOMATED]) + sphincs.adrs(0, 0, sphincs.KEYS) + S_top, N + 32)
    P_top, prf_top = o[:N], o[N:]
    surrogates_top = sphincs.secrets(P_top, S_top, LAYERS[2], sphincs.adrs(2, 0, sphincs.SURROGATE))
    mod, mask = 2**(8 * N), (1 << LAYERS[2]) - 1
    md = (K * A + 7) // 8
    tb = (sum(LAYERS[1:]) + 7) // 8
    for target in (0xfffff, 0xaa555, 0x55aaa, 0x80000):
        m_top = message(b"top", target.to_bytes(4, "big"))
        root_top = sphincs.climb(sphincs.wots_pk(P_top, S_top, 2, 0, target), target, surrogates_top, sphincs.tree_node(P_top, 2, 0))
        pk_top = P_top + root_top
        suffix = P_top + root_top + sphincs.FRAME + m_top
        R0 = int.from_bytes(H(prf_top + P_top + sphincs.FRAME + m_top)[:N], "big")
        i = 0
        while True:
            R = ((R0 + i) % mod).to_bytes(N, "big")
            if ((int.from_bytes(H(R + suffix)[md:md + tb], "big") >> LAYERS[1]) & mask) == target:
                break
            i += 1
        index, indices = sphincs.digest(R, P_top, root_top, m_top)
        assert sphincs.position(index, 2) == (0, target)
        M, fors = sphincs.fors_sign(P_top, S_top, *sphincs.position(index, 0), indices)
        sig_top = R + fors
        for layer in range(3):
            tree, leaf = sphincs.position(index, layer)
            wots = sphincs.wots_sign(P_top, S_top, layer, tree, leaf, M)
            if wots is None:
                raise RuntimeError("reference signing failed while generating a test vector")
            sig_top += wots
            if layer < 2:
                levels = sphincs.merkle([sphincs.wots_pk(P_top, S_top, layer, tree, j) for j in range(2**LAYERS[layer])],
                                        sphincs.tree_node(P_top, layer, tree))
                path, M = [levels[z][(leaf >> z) ^ 1] for z in range(LAYERS[layer])], levels[-1][0]
            else:
                path = surrogates_top
            sig_top += b"".join(path)
        before = calls
        assert sphincs.verify(pk_top, m_top, sig_top) and calls - before == scheme.VERIFY_CALLS
        vectors.append(("python_top_leaf_%05x" % target, pk_top, m_top, sig_top))

    return vectors, rejected


def generated_files():
    """Returns `(files_dict, vectors)` where `files_dict` maps repo-relative paths under `evm/` to expected text."""
    geas = find_geas()
    main_eas = format_eas(geas, main_eas_source())
    ctor_eas = format_eas(geas, ctor_eas_source())
    runtime, initcode = assemble_sources(geas, main_eas, ctor_eas)
    vectors, rejected = build_vectors()
    files = {
        "evm/asm/main.eas": main_eas,
        "evm/asm/ctor.eas": ctor_eas,
        "evm/bytecode/leansphincs.hex": runtime.hex() + "\n",
        "evm/bytecode/leansphincs_initcode.hex": initcode.hex() + "\n",
        "evm/bytecode/leansphincs.json": manifest_source(main_eas, ctor_eas, runtime, initcode),
        "evm/src/ILeanSphincs.sol": interface_source(),
        "evm/src/LeanSphincs.sol": library_source(runtime),
        "evm/src/LeanSphincsDeployer.sol": deployer_source(runtime, initcode),
        "evm/test/LeanSphincs.t.sol": test_source(vectors, rejected),
    }
    return files, vectors


def write_all():
    """Writes all generated `evm/` files."""
    root = os.path.dirname(HERE)
    files, _ = generated_files()
    for rel, text in files.items():
        full = os.path.join(root, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        if not os.path.exists(full) or open(full).read() != text:
            open(full, "w").write(text)
            print("written:", rel)


GAS_SAMPLE = 1000       # signatures the gas is measured on
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: the gas of the verifier on the calls of cache/gas_sample.bin.
pragma solidity SOLC_PIN;

import {ILeanSphincs} from "../src/ILeanSphincs.sol";
import {LeanSphincsDeployer} from "../src/LeanSphincsDeployer.sol";

interface Vm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    ILeanSphincs v;

    constructor() {
        v = LeanSphincsDeployer.deploy();
    }

RUN
    function test_sample() public {
        bytes memory all = vm.readFileBinary("cache/gas_sample.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 off = 0; off < all.length; off += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), off), SIZE)
            }
            (bool ok,) = run(cd);                      // warms the account
            require(ok, "a valid signature is rejected");
            uint256 used;
            (ok, used) = run(cd);
            require(ok);
            emit log_named_uint("sample: execution gas (call, warm)", used);
        }
    }

    function test_invalid() public {
        bytes memory all = vm.readFileBinary("cache/gas_invalid.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 off = 0; off < all.length; off += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), off), SIZE)
            }
            run(cd);                                   // warms the account
            (bool ok, uint256 used) = run(cd);
            require(!ok, "a signature whose digits do not sum to the target is accepted");
            emit log_named_uint("invalid: execution gas (call, warm)", used);
        }
    }
}
"""


def signature_features(pk, m, sig):
    """Returns `(zero_merkle_bits, digit_counts)` of a valid signature: the number of 0-bits among all
    K * A + sum(LAYERS) Merkle path positions, and the counts of each WOTS+C digit 0..W-1 across all layers."""
    P, root = pk[:N], pk[N:]
    at = N + K * (A + 1) * N
    index, indices = sphincs.digest(sig[:N], P, root, m)
    zero_merkle_bits = sum(A - s.bit_count() for s in indices) + sum(LAYERS) - index.bit_count()
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:at])
    counts = [0] * W
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        wots = sig[at:at + 4 + V * N]
        xs = sphincs.digits(P, layer, tree, leaf, M, wots[:4])
        assert len(xs) == V and sum(xs) == T
        for d in xs:
            counts[d] += 1
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        assert M is not None
        at += 4 + V * N
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at:at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    assert M == root
    return zero_merkle_bits, tuple(counts)


def predicted_gas(base, merkle_bit_cost, cost, zbits, counts):
    return base + merkle_bit_cost * zbits + sum(cost[d] * counts[d] for d in range(W))


def gas_bounds(base, merkle_bit_cost, cost):
    """Exact `(upper_bound, lower_bound, worst_layer_digits)` over all valid Merkle indices and digit vectors."""
    neg_inf = -10**18
    pos_inf = 10**18
    dp_max = [neg_inf] * (T + 1)
    dp_min = [pos_inf] * (T + 1)
    choice = [[None] * (T + 1) for _ in range(V)]
    dp_max[0] = 0
    dp_min[0] = 0
    for step in range(V):
        ndp_max = [neg_inf] * (T + 1)
        ndp_min = [pos_inf] * (T + 1)
        for s in range(T + 1):
            if dp_max[s] > neg_inf:
                for d in range(W):
                    if s + d <= T and dp_max[s] + cost[d] > ndp_max[s + d]:
                        ndp_max[s + d] = dp_max[s] + cost[d]
                        choice[step][s + d] = d
            if dp_min[s] < pos_inf:
                for d in range(W):
                    if s + d <= T and dp_min[s] + cost[d] < ndp_min[s + d]:
                        ndp_min[s + d] = dp_min[s] + cost[d]
        dp_max, dp_min = ndp_max, ndp_min
    worst_digits = []
    rem = T
    for step in range(V - 1, -1, -1):
        d = choice[step][rem]
        worst_digits.append(d)
        rem -= d
    worst_digits.reverse()
    assert len(worst_digits) == V and sum(worst_digits) == T
    max_merkle_bits = K * A + sum(LAYERS)
    upper = base + max(0, merkle_bit_cost) * max_merkle_bits + len(LAYERS) * dp_max[T]
    lower = base + min(0, merkle_bit_cost) * max_merkle_bits + len(LAYERS) * dp_min[T]
    return upper, lower, worst_digits


def fit_gas_bound(features_list, gas_list):
    """Fit exact integer `base + merkle_bit_cost * zero_merkle_bits + sum(cost[d] * counts[d])` (with
    cost[0] = cost[1] = 0) across all samples, verify zero residual on every sample, and return
    `(upper_bound, lower_bound, base, merkle_bit_cost, cost, worst_digits)`."""
    nvars = 2 + (W - 2)
    basis = []
    pivots = []
    for (zbits, counts), g in zip(features_list, gas_list):
        row = [Fraction(1), Fraction(zbits)] + [Fraction(counts[d]) for d in range(2, W)] + [Fraction(g)]
        for brow, pcol in zip(basis, pivots):
            if row[pcol] != 0:
                f = row[pcol]
                row = [a - f * b for a, b in zip(row, brow)]
        pcol = next((j for j in range(nvars) if row[j] != 0), None)
        if pcol is not None:
            inv = Fraction(1, 1) / row[pcol]
            basis.append([a * inv for a in row])
            pivots.append(pcol)
            if len(basis) == nvars:
                break
    assert len(basis) == nvars, f"sample did not span all {nvars} gas model parameters (rank {len(basis)})"
    sol = [None] * nvars
    for brow, pcol in reversed(list(zip(basis, pivots))):
        val = brow[nvars] - sum(brow[j] * sol[j] for j in range(nvars) if j != pcol and brow[j] != 0)
        assert val.denominator == 1, f"non-integer gas coefficient {val} at column {pcol}"
        sol[pcol] = val.numerator
    base = sol[0]
    merkle_bit_cost = sol[1]
    cost = [0, 0] + sol[2:]
    for (zbits, counts), g in zip(features_list, gas_list):
        pred = predicted_gas(base, merkle_bit_cost, cost, zbits, counts)
        assert pred == g, f"gas model mismatch: predicted {pred}, measured {g}, zbits={zbits}, counts={counts}"
    upper_bound, lower_bound, worst_digits = gas_bounds(base, merkle_bit_cost, cost)
    assert upper_bound >= max(gas_list) and lower_bound <= min(gas_list), (lower_bound, min(gas_list), max(gas_list), upper_bound)
    return upper_bound, lower_bound, base, merkle_bit_cost, cost, worst_digits


def call(pk, m, sig):
    """The call verify(pk, message, sig), ABI-encoded."""
    pad32 = lambda x: x.ljust(-(-len(x) // 32) * 32, bytes(1))
    w = lambda n: n.to_bytes(32, "big")
    pk_off = 3 * 32
    pk_tail = w(len(pk)) + pad32(pk)
    msg_off = pk_off + len(pk_tail)
    msg_tail = w(len(m)) + pad32(m)
    sig_off = msg_off + len(msg_tail)
    sig_tail = w(len(sig)) + pad32(sig)
    return SELECTOR_BYTES + w(pk_off) + w(msg_off) + w(sig_off) + pk_tail + msg_tail + sig_tail


def sample_calls(job):
    seed, first, count = job
    pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
    out, feats = b"", []
    for j in range(first, first + count):
        m = message(b"gas", j.to_bytes(4, "big"))
        sig = sign_vector(sk, m)
        feats.append(signature_features(pk, m, sig))
        out += call(pk, m, sig)
    return out, feats


INVALID_COUNTERS = 2**16    # the counters searched for the least digit sum


def invalid_calls(seed):
    pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
    P, root = pk[:N], pk[N:]
    m = message(b"invalid", bytes(1))
    sig = sign_vector(sk, m)
    index, indices = sphincs.digest(sig[:N], P, root, m)
    at = N + K * (A + 1) * N
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:at])
    out = b""
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        total = lambda c: sum(sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c)))
        c = min(range(INVALID_COUNTERS), key=total)
        assert total(c) < T
        bad = sig[:at] + sphincs.be32(c) + sig[at + 4:]
        assert not sphincs.verify(pk, m, bad)
        out += call(pk, m, bad)
        wots = sig[at:at + 4 + V * N]
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        at += len(wots)
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at:at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    assert M == root
    return out


def measure_sample(forge, calldata):
    import multiprocessing
    per = GAS_SAMPLE // 8
    with multiprocessing.Pool() as pool:
        invalid = pool.apply_async(invalid_calls, (bytes([40]) * 32,))
        parts = pool.map(sample_calls, [(bytes([32 + k]) * 32, k * per, per) for k in range(8)])
        invalid = invalid.get()
    sample = b"".join(p[0] for p in parts)
    feats = [f for p in parts for f in p[1]]
    assert len(sample) == GAS_SAMPLE * calldata and len(feats) == GAS_SAMPLE and len(invalid) == len(LAYERS) * calldata
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    data, bad, test = (os.path.join(HERE, "cache", "gas_sample.bin"), os.path.join(HERE, "cache", "gas_invalid.bin"),
                       os.path.join(HERE, "test", "GasSample.t.sol"))
    try:
        open(data, "wb").write(sample)
        open(bad, "wb").write(invalid)
        solc_pin, _ = foundry_config()
        open(test, "w").write(SAMPLE_TEST.replace("SOLC_PIN", solc_pin).replace("RUN", RUN).replace("SIZE", str(calldata)))
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"], cwd=HERE, capture_output=True, text=True)
    finally:
        for path in (data, bad, test):
            if os.path.exists(path):
                os.remove(path)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    gas = [int(x) for x in re.findall(r"sample: execution gas \(call, warm\): (\d+)", run.stdout)]
    rejected = [int(x) for x in re.findall(r"invalid: execution gas \(call, warm\): (\d+)", run.stdout)]
    assert len(gas) == GAS_SAMPLE and len(rejected) == len(LAYERS), (len(gas), len(rejected))
    upper_bound, lower_bound, base, merkle_bit_cost, cost, worst_digits = fit_gas_bound(feats, gas)
    return min(gas), round(sum(gas) / len(gas)), max(gas), upper_bound, lower_bound, base, merkle_bit_cost, cost, worst_digits, rejected


def file_sha256(*path):
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def run_vector_tests(forge):
    """Runs `forge test -vv --match-path test/LeanSphincs.t.sol` and returns parsed `(by_label, runtime_bytes)`."""
    run = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanSphincs.t.sol"], cwd=HERE, capture_output=True, text=True)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    runtime_m = re.search(r"geas: runtime bytes: (\d+)", run.stdout)
    assert runtime_m, run.stdout[-3000:]
    by_label = {}
    for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)"):
        for label, val in re.findall(r"(\w+): %s: (\d+)" % re.escape(key), run.stdout):
            by_label.setdefault(label, {})[key] = int(val)
    return by_label, int(runtime_m.group(1))


def check_vectors():
    """Runs Foundry vector tests and checks live REVM gas against evm/gas.json."""
    forge = os.environ.get("FORGE", "forge")
    gas_doc = json.load(open(os.path.join(HERE, "gas.json")))
    vectors, _ = build_vectors()
    by_label, runtime_bytes = run_vector_tests(forge)
    assert runtime_bytes == gas_doc["runtime_bytes"], (runtime_bytes, gas_doc["runtime_bytes"])
    live_gas = [by_label[label]["execution gas (call, warm)"] for label, _, _, _ in vectors]
    live_zeros = [by_label[label]["calldata zero bytes"] for label, _, _, _ in vectors]
    assert live_gas == gas_doc["execution_gas_of_each_vector"], (live_gas, gas_doc["execution_gas_of_each_vector"])
    assert live_zeros == gas_doc["calldata_zero_bytes_of_each_vector"], (live_zeros, gas_doc["calldata_zero_bytes_of_each_vector"])
    print(f"ok: all {len(vectors)} live REVM vector gas measurements match evm/gas.json ({live_gas})")


def measure():
    """Runs the tests of the verifier and writes gas.json."""
    forge = os.environ.get("FORGE", "forge")
    geas = find_geas()
    solc_pin, evm_pin = foundry_config()
    assert evm_pin == EVM_VERSION, (evm_pin, EVM_VERSION)
    manifest = json.load(open(os.path.join(HERE, "bytecode", "leansphincs.json")))
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    vectors, _ = build_vectors()
    by_label, runtime_bytes = run_vector_tests(forge)
    assert runtime_bytes == manifest["byte_length"], (runtime_bytes, manifest["byte_length"])
    gas = [by_label[label]["execution gas (call, warm)"] for label, _, _, _ in vectors]
    sig_sizes = {by_label[label]["signature bytes"] for label, _, _, _ in vectors}
    cd_sizes = {by_label[label]["calldata bytes"] for label, _, _, _ in vectors}
    zeros = [by_label[label]["calldata zero bytes"] for label, _, _, _ in vectors]
    assert len(gas) == len(vectors) and sig_sizes == {sphincs.SIG} and cd_sizes == {scheme.CALLDATA}, (sig_sizes, cd_sizes)
    least, mean, largest, upper_bound, lower_bound, base, merkle_bit_cost, cost, worst_digits, rejected = measure_sample(
        forge, scheme.CALLDATA
    )
    assert upper_bound >= max(gas + [largest]) and lower_bound <= min(gas + [least])
    assert upper_bound >= max(rejected), f"invalid digit sums took {rejected} gas, above bound {upper_bound}"
    for (label, pk, m, sig), measured in zip(vectors, gas):
        zbits, counts = signature_features(pk, m, sig)
        pred = predicted_gas(base, merkle_bit_cost, cost, zbits, counts)
        assert pred == measured, f"vector {label}: predicted {pred} != measured {measured}"
    out = dict(
        forge=version,
        solc=solc_pin,
        geas=geas_version(geas),
        evm_version=evm_pin,
        verifier="LeanSphincs",
        n=N,
        layers=list(LAYERS[::-1]),
        fors=[K, A],
        wots=[V, W, T],
        signature_bytes=sphincs.SIG,
        calldata_bytes=scheme.CALLDATA,
        runtime_bytes=manifest["byte_length"],
        initcode_bytes=manifest["initcode_byte_length"],
        hash_calls=scheme.VERIFY_CALLS,
        permutations=scheme.VERIFY,
        execution_gas=upper_bound,
        execution_gas_model=dict(
            base=base,
            merkle_zero_bit_cost=merkle_bit_cost,
            digit_costs=cost,
            worst_layer_digits="".join(f"{d:x}" for d in worst_digits),
        ),
        execution_gas_of_each_vector=gas,
        execution_gas_sample=dict(signatures=GAS_SAMPLE, least=least, mean=mean, largest=largest),
        execution_gas_of_invalid_digit_sums=dict(counters=INVALID_COUNTERS, of_each_layer=rejected),
        main_eas_sha256=file_sha256("asm", "main.eas"),
        ctor_eas_sha256=file_sha256("asm", "ctor.eas"),
        runtime_hex_sha256=file_sha256("bytecode", "leansphincs.hex"),
        initcode_hex_sha256=file_sha256("bytecode", "leansphincs_initcode.hex"),
        manifest_sha256=file_sha256("bytecode", "leansphincs.json"),
        interface_sha256=file_sha256("src", "ILeanSphincs.sol"),
        library_sha256=file_sha256("src", "LeanSphincs.sol"),
        deployer_sha256=file_sha256("src", "LeanSphincsDeployer.sol"),
        test_sha256=file_sha256("test", "LeanSphincs.t.sol"),
        gen_py_sha256=file_sha256("gen.py"),
        foundry_toml_sha256=file_sha256("foundry.toml"),
        calldata_zero_bytes_of_each_vector=zeros,
    )
    print(f"LeanSphincs ({manifest['byte_length']}B runtime): at most {out['execution_gas']} gas (warm call on {evm_pin}; vectors {' '.join(map(str, gas))}; {GAS_SAMPLE} signatures: {least} to {largest}, mean {mean}; digit sum not {T} on layer 0, 1, 2: {' '.join(map(str, rejected))}), {sphincs.SIG} bytes, {scheme.VERIFY_CALLS} hash calls")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["--measure"]:
        measure()
    elif sys.argv[1:] == ["--check-vectors"]:
        check_vectors()
    elif sys.argv[1:] == []:
        write_all()
    else:
        print(__doc__)
