# EVM formal verification

The 10,362-byte runtime in [`../bytecode/leansphincs.hex`](../bytecode/leansphincs.hex)
returns the ABI Boolean specified by [`Spec.verify`](../../formal/Scheme/Spec.lean)
for canonical, zero-value calls, and reverts otherwise, under the execution hypotheses below.
The specification runs over `Keccak.keccakF1600` through [`Scheme.Run`](../../formal/Scheme/Run.lean).
The proof covers the assembled bytes themselves.

| Artifact | Bytes | Keccak-256 |
| --- | ---: | --- |
| [Runtime](../bytecode/leansphincs.hex) | 10,362 | `0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba` |
| [Initcode](../bytecode/leansphincs_initcode.hex) | 10,380 | `0x9fcb03c933fd8ac29bfe772c8a364251a62022f2e58598d7fc67d029854a058c` |

The runtime digest matches `RUNTIME_CODEHASH` in [`LeanSphincs.sol`](../src/LeanSphincs.sol).
The initcode returns exactly this runtime on a zero-value invocation.

## Trust boundary

The trusted base is:

- Lean 4's kernel, version `v4.36.0`, matching [`formal/lean-toolchain`](../../formal/lean-toolchain).
  The checked declarations use only `[propext, Classical.choice, Quot.sound]`.
- [EthLib](https://github.com/ethereum/EthLib/tree/762332b7c3775b69d6207a2823232f6b5464044e)'s
  EVM semantics and program logic, pinned at `762332b7c3775b69d6207a2823232f6b5464044e`.
- The upstream [`Spec.verify`](../../formal/Scheme/Spec.lean), its
  [Keccak-f[1600] runner](../../formal/Scheme/Run.lean), and `formal/`'s Keccak-256 definition.

`geas v0.3.3` is outside this trusted base: the proofs concern its assembled output.
[`Checks/Bytecode.lean`](Checks/Bytecode.lean) kernel-checks the byte arrays' sizes and hashes.
`tools/generate-code.py --check` checks synchronization with [`../bytecode/`](../bytecode/)
and [`../asm/`](../asm/); CI enforces that check.

## Where to read

Start with `Main.lean` for the execution contract, `Decode.lean` for the accepted input format,
and `Calls.lean` for integration with caller proofs.
The upstream [`formal/README.md`](../../formal/README.md) describes the specification proof package.

| File or directory | Responsibility |
| --- | --- |
| [`LeanSphincsFv/Main.lean`](LeanSphincsFv/Main.lean) | Frame execution, verdict correspondence, gas bound and caller arithmetic |
| [`LeanSphincsFv/Spec.lean`](LeanSphincsFv/Spec.lean) | Canonical ABI encoding (`abiEncode`), decoder (`decode`) and scheme acceptance (`accepts`) |
| [`LeanSphincsFv/Decode.lean`](LeanSphincsFv/Decode.lean) | Exact biconditional (`decode_eq_some`) between dispatcher checks and `abiEncode` |
| [`LeanSphincsFv/Calls.lean`](LeanSphincsFv/Calls.lean) | Full message-call and callee contracts |
| [`LeanSphincsFv/Supported.lean`](LeanSphincsFv/Supported.lean) | Opcode restrictions for the state gas meter |
| [`LeanSphincsFv/Constructor.lean`](LeanSphincsFv/Constructor.lean) | Initcode execution and exact gas costs |
| [`LeanSphincsFv/Keccak.lean`](LeanSphincsFv/Keccak.lean) | Equality of EVM and specification hashing |
| [`Checks/`](Checks/) | Axiom audit, statement pins, bytecode identities and executable examples |
| [`tools/`](tools/) | Generation and consistency checks for code and repeated proof structure |

## Proved contracts

**`answers` — complete frame behavior.**
For every modeled fork from Shanghai (`.shapella`) onward, under EthLib's single gas counter,
execution from PC 0 terminates when frame gas is at least `80,968` and calldata is shorter
than `2^64` bytes. Caller, value, calldata, static flag, state and substate are otherwise arbitrary.
It returns the 32-byte ABI word `1` when value is zero, calldata decodes and `Spec.verify` accepts;
it returns ABI word `0` when value is zero, calldata decodes and `Spec.verify` rejects.
Every other case reverts with empty output.
Every branch preserves state and substate, with no logs, state writes, storage/account access or refunds,
and leaves at least `gas - 80,968` gas.

**`decode_eq_some` — exactly one accepted encoding.**
`decode calldata = some (pk, m, sig)` if and only if `pk` and `m` are each 40 bytes,
`sig` is 6,772 bytes, and `calldata = abiEncode pk m sig`.
This fixes selector `0xde8f50a1`, offsets `0x60`/`0xc0`/`0x120`,
length words `40`/`40`/`6,772`, and total calldata length `7,108` bytes.
Padding must be zero in the half-open byte ranges `[0xac, 0xc4)`, `[0x10c, 0x124)`
and `[0x1bb8, 0x1bc4)`. Malformed lengths, dirty padding and trailing bytes cannot pass.

**`verdictW_eq` — the body computes the upstream verdict.**
The verifier body's result word is `1` exactly when `Spec.verify` accepts the
`(pk, m, sig)` extracted from calldata, and `0` otherwise.
The specification is evaluated through `Scheme.Run` over Keccak-f[1600].

**`processMessage_answers` and `meets_answers` — use from caller proofs.**
`processMessage_answers` lifts the frame theorem to EthLib's full `processMessage` entry point,
assuming matching code, a non-precompile target, zero value and sufficient gas.
`meets_answers` establishes the `Meets` callee contract consumed by EthLib's caller rules,
including `STATICCALL`.

**`supportedCode_CODE` and `meets_answers_meter` — state gas meter compatibility.**
A kernel decision establishes that `CODE` uses no `GAS`, `CREATE`, `CREATE2` or call opcodes,
meeting the supported-code precondition for EIP-8037's state gas meter.
`meets_answers_meter` lifts the callee contract to EthLib's `RunsAsMeter` from Glamsterdam onward.
This relation assumes `message.gas < 2^256` and permits abort-class runner errors;
the theorem does not, by itself, prove unconditional runner success.

**`initcode_returns_code` and `initcode_reverts_of_value` — exact constructor behavior.**
With zero value and at least `2,180` frame gas, `INITCODE` returns `CODE` byte-for-byte,
consuming exactly `2,180` gas.
With nonzero value and at least `20` frame gas, it reverts with empty output,
consuming exactly `20` gas. Both branches preserve state and substate.
These are initcode execution costs, not total deployment costs including code deposit.

**`keccak256_eq` — hashing agrees on every input.**
EthLib's hash function used by `KECCAK256` and `formal/`'s Keccak-256 definition
produce identical 32-byte outputs for every byte input.

**`CODE_size`, `INITCODE_size`, `CODE_keccak256`, `INITCODE_keccak256` — artifact identities.**
These kernel-checked theorems establish the exact sizes and full digests in the table above,
over all bytes of `CODE` and `INITCODE`, including the runtime hash used by `LeanSphincs.sol`.

## Gas and EIP-150

`GAS_BOUND = 80,968 = DISPATCH_GAS + BODY_GAS = 184 + 80,784`
is a proved upper bound on every execution path. No claim is made that an input attains it.

- The 17 FORS trees cost at most `22,659` gas together.
- Passing WOTS chains cost at most `17,374` gas per layer:
  40 digits sum to `375`, leaving `600 - 375 = 225` hashes.
  Invalid digit sums return `0` before that layer's chains.
- The bound conservatively accounts for data-dependent 3-gas Merkle child-order swaps
  across 200 levels and the 1-gas `PUSH0` savings for digit zero.

On the [`LeanSphincs.t.sol`](../test/LeanSphincs.t.sol) fixtures, EthLib and Geth agree:
accepted signatures consume `80,638`–`80,716` frame gas;
`python_sum_below_layer0` returns `0` after `23,237` gas;
malformed padding reverts after `188` gas.
Foundry's warm-call test measurement adds `100` gas for `STATICCALL` and `45` for harness opcodes.

For a warm `STATICCALL` with no memory expansion, the call consumes at most
`100 + 80,968 = 81,068` gas. That consumption bound is insufficient as a starting budget:
EIP-150 caps forwarding at the available gas minus its integer quotient by 64.

| Gas held immediately before `STATICCALL` | After the 100-gas warm-call charge | Maximum forwarded |
| ---: | ---: | ---: |
| 81,068 | 80,968 | 79,703 |
| **82,353** | 82,253 | **80,968** |

Thus the caller needs at least **82,353 gas before `STATICCALL`** and a gas operand
of at least `80,968`: `82,253 - floor(82,253 / 64) = 80,968`.
This arithmetic is checked in `Main.lean`. Cold access, memory expansion and surrounding
caller instructions require their own budget.

## Check

From `evm/formal/`, run:

```sh
python3 tools/generate-code.py --check
python3 tools/generate-levels.py --check
python3 tools/generate-fors.py --check
python3 tools/generate-chains.py --check
lake exe cache get
lake build --wfail LeanSphincsFv Checks
```

[CI](../../.github/workflows/ci.yml) enforces the four generator checks in `evm`
and the warning-failing Lean build in `evm-lean`.

- [`Checks/Axioms.lean`](Checks/Axioms.lean) sweeps 86 modules: `LeanSphincsFv`,
  all 84 submodules, and `Checks.Bytecode`. Explicit `import all` lines expose
  7,680 declarations, including 6,429 private declarations.
  The check permits only `[propext, Classical.choice, Quot.sound]`
  and fails if a loaded proof module lacks an `import all` entry.
- [`Checks/Statements.lean`](Checks/Statements.lean) contains 42 `#guard_msgs` pins
  locking every headline theorem signature, gas constant, decoder, encoder, `accepts`
  and code definition against silent weakening.
- [`Checks/Bytecode.lean`](Checks/Bytecode.lean) kernel-checks full bytecode sizes and hashes.
- [`Checks/KnownAnswers.lean`](Checks/KnownAnswers.lean) checks acceptance of `python_key0_0`
  and rejection of an in-Lean single-byte-flipped signature, `python_root_bit0`,
  `python_sum_below_layer0`, oversized calldata and dirty padding.
  Its executable `#guard` checks run through Lean's evaluator/compiler, not the kernel:
  they test definitions rather than add kernel proofs.

## Limits

The axiom sweep covers modules loaded into `LeanSphincsFv` plus `Checks.Bytecode`;
an unimported `.lean` file under `LeanSphincsFv/` is neither built nor swept.
The meter theorem retains the `RunsAsMeter` gas assumption and abort allowance stated above.
Executable known-answer checks are supplementary evidence, not kernel proofs.
The correspondence is to the named specification under EthLib's semantics;
it does not establish cryptographic security, specification intent, or EVM client correctness.
