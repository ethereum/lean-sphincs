These EVM tools take the parameters from [scripts/scheme.py](../scripts/scheme.py). After a change (Python needs pycryptodome):

```sh
go install github.com/fjl/geas/cmd/geas@v0.3.3
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
(cd formal && lake exe cache get)
python3 scripts/check.py --built     # check Forge artifacts, run lake build, then stamp
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```

`python3 evm/runtime.py` checks the verifier, Lean specification, test harness and compiler settings against
[merged PR #90](https://github.com/ethereum/lean-sphincs/commit/b8baf1bfaf5037632236cad4cb3479dfc36985fb).
Lean checks that the encoded image equals the [11,918 compiler bytes](../formal/Proof/Evm/Artifact.lean),
including metadata. A deliberate change of target requires updating the source pins in `runtime.py`,
running `python3 evm/runtime.py --write --force` and reproving the claims.

### Standalone Geas verifier

`python3 evm/runtime.py` also assembles [the Geas snapshot](geas/main.eas) and compares it with
[the pinned 15,126 bytes](geas/leansphincs.hex). `StatementsCheck.lean` binds those bytes to the
[Lean image](../formal/Proof/Geas/Artifact.lean). The `--write` commands do not regenerate the assembly.

[`geas_runtime`](../formal/Statements/Geas.lean) classifies every calldata and call value at
**76,552 gas or more at frame entry**, including memory expansion. Malformed calls revert; in-bounds
length errors return false. For `verify(bytes,bytes,bytes)` with canonical offsets and lengths
40/40/6772, `geas_verify` proves equality to `Spec.verify` with concrete Keccak, allowing trailing bytes
(including the final ABI padding). The proof uses the local instruction semantics extended with
`PC`, `XOR`, `MLOAD` and `MSTORE8`.

`geas_verify_dirty_padding` permits arbitrary bytes in both 24-byte pads. Geas ignores these
bytes; Solidity's different `bytes32` interface checks the low padding bits. For zero value,
selector `0xde8f50a1` and at least 100 bytes as reported by `CALLDATASIZE`, two distinctions
already hold at 674 gas, without any hash assumption:

* `geas_wrong_length`: if all three slices are in bounds but any length is wrong, the call
  returns false, even for overlapping or noncanonical offsets.
* `geas_noncanonical_reverts`: if the lengths are 40/40/6772 but the head offsets are not
  96/192/288, the call reverts with empty data.

[`geas_upstream`](semantics/Comparison/GeasAgreement.lean) compares these bytes with EthLib’s
`runFrame`, powdr’s `Eval` and Verity’s EVMYulLean `Ξ`, in both static and ordinary frames.
It uses each interpreter’s own hash operation. In the [concrete build](semantics/ConcreteAgreement.lean),
`geas_equivalence` proves all three agree with the local interpreter on normal output and empty
revert for arbitrary calldata and value, with 76,552 ≤ gas < 2²⁵⁶. It also proves `Ξ` reaches that
outcome for every sufficiently large recursion bound. `geas_spec` relates all three directly to
`Spec.verify`.

[EthLib's nested Geas proof](semantics/Comparison/GeasNested.lean) follows the actual `STATICCALL`,
`processMessage` and `resumeCall`. A normal false return succeeds and copies a zero word. An empty
revert clears the success flag and leaves the output buffer untouched; the caller masks that stale word.
The [metering proof](semantics/Comparison/Used.lean) starts at the first `GAS` of `LeanSphincsTest.run`
and covers the 17-byte sequence through `DUP2 SUB`, at any PC. With a warm non-precompile target
holding the Geas code, depth below 1024, the compiled stack layout and allocated buffers,
**77,892 gas** at the first probe leaves 77,867 at `STATICCALL`, enough to forward 76,552 under EIP-150.
The measured charge is the child's net spend plus exactly 136 gas (23 before, 100 warm access, 13 after),
at most **76,688**. The first `GAS` and final `DUP2 SUB` cost another eight outside the readings.
This is a bound on that window, not a transaction fee or a bound on the entire Solidity library call.

[The nested comparison](semantics/Comparison/GeasNestedAgreement.lean) also proves the call in
[powdr](semantics/Comparison/GeasPwNested.lean) and [Verity’s pinned EVMYulLean](semantics/Comparison/GeasVeNested.lean).
Powdr pushes and pops an actual frame. EVMYulLean executes `Θ` and `Ξ` and continues the caller’s `X`
for every sufficiently large recursion bound. With the same warm, preallocated call and the gas
operand requesting all remaining gas, `STATICCALL` alone costs **100 to 76,652 gas** after refund.
For output at offset 0 of size 32, the three callers agree on status, return bytes, and the masked
word. EVMYulLean’s active memory size in bytes must fit in 256 bits for this readback.
[The full 17-byte measurement](semantics/Comparison/GeasMeters.lean) is also proved in both
models. `geas_meters_spec` relates the final stack to `Spec.verify` and proves the same exact
136-gas overhead and 76,688-gas bound from the actual grant and refund. The bytes may occur
at any PC with room for the full sequence. Verity also requires calldata shorter than 2³² bytes.

In the [concrete build](semantics/ConcreteAgreement.lean), `geas_nested_spec` gives `Spec.verify`
and `geas_nested_at_cap` constructs both external callers with exactly 77,867 gas, for arbitrary
inputs shorter than 2³² bytes (portable byte-array padding). The upstream proof uses the hash
agreement below, except on early rejection where it needs no hash assumption.

### Frame isolation and the STATICCALL boundary

[`concrete_world` and `concrete_boundary`](semantics/ConcreteAgreement.lean) cover **both**
runtimes. The [shared statements](semantics/Comparison/BoundaryAgreement.lean) use each model's
own entry conditions, not a default world, address or depth. At the frame budget the verifier
leaves the world unchanged and returns at least entry gas minus the budget. In EVMYulLean a
revert returns only gas and bytes from `X`; the caller's `Θ` restores the world. Successful
zero-value transfers preserve all account lookups, not necessarily the tree representation.

The caller proofs in [EthLib](semantics/Comparison/EthBoundary.lean),
[powdr](semantics/Comparison/PwBoundary.lean) and [EVMYulLean](semantics/Comparison/VeBoundary.lean)
allow arbitrary gas requests and input/output ranges. They charge memory expansion and
100 gas for a warm target or 2,600 for a cold one **before** capping the grant. When the
capped grant covers the frame budget, the callers agree on status and full return data.
Each proof also gives that interpreter's output copy and exact debit using its own child
refund. They do not assert identical gas use for every input. The target becomes warm;
EthLib additionally records reads of the target and the caller's current account.

At depth 1024, an affordable call starts no child. The caller gets the whole grant back,
status zero and empty data. An actual EVM exceptional halt, including out-of-gas, instead
consumes the grant. Its zero flag masks any stale output word. EVMYulLean's recursion
`OutOfFuel` is not an EVM halt. The frame budget is **not a minimum**: in Forge the
`python_key0_0` vector encoded for Geas returns true with 76,252 gas and fails with 76,251.
This is a measured counterexample, not a Lean claim about that vector.

Two limits come from the pinned EVMYulLean implementation, not the EVM specification:

* `MachineState.lookupMemory` compares addresses with `activeWords * 32` in `UInt256`.
  At 2²⁵¹ words the product wraps to zero and even a nonzero first word reads as zero
  (`Ve.lookup_wrap`). The readback proofs require `activeWords * 32 < 2²⁵⁶` in natural numbers.
* `ByteArray.readWithPadding` checks `len < 2⁶⁴` but converts the missing byte count to
  `USize`. On a 32-bit host a request for 2³² zero bytes from empty memory returns no bytes
  (`Ve.padding_wrap`). Proofs relating padded reads to mathematical slices use `len < 2³²`
  for portability; otherwise the boundary statement uses the interpreter's actual read.

### Comparing the local execution relation with other EVM models

```sh
evm/semantics/port/packages.py  # reuse formal's dependencies after lake exe cache get
evm/semantics/check.sh          # check both interpreter configurations with Lean 4.36
evm/semantics/port/verify.sh    # check the compatibility port and its axiom pins
```

`check.sh` also runs `collectAxioms` on every declaration in the comparison and verifier
libraries and, in the concrete build, all three concrete roots. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. This check does not certify native FFI code.

[`evm_runtime`](../formal/Statements/Evm.lean) classifies the instruction-level execution
for **all calldata and call values** with at least 91,194 gas in the frame. A dispatcher
failure reverts with empty data. A decoded but invalid signature returns a 32-byte zero.
Offsets need not be canonical; only the decoded slice matters. For 40-byte public keys
and messages, `evm_call_runtime` gives exactly `Spec.verify` on ABI-encoded signatures shorter
than 2^64 bytes. Acceptance requires a 6,772-byte signature (6,980 bytes of canonical
calldata). Both static and ordinary frames are covered. Verity additionally requires gas
below 2^256.

[EthLib's gas proof](semantics/Comparison/Used.lean) starts at the first `GAS` in
`LeanSphincsTest.run` and ends after `DUP2 SUB` computes `used`. It requires the
compiled stack layout with room for temporaries, the length word, input and output
already in memory, a warm non-precompile target holding the verifier, and depth below
1024. With 92,766 gas before the first probe, 92,741 remains at `STATICCALL`, enough
under EIP-150. The charge between readings is at most **91,330**: 91,194 for the
child, 100 for warm access and 36 for the other instructions. This excludes cold calls,
transaction fees, execution outside the measured interval and behavior below the
sufficient gas threshold.

* [EthLib](semantics/Comparison/Verifier.lean) uses concrete Keccak directly.
* [powdr](semantics/VerifierPowdr.lean) declares Keccak opaque. The second build
  [binds it](semantics/port/concrete.patch) to its `keccak256Impl`.
  The [Lean 4.36 compatibility patch](semantics/port/patches/0001-lean-4.36-proof-repairs.patch)
  changes proofs only.
* [Verity](semantics/VerifierVerity.lean) supplies the word-based calldata encoder.
  Its [pinned EVMYulLean](https://github.com/lfglabs-dev/verity/blob/0b7156a6eaf00bb3dbfcaa72ae6b162c28b8b67a/lakefile.lean#L7-L9)
  runs the bytecode via `EvmYul.EVM.Ξ`. The second build [binds](semantics/port/verity.patch)
  `ffi.KEC` to Verity’s Lean Keccak circuit. This is not a proof of the native
  FFI library or of Verity’s Yul compiler.

The [first build](semantics/Comparison/FrameAgreement.lean) uses each upstream hash.
For cross-model agreement it suffices that the words produced by those hashes match
Keccak on 62-, 66-, 82-, 120-, 382- and 842-byte inputs. No hash assumption is needed
for malformed calldata or wrong signature lengths. The [second build](semantics/ConcreteAgreement.lean)
uses isolated sources and build products to prove agreement with concrete Keccak.
This does not prove an equation for an opaque symbol in unmodified upstream Lean.

The original Lean 4.33 witness can also be checked with
`(cd evm/semantics/powdr && lake build)`.

This is not general EVM equivalence. The [instruction interpreter](../formal/Proof/Evm/SmallStep.lean)
covers the verifier's opcodes and checks jump destinations and stack depth at each step.
Its basic-block proof certificates are sufficient but not necessary. The [witnesses](semantics/Comparison/Local.lean)
include a jump into a block and arbitrarily long sequences with a two-word stack.
