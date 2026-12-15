These EVM tools take the parameters from [scripts/scheme.py](../scripts/scheme.py). After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
(cd formal && lake exe cache get)
python3 scripts/check.py --built     # check Forge artifacts, run lake build, then stamp
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```

`python3 evm/runtime.py` checks the verifier, test harness and compiler settings against
[PR #90](https://github.com/ethereum/lean-sphincs/commit/fa413ef374501b45d31d3c045ed767d13375a438).
Lean checks that the encoded image equals the [11,775 compiler bytes](../formal/Proof/Evm/Artifact.lean),
including metadata. A deliberate change of target requires updating the source pins in `runtime.py`,
running `python3 evm/runtime.py --write --force` and reproving the claims.

### Comparing the local execution relation with other EVM models

```sh
evm/semantics/port/packages.py  # reuse formal's dependencies after lake exe cache get
evm/semantics/check.sh          # check both interpreter configurations with Lean 4.36
evm/semantics/port/verify.sh    # check the compatibility port and its axiom pins
```

[`evm_runtime`](../formal/Statements/Evm.lean) classifies the instruction-level execution
for **all calldata and call values** with at least 90,938 gas in the frame. A dispatcher
failure reverts with empty data. A decoded but invalid signature returns a 32-byte zero.
Offsets need not be canonical; only the decoded slice matters. For 40-byte public keys
and messages, `evm_verify` gives exactly `Spec.verify` on ABI-encoded signatures shorter
than 2^64 bytes. Both static and ordinary frames are covered. Verity additionally requires
gas below 2^256.

[EthLib's nested call](semantics/Comparison/CallerMeter.lean) covers a warm, non-precompile
target holding the verifier, depth below 1024, and input and output already in memory.
For the test harness's request of all remaining gas, 92,481 gas **at STATICCALL** suffices
under EIP-150. The measured charge is at most **91,074**: 90,938 for the child,
100 for warm access, and 36 for the other instructions between the two meter readings.
The proof uses the resumed caller's gas, success flag, return data and output word.
It does not cover cold calls, transaction fees, arbitrary wrapper costs or behavior
below the sufficient gas threshold.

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
