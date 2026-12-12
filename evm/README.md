These EVM tools take the parameters from [scripts/scheme.py](../scripts/scheme.py). After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
python3 evm/runtime.py --write       # refresh the bytecode if the verifier or compiler settings changed
cd formal && lake exe cache get && lake build && cd .. && python3 scripts/check.py --built
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```

`python3 evm/runtime.py` compares the deployed object with the bytes encoded by Lean, including
metadata. `scripts/check.py --built` runs this comparison before recording the build.

### Comparing the local execution relation with other EVM models

```sh
python3 evm/runtime.py          # compare all deployed bytes, including metadata
evm/semantics/check.sh          # check the verifier proofs with Lean 4.36
```

For the compiled verifier, the comparison covers **normal return bytes** for
canonical ABI calls with zero value, signature length below 2^64 and at least
407,000 gas at frame entry. Verity's interpreter takes gas as a 256-bit word,
so its comparison also requires gas below 2^256. The concrete results agree
with `Spec.verify` for every 40-byte public key and message. They do not compare
remaining gas, malformed ABI calls, transaction handling or low-gas behavior.

* [EthLib](semantics/Comparison/Verifier.lean) uses concrete Keccak directly.
* [powdr](semantics/VerifierPowdr.lean) declares Keccak opaque. The second build
  [binds it](semantics/port/concrete.patch) to its `keccak256Impl`.
  The [Lean 4.36 compatibility patch](semantics/port/patches/0001-lean-4.36-proof-repairs.patch)
  changes proofs only.
* [Verity](semantics/VerifierVerity.lean) supplies the word-based calldata encoder
  and caller frame. Its [pinned EVMYulLean](https://github.com/lfglabs-dev/verity/blob/0b7156a6eaf00bb3dbfcaa72ae6b162c28b8b67a/lakefile.lean#L7-L9)
  runs the bytecode via `EvmYul.EVM.Ξ`. The second build [binds](semantics/port/verity.patch)
  `ffi.KEC` to Verity’s Lean Keccak circuit. This is not a proof of the native
  FFI library or of Verity’s Yul compiler.

The first build checks both opaque models using their respective hash functions
in the local machine. Lean separately proves each concrete hash equal to the
local Keccak for every input. The second build uses isolated sources and build
products to prove [powdr](semantics/ConcretePowdr.lean) and
[Verity](semantics/ConcreteVerity.lean) agree with EthLib and `Spec.verify`.

The original Lean 4.33 witness can also be checked with
`(cd evm/semantics/powdr && lake build)`.

This does not give general EVM equivalence. On a [nine-byte program](semantics/Witness.lean), EthLib and powdr
return empty bytes with 984 of 1,000 gas left. The local relation admits no return:
the jump goes to a `JUMPDEST` inside a block. This disproves general equivalence, not
agreement on `LeanSphincs.sol`. `Comparison.verifier_destinations` checks that the
compiled verifier has no such interior jump destinations.
