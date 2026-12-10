# The EVM verifier `evm/src/LeanSphincs.sol` is the specification

**`evm_verify`** (`EY/Final.lean`), with no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) Yul interpreter, running the Yul
of `LeanSphincs.sol`, returns `true` exactly when `Spec.verify pk m sig` does.

Every step from EVMYulLean to the specification is proved:

```
EVMYulLean runs the Yul of LeanSphincs.sol    (EVMYulLean's Yul interpreter)
   │  simulation, for every program the decidable check `wfProg` accepts   (EY/)
   ▼
the same Yul under the semantics of Yul.lean
   │  run_eq                                                               (Proof/Main.lean)
   ▼
cverify, a pure function of the inputs
   │  verify_eq, lifts_verify                                              (Proof/Verify.lean, Proof/Spec/LiftSpec.lean)
   ▼
Spec.verify
```

The middle step is `contract_verify` (`Proof/Correct.lean`), the same statement under `Yul.lean`.

The theorem is stated for every permutation `σ` of the Keccak state, with the EVM's `keccak256` the sponge over `σ`; with
`σ` Keccak-f[1600] this is the deployed contract with the real hash. `Spec.verify` runs in the random permutation model
(`Perm`), and it says that it returns a `b` with `simulateQ (permutationImpl σ) (Spec.verify pk m sig) = pure b`,
and the contract returns the ABI word of `b`: the verifier the security theorems of `Statements/` are about.

```lean
theorem contract_verify (σ : Equiv.Perm KeccakState) (c : Ctx) (hc : c.keccak = (hashesOf σ).keccak256)
    (pk m sig : Bytes) (hpk : pk.length = 36) (hm : m.length = 36) (off : Word) (hs : SigAt c off sig) :
    ∃ b : Bool, simulateQ (permutationImpl σ) (Spec.verify pk m sig) = pure b ∧
      run contract c [wordOf (pk.take 18), wordOf (pk.drop 18), wordOf (m.take 32), wordOf (m.drop 32), off,
        BitVec.ofNat 256 sig.length] = some (Word.bytes (if b then 1 else 0))
```

## What is proved about which code

The contract is not copied: `yul_assembly% "../evm/src/LeanSphincs.sol"` (`Parse.lean`) reads the Solidity file when
Lean builds, and returns its `assembly { … }` block as a Lean term. A change to the contract changes what is proved,
and the build fails if the proof no longer holds. The parser accepts exactly the Yul the contract uses; anything else
is an error.

## Assumptions

- **The Solidity around the assembly block.** The theorem starts at the assembly block, with the six arguments of
  `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes calldata sig)` in its variables, as solc's ABI
  decoder puts them (`sig` as its calldata offset and length). The ABI decoding and solc's compilation of the Yul to
  bytecode are trusted.
- **Inputs.** The public key and the message are 36 bytes, passed as the contract documents (`P ‖ root`, `m0 ‖ m1`,
  left-aligned, zero-padded); `SigAt` says the calldata holds `sig` at the offset. A non-zero padding byte makes the
  contract return `false`; that is proved too (inside `run_eq`), but the theorem is about well-formed keys
  and messages.
- **EVMYulLean's two foreign functions**, which Lean cannot see into: `KecSpec` (`ffi.KEC` is the `keccak256` above) and
  `ZeroesSpec` (`ffi.ByteArray.zeroes n` is `n` zero bytes); `Good` (the account runs the translated contract and
  the calldata is the call's); empty memory at the start; and enough interpreter fuel (`needSs`, computed).
- **Not proved:** gas. The contract's claim of at most 82,988 gas (README) is not part of the theorem.

## How the proof goes

1. **The contract is a function** (`Proof/Main.lean`, `run_eq`): running the parsed Yul equals `cverify`, a plain
   function of the inputs, with no machine state. Each Yul function has one lemma: `chain` (`Proof/Chain.lean`; the
   16-way branch on a digit is resolved by a small partial evaluator, `Proof/Pe.lean`, proved sound), `fors`,
   `path5`, `path18` (`Proof/Climb.lean`; one block shape for all levels), `wots` (`Proof/Wots.lean`; the SWAR digit
   sum in `Proof/Swar.lean`). Their code is checked against the parsed contract by `rfl`, never typed in.
2. **The function is the specification** (`Proof/Bridge.lean`, `Proof/Verify.lean`, `verify_eq`): `cverify` holds
   exactly when the specification's `Gen.verify` accepts, for any hash function. The pieces: the digest and its bit
   fields, the address words (`Proof/Encode.lean`, `Proof/Bytes.lean`), FORS, the chains and digits, the climbs, the
   final comparison and the padding.
3. **To `Spec.verify`** (`Proof/Correct.lean`): the repository's `lifts_verify` (`Proof/Spec/LiftSpec.lean`).
4. **Under EVMYulLean** (`EY/`): a simulation (`EY/Sim.lean`, one mutual induction over expressions, arguments,
   calls, statements and blocks) shows that EVMYulLean, running the contract translated to its `YulContract`
   (`EY/Trans.lean`), halts with the output of our semantics. A decidable check (`EY/Check.lean`, run by the kernel)
   gives what the simulation needs of the contract: arities, distinct names, `leave` only where EVMYulLean's handling
   of it is harmless (`EY/Cp.lean`), and memory addresses within EVMYulLean's bounds (a small bound analysis, proved
   sound in `EY/Bnd.lean`, `EY/Bd.lean`). Words and bytes correspond in `EY/Word.lean`, `EY/Conv.lean`,
   `EY/Mem.lean`, `EY/Bytes.lean`.

EVMYulLean is a dependency (`lakefile.toml`), at the commit of
[NethermindEth/EVMYulLean#86](https://github.com/NethermindEth/EVMYulLean/pull/86), which moves it to this
repository's Lean and Mathlib (`v4.36.0`); the pin can move to `main` once that is merged.

`RunTest.lean` runs the parsed contract with Keccak-256 on the test vector of `Tests/Spec.lean`: it accepts the
signature and rejects a changed signature or message.

## How to check it

```sh
cd formal
lake exe cache get   # Mathlib's prebuilt files
lake build Evm
```

A successful build means:

- **The proof is complete:** Lean has checked every theorem, and the build fails on any gap or `sorry`.
- **It is about the committed contract:** `Contract.lean` reads `evm/src/LeanSphincs.sol` at build time, and Lake
  rebuilds it whenever that file changes.
- **The test vector passes:** `RunTest.lean` runs the parsed contract with real Keccak-256 on the vector from
  `Tests/Spec.lean`. Its `#guard`s fail the build unless the contract accepts the valid signature and rejects a
  changed signature or message.

The build ends by printing the axioms the two theorems use. These must be exactly:

```
'leanSphincs.Evm.contract_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
'leanSphincs.EY.evm_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To read the exact statements, look at `evm_verify` in `EY/Final.lean` and `contract_verify` in `Proof/Correct.lean`.

The first `lake build Evm` also downloads and builds EVMYulLean. After that, it takes about 1.5 minutes on top of the
repository's existing build.
