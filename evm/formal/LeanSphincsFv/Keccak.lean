module

public import LeanSphincsFv.Keccak.Sponge
public import LeanSphincsFv.Spec

/-!
# Keccak-256 of EthLib, of lean-sphincs and of the scheme

- EthLib's and lean-sphincs' Keccak-256 give the same bytes on every input.
- The scheme's Keccak-256, run over Keccak-f[1600], is lean-sphincs' Keccak-256.
-/

@[expose] public section

namespace LeanSphincsFv

open leanSphincs in
/-- EthLib's Keccak-256 and lean-sphincs' Keccak-256 give the same 32 bytes on every input. -/
theorem keccak256_eq (data : List UInt8) :
    (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨data.toArray⟩).toList =
      Keccak.digestBytes (Keccak.keccak256 data) :=
  keccak256_toList data

open OracleComp OracleSpec leanSphincs in
/-- Absorbing with permutation queries answered by Keccak-f[1600] absorbs with Keccak-f[1600]. -/
theorem simulateQ_absorbWith (first : UInt8) (n : Nat) :
    ∀ (s : Model.KeccakState) (d : List UInt8),
      simulateQ Spec.keccakF (Keccak.absorbWith Model.queryPermutation first n s d) =
        Keccak.absorbWith (m := Id) (fun s => pure (Keccak.keccakF1600 s)) first n s d := by
  induction n with
  | zero =>
    intro s d
    simp only [Keccak.absorbWith, Keccak.absorbBlockWith, Model.queryPermutation,
      simulateQ_spec_query]
    rfl
  | succ n ih =>
    intro s d
    simp only [Keccak.absorbWith, Keccak.absorbBlockWith, Model.queryPermutation, simulateQ_bind,
      simulateQ_spec_query, ih]
    rfl

open OracleComp OracleSpec leanSphincs in
/-- The scheme's Keccak-256, run over Keccak-f[1600], is lean-sphincs' Keccak-256. -/
theorem run_keccak256 (data : List UInt8) :
    Spec.run (Spec.keccak256 data) = Keccak.digestBytes (Keccak.keccak256 data) := by
  simp only [Spec.run, Spec.keccak256, Keccak.keccak256With, simulateQ_map, simulateQ_bind,
    simulateQ_absorbWith, simulateQ_pure]
  rfl

end LeanSphincsFv
