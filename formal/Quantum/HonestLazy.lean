module

public import Quantum.KeygenPrfFraction
public import Quantum.SignerRounds

@[expose] public section

/-!
# The honest calls at the `SK.prf` stage

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 21. The lazy challenger
computes the honest keys and signatures when the queries of the honest calls (key generation
followed by the signer's message-independent calls, `Quantum/SignerCalls.lean`) are lazily
good. This file makes the honest calls a **lazy family** of `Quantum/KeygenLazy.lean`
(`honestFamily`: the rest of key generation followed by the signer's calls at the key, with the
honest calls as its full computation and `honestRoundBound` as its bound), so that the transfer
and the count of the stage apply: **`fraction_honest_not_lazyGood_le`**, the tables at which
some query of the honest calls is not lazily good are at most a
`2^178 / 2^511 + honestRoundBound / 2^256 + |m| · 320 · honestRoundBound / 2^capacityBits +
2^-448` fraction. Together with `goodQuery_sign_of_not_badTable`, every tweakable call of signing
any message is then lazily good on every other table; the randomizer calls are the exchange's
and the digest calls are counted against the seed (`Quantum/SeedFibers.lean`).

**Status.** This file states no security bound: it transfers the honest calls to the lazy
challenger and counts the bad tables. No theorem concludes `QuantumStronglyUnforgeableRpm` at
this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-- **The rest of the honest calls**: the rest of key generation, then the signer's calls at the
key. -/
def honestRest (parameter : PublicParameter) (seed : MasterSeed) (prf : HashOutput) :
    OracleComp SchemeHashSpec Unit := do
  let keys ← keygenRest parameter seed prf
  signerCalls keys.2

/-- The honest calls are the key derivation followed by the rest. -/
theorem honestCallsOf_eq (seed : MasterSeed) :
    honestCallsOf seed =
      deriveKeys seed >>= fun keys ↦ honestRest (keyParameter keys) seed (keyPrf keys) := by
  rw [honestCallsOf, keygenFromSeed_eq, bind_assoc]
  rfl

/-- The signer's calls do not read `SK.prf`. -/
theorem signerCalls_prf (seed : MasterSeed) (parameter : PublicParameter) (root : Digest)
    (prf prf' : HashOutput) (kept : ℕ → ℕ → Digest) (surrogates : ℕ → Digest) :
    signerCalls ⟨seed, parameter, root, prf, kept, surrogates⟩ =
      signerCalls ⟨seed, parameter, root, prf', kept, surrogates⟩ :=
  rfl

/-- The queries of the rest of the honest calls do not depend on the `SK.prf` stored. -/
theorem queries_honestRest_prf (impl : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (prf prf' : HashOutput) :
    queries impl (honestRest parameter seed prf) =
      queries impl (honestRest parameter seed prf') := by
  simp only [honestRest, keygenRest, queries_bind, queries_pure, simulateQ_bind, simulateQ_pure]
  rfl

namespace SeededHashes

variable (L : SeededHashes)

/-- The run of the rest of key generation at the honest table: the honest keys, with the
`SK.prf` given. -/
theorem run_keygenRest (prf : HashOutput) :
    L.run (keygenRest L.parameter L.seed prf) =
      (L.publicKey, ⟨L.seed, L.parameter, L.root, prf, L.kept, L.surrogates topLayer⟩) := by
  simp only [keygenRest, run_bind, run_surrogates, run_treeNodes, treeValues_fst, run_spineNode,
    run_pure]
  rfl

/-- **The rest of the honest calls is shaped** at the honest table. -/
theorem shaped_honestRest (m : Finset Message) :
    L.ShapedQueries m (honestRest L.parameter L.seed 0) := by
  rw [honestRest]
  refine shaped_bind_of_run (L.shaped_keygenRest m 0) ?_
  rw [show (simulateQ L.hashes (keygenRest L.parameter L.seed 0)).run = _ from
    L.run_keygenRest 0]
  show L.ShapedQueries m
    (signerCalls ⟨L.seed, L.parameter, L.root, 0, L.kept, L.surrogates topLayer⟩)
  rw [signerCalls_prf L.seed L.parameter L.root 0 L.prf]
  exact L.shaped_signerCalls m

end SeededHashes

/-- The queries of the honest calls: the key derivation, then the rest's. -/
theorem queries_honestCallsOf_eq (impl : QueryImpl SchemeHashSpec Id) (seed : MasterSeed) :
    queries impl (honestCallsOf seed) =
      .inr (keygenHashInput keyTag .keys seed, .keys) ::
        queries impl (honestRest
          (keyParameter (impl (.inr (keygenHashInput keyTag .keys seed, .keys))).run) seed
          (keyPrf (impl (.inr (keygenHashInput keyTag .keys seed, .keys))).run)) := by
  rw [honestCallsOf_eq, queries_bind]
  rfl

/-- **The honest calls as a lazy family.** -/
noncomputable def honestFamily : LazyFamily where
  full := honestCallsOf
  rest := honestRest
  queries_prf := queries_honestRest_prf
  shaped := fun L m ↦ L.shaped_honestRest m
  good := fun θ hθ t ht ↦ by
    refine goodQuery_honest θ hθ t ?_
    rw [queries_honestCallsOf_eq]
    refine List.mem_cons_of_mem _ ?_
    rw [queries_honestRest_prf _ _ _ _ 0]
    exact ht
  roundBound := honestRoundBound
  rounds := fun φ impl parameter seed prf ↦ by
    rw [honestRest]
    exact (roundsLE_bind (roundsLE_keygenRest φ impl parameter seed prf) fun keys ↦
      roundsLE_signerCalls φ impl keys.2).mono (by rw [honestRoundBound, keygenRoundBound]; omega)

/-- **On a table that is bad neither for the honest calls nor for the stage, every query of the
rest of the honest calls is lazily good.** -/
theorem lazyGoodQuery_honest {θ : PrfTable} (hθ : ¬ BadTable honestCallsOf θ.1)
    {m : Finset Message} (hprf : ¬ PrfBad honestFamily θ m) :
    ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (honestRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t :=
  lazyGoodQuery honestFamily hθ hprf

open scoped Classical in
/-- **The tables at which some query of the honest calls is not lazily good** are at most a
`2^178 / 2^511 + honestRoundBound / 2^256 + |m| · 320 · honestRoundBound / 2^capacityBits +
2^-448` fraction. -/
theorem fraction_honest_not_lazyGood_le (m : Finset Message) :
    (#(univ.filter fun θ : PrfTable ↦ ¬ ∀ t ∈ queries (decomposedTable θ.1.1).hashes
        (honestRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t) :
          ℝ≥0∞) / Fintype.card PrfTable ≤
      ((2 ^ 178 : ℕ) : ℝ≥0∞) / 2 ^ 511 +
        ((honestRoundBound : ℕ) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
          ((#m * (honestRoundBound * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
          ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞)) :=
  fraction_not_lazyGood_le honestFamily m fraction_badTable_honest_le

end leanSphincs.Quantum
