module

public import Proof.Qrom.Multi.Instances
public import Proof.Quantum.Multi.Compare
public import Proof.Qrom.Parallel.Decouple

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec Private Compare QuantumGame.Qrom
open scoped ENNReal

variable {n P q B s : ℕ}

/-- A fill need only give the honest law on good keys. The comparison still uses the
unconditional hidden variable; in particular no inverse probability of goodness occurs. -/
theorem compare_fill {I Y V K : Type} {R : I → QReg}
    [Fintype Y] [Fintype V] [Fintype K] [Nonempty Y] [Nonempty V] [Nonempty K]
    (A : Y → Action R) (h : K → Y → Honest n) (g : V → Y → Honest n)
    (fill : K → V → Y → Y) (good : K → Prop) {a : TaggedAdversary n R}
    (ha : ∀ pk, IPFunctor.IFreeM.IsChargeBound (a pk) (charge direct) q)
    {δ κ : ℝ≥0∞} (hk : avg (fun k ↦ flag (¬good k)) ≤ κ)
    (law : ∀ k, good k → ∀ f, avg f = avg fun v ↦ avg fun y ↦ f (fill k v y))
    (fit : ∀ k, good k → ∀ v y, h k (fill k v y) = g v y)
    (support : ∀ v y i x, avg (fun k ↦ flag (A y i x ≠ A (fill k v y) i x)) ≤ δ) :
    (avg fun y ↦ avg fun k ↦ winOf (unitaryOracle (A y)) (h k y) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun y ↦ avg fun v ↦ winOf (unitaryOracle (A y)) (g v y) a) ^ (2⁻¹ : ℝ) +
        2 * q * δ ^ (2⁻¹ : ℝ) + κ ^ (2⁻¹ : ℝ) := by
  let W := fun k v y ↦ winOf (unitaryOracle (A (fill k v y))) (g v y) a
  have he (k) : (avg fun y ↦ winOf (unitaryOracle (A y)) (h k y) a) ≤
      (avg fun y ↦ avg fun v ↦ W k v y) + flag (¬good k) := by
    by_cases hg : good k
    · rw [flag_false (not_not.mpr hg), add_zero, law k hg, avg_comm]
      exact (avg_congr fun y ↦ avg_congr fun v ↦ by rw [fit k hg]).le
    · rw [flag_true hg]
      exact (avg_le fun y ↦ winOf_le_one _ _ _).trans le_add_self
  rw [avg_comm]
  have main := avg_mono he
  rw [avg_add, avg_comm (fun k y ↦ avg fun v ↦ W k v y)] at main
  refine (root_add (main.trans (add_le_add le_rfl hk))).trans (add_le_add ?_ le_rfl)
  refine avg_shift _ _ _ fun y ↦ ?_
  rw [avg_comm]
  exact avg_shift _ _ _ fun v ↦ Multi.compare_hidden (A y) (fun k ↦ A (fill k v y)) (g v y)
    ha (support v y)

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem avg_route_honest (enc : Bytes → D) (r : D ↪ Address ⊕ E)
    (hr : ∀ m : Bytes, m.length ≤ 688 → r (enc m) = .inl (address m)) (p : Profile)
    (f : (D → DigestResponse) → (D → ExpansionResponse) → Honest n → ℝ≥0∞) :
    (avg fun H ↦ avg fun X ↦ avg fun s : Fin n → Seed ↦
      f H X (fun u ↦ honest p (s u) (romHashes enc H X))) =
      avg fun hE : E → DigestResponse ↦ avg fun xE : E → ExpansionResponse ↦
        avg fun H : Digests ↦ avg fun X : Expansions ↦ avg fun s : Fin n → Seed ↦
          f (Sum.elim H hE ∘ r) (Sum.elim X xE ∘ r)
            (fun u ↦ honest p (s u) (romHashes address H X)) := by
  rw [avg_route r]
  apply avg_congr
  intro h
  conv_rhs => rw [avg_comm]
  apply avg_congr
  intro H
  rw [avg_route r]
  refine avg_congr fun x ↦ avg_congr fun X ↦ avg_congr fun s ↦ ?_
  exact congrArg (f _ _) (funext fun u ↦ honest_rom_eq p (s u) enc address
    (fun m hm ↦ by rw [Function.comp_apply, hr m hm]; rfl)
    (fun m hm ↦ by rw [Function.comp_apply, hr m hm]; rfl))

theorem romChoiceAt_le_one (enc : Bytes → D) (p : Profile)
    (a : Adversary n P (Parallel.choiceReg D)) : romChoiceAt enc p a ≤ 1 := by
  rw [romChoiceAt_eq]
  exact avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ winOf_le_one _ _ _

theorem choice_route (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688}) (p : Profile)
    {a : Adversary n P (Parallel.choiceReg D)} {ε : ℝ≥0∞}
    (inner : ∀ (r : D ↪ Address ⊕ D) (hE : D → DigestResponse) (xE : D → ExpansionResponse),
      (avg fun H ↦ avg fun X ↦ avg fun s : Fin n → Seed ↦
        winOf (unitaryOracle (Parallel.Qrom.routed P r H hE X xE))
          (fun u ↦ honest p (s u) (romHashes address H X)) a) ≤ ε) :
    romChoiceAt enc p a ≤ ε := by
  obtain ⟨r,hr⟩ := exists_route enc hi
  rw [romChoiceAt_eq, avg_route_honest enc r hr p
    (fun H X g ↦ winOf (Parallel.oracle P (Choice.choiceAct (Choice.romSplit D) (romAct H X))) g a)]
  exact avg_le fun hE ↦ avg_le fun xE ↦ inner r hE xE

end leanSphincs.QuantumGame.Multi
