module

public import Proof.Qrom.Multi.Private
public import Proof.Qrom.Multi.Curve
public import Proof.Qrom.Multi.Support
public import Proof.Qrom.Multi.Mask
public import Proof.Qrom.Multi.Material

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec Private Compare QuantumGame.Qrom
open Multi.Qrom
open Parallel.Qrom (routed)
open scoped ENNReal

variable {n P B s q : ℕ} {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (p : Profile) (r : D ↪ Address ⊕ E) (hE : E → DigestResponse) (xE : E → ExpansionResponse)
    {a : Adversary n P (Parallel.choiceReg D)}

noncomputable def middleAt (A : Fin n → Word) (X : Expansions)
    (a : Adversary n P (Parallel.choiceReg D)) : ℝ≥0∞ :=
  avg fun T : Fin n → Table ↦ avg fun H : Digests ↦ avg fun k : Fin n → Seed ↦
    winOf (unitaryOracle (routed P r H hE X xE))
      (fun u ↦ middle p (publicH H) (A u) (k u) (T u)) a

theorem shake_hop (ha : Bounded a q B s) :
    (avg fun H ↦ avg fun X ↦ avg fun S : Fin n → Seed ↦
      winOf (unitaryOracle (routed P r H hE X xE))
        (fun u ↦ honest p (S u) (romHashes address H X)) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun X ↦ avg fun A ↦ middleAt p r hE xE A X a) ^ (2⁻¹ : ℝ) +
        (2 * q * ((P : ℝ≥0∞) * n) ^ (2⁻¹ : ℝ) / 2^128 +
          ((pairCount n : ℝ≥0∞) / 2^256) ^ (2⁻¹ : ℝ)) := by
  let F := fun H X (g : Honest n) ↦ winOf (unitaryOracle (routed P r H hE X xE)) g a
  change _ ≤ (avg fun X ↦ avg fun A : Fin n → Word ↦ avg fun T : Fin n → Table ↦
    avg fun H ↦ avg fun k : Fin n → Seed ↦
      F H X (fun u ↦ middle p (publicH H) (A u) (k u) (T u))) ^ (2⁻¹ : ℝ) + _
  rw [Multi.middle_eq p F]
  refine avg_shift _ _ _ fun H ↦ ?_
  have h := compare_fill (fun X ↦ routed P r H hE X xE)
    (fun (S : Fin n → Seed) X u ↦ honest p (S u) (romHashes address H X))
    (fun v _ ↦ extractedAll p v H) (fillXs p) Function.Injective (a := a)
    (q := q) (fun pk ↦ (ha pk).1) (avg_seeds_not_injective n)
    (fun S _ ↦ avg_fillXs p S) (fun _ hS v X ↦ honest_fillXs p hS v H X)
    (fun v X ↦ avg_changed_routed_fillXs p r H hE X xE v)
  have e (X) : (avg fun v ↦ F H X (extractedAll p v H)) =
      avg fun v : Fin n → Option Slot → ExpansionResponse ↦
        F H X (fun u ↦ extracted p (v u) H) :=
    avg_curry (fun v ↦ F H X (fun u ↦ extracted p (v u) H))
  rw [← avg_congr e, ← add_assoc, ← hop_users, div_eq_mul_inv, pairCount]
  exact h

theorem prf_hop (ha : Bounded a q B s) {A : Fin n → Word} (hA : Function.Injective A)
    (X : Expansions) :
    middleAt p r hE xE A X a ^ (2⁻¹ : ℝ) ≤
      detachedAt p A r hE X xE a ^ (2⁻¹ : ℝ) + 2*q*(P : ℝ≥0∞)^(2⁻¹ : ℝ) / 2^128 := by
  refine avg_shift _ _ _ fun T ↦ ?_
  have h := compare_fill (fun H ↦ routed P r H hE X xE)
    (fun (k : Fin n → Seed) H u ↦ middle p (publicH H) (A u) (k u) (T u))
    (fun w H ↦ detachedAll p H A T (fun u ↦ Rof (row w u))) (fillHs A)
    (fun _ ↦ True) (a := a) (q := q) (fun pk ↦ (ha pk).1) (κ := 0)
    (avg_le fun _ ↦ (flag_false (not_not.mpr trivial)).le)
    (fun k _ ↦ avg_fillHs A k) (fun k _ w H ↦ middle_fillHs p hA k w H T)
    (fun w H ↦ avg_changed_routed_fillHs A r H hE X xE w)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), add_zero,
    Parallel.hop_width] at h
  refine h.trans_eq ?_
  let F := fun H R ↦ winOf (unitaryOracle (routed P r H hE X xE)) (detachedAll p H A T R) a
  exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (2⁻¹ : ℝ) + 2*q*(P : ℝ≥0∞)^(2⁻¹ : ℝ) / 2^128)
    (avg_congr fun H ↦ Multi.avg_bases (F H))

/-- Charge public-field collisions on the product measure, not by a conditioned average. -/
theorem fields_hop (ha : Bounded a q B s) {ε : ℝ≥0∞}
    (inner : ∀ A : Fin n → Word, Function.Injective A →
      ∀ b : Adversary n P OnlyH, Bounded b q (min B (n*s)) s → privateAt p A b ≤ ε)
    (X : Expansions) :
    (avg fun A ↦ middleAt p r hE xE A X a) ^ (2⁻¹ : ℝ) ≤
      ε ^ (2⁻¹ : ℝ) + 2*q*(P : ℝ≥0∞)^(2⁻¹ : ℝ) / 2^128 +
        ((pairCount n : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ) := by
  let c := ε ^ (2⁻¹ : ℝ) + 2*q*(P : ℝ≥0∞)^(2⁻¹ : ℝ) / 2^128
  have e (A : Fin n → Word) : middleAt p r hE xE A X a ≤ c^2 + flag (¬Function.Injective A) := by
    by_cases h : Function.Injective A
    · have hc := (prf_hop p r hE xE ha h X).trans
        (add_le_add (root_mono (detached_le p A (inner A h) r hE X xE ha)) le_rfl)
      exact (square_of_root.symm.le.trans (pow_le_pow_left' hc 2)).trans le_self_add
    · rw [flag_true h]
      exact (avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ winOf_le_one _ _ _).trans le_add_self
  have h := avg_mono e
  rw [avg_add, avg_const] at h
  have k : (c ^ 2) ^ (2⁻¹ : ℝ) = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have out := root_add (h.trans (add_le_add le_rfl (avg_words_not_injective n)))
  rw [k] at out
  exact out

/-- Both hops use the actual layer count even for adaptively chosen mixed batches. -/
theorem choiceDecouple (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (ha : Bounded a q B s) {ε : ℝ≥0∞}
    (inner : ∀ A : Fin n → Word, Function.Injective A →
      ∀ b : Adversary n P OnlyH, Bounded b q (min B (n*s)) s → privateAt p A b ≤ ε) :
    romChoiceAt enc p a ≤ min 1 ((ε ^ (2⁻¹ : ℝ) + keyAmp n P q)^2) := by
  refine le_min (romChoiceAt_le_one enc p a) (choice_route enc hi p fun r hE xE ↦ ?_)
  have h := (shake_hop p r hE xE ha).trans (add_le_add
    (root_mono (avg_le fun X ↦ square_of_root.symm.le.trans
      (pow_le_pow_left' (fields_hop p r hE xE ha inner X) 2))) le_rfl)
  refine square_of_root.symm.le.trans (pow_le_pow_left' (h.trans_eq ?_) 2)
  have e (c : ℝ≥0∞) : (c ^ 2) ^ (2⁻¹ : ℝ) = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [e]
  unfold keyAmp
  ac_rfl

end leanSphincs.QuantumGame.Multi
