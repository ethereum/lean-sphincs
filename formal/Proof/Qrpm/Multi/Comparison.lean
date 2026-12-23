module

public import Proof.Qrpm.Multi.Aggregate
public import Proof.Qrpm.Multi.HiddenGame
public import Proof.Qrpm.Multi.Reindex
public import Proof.Qrpm.Multi.Uncut
public import Proof.Qrpm.Multi.Reduction
public import Proof.Qrpm.Multi.Forecast

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths GraphRuntime.Staged Spec Private QuantumBridge Curves Stopped Shared
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) {n B d W : ℕ}
  (us : Req → Mark M) (m₀ : Fin n → M)

theorem liveCredit_root : liveCredit p n B W ^ (2⁻¹ : ℝ) = scanAmp p n B W 1 := by
  unfold liveCredit liveScale scanAmp
  rw [Nat.mul_one, Nat.cast_mul, div_eq_mul_inv]
  congr 1
  ac_rfl

/-- The successor relation never needs a public key drawn conditionally on injectivity.
Reindex with the indicator in place, then weaken only the unconditional contact charge. -/
theorem contact_average {b : Multi.TaggedAdversary n Parallel.Rpm} (hb : TaggedCapped b W B p.limit) :
    (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun f : JointKey ↦ flag (Function.Injective A) *
          contactAtₙ π p A (worldOf p T y f) us m₀ b (contactSetₙ π p A (worldOf p T y f))
            (fun _ _ _ ↦ Set.univ)) ^ (2⁻¹ : ℝ) ≤ contactRow p n B W 1 := by
  simp only [contactAt_univ]
  rw [← avg_reindex p (fun A π R w ↦ contactWeightₙ π p A m₀ (programmedₙ π p A R us b) w)]
  apply contact_le_row p n B W 1
  refine avg_le fun A ↦ (mul_le_of_le_one_left' (flag_le_one _)).trans ?_
  exact avg_le fun π ↦ avg_le fun R ↦ contact_programmedₙ π p A R us m₀ hb

/-- The only sector-dependent remainder is the contact weight. The running reserve for the
adaptive forecast is uniform in the sector triple; for `d` rounds and `W` slots it is the bank
amplitude at `(d W, 1)`. -/
abbrev PaidSplit (n B d W : ℕ) (us : Req → Mark M) (m₀ : Fin n → M)
    (b : Multi.TaggedAdversary n Parallel.Rpm) :=
  SectorSplitHyp p us m₀ b
    (fun _ _ _ _ _ _ _ _ ↦ bankAmp (d * W) 1 (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2)
    (fun T A y π f ↦ contactSetₙ π p A (worldOf p T y f))

theorem monitored_of_split {a : Wide.Adversary n Parallel.Rpm} (ha : Wide.Capped a d W B p.limit)
    (hs : PaidSplit p n B d W us m₀ (Wide.serial W a)) :
    monitoredJ p (Wide.serial W a) ^ (2⁻¹ : ℝ) ≤
      residual p n B d W + groupedRow p n B (d * W) 1 + projectionRow p n := by
  have hb := ha.serial W
  refine (ENNReal.rpow_le_rpow (monitoredJ_le_hidden p us m₀ ha) (by positivity : (0 : ℝ) ≤ 2⁻¹)).trans
    ((root_sq_add_le _ _).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl))
  have h := sector_total (B := B) hb.tighten _ _ hs
  rw [← compressedJ_eq_avg p us m₀ (Wide.serial W a), liveCredit_root] at h
  unfold residual cutRow
  rw [← add_assoc _ (2 * _) (_ ^ (2⁻¹ : ℝ))]
  refine h.trans (add_le_add (add_le_add (add_le_add ?_ (contact_average p us m₀ hb)) le_rfl)
    (ENNReal.rpow_le_rpow (cutCost_le_cutCeiling p n) (by positivity)))
  refine (ENNReal.rpow_le_rpow (add_le_add ?_ le_rfl) (by positivity : (0 : ℝ) ≤ 2⁻¹)).trans
    (root_sq_add_le (bankRow p n B (d * W) 1 (forecastPrice p n B)) _)
  refine avg_le fun T ↦ avg_le fun A ↦ avg_le fun y ↦ avg_le fun π ↦ avg_le fun f ↦ ?_
  refine (mul_le_of_le_one_left' (flag_le_one _)).trans ?_
  simp only [avg_const, bankRow, bankAmp, mul_assoc, le_refl]

end leanSphincs.QuantumGame.Multi.Qrpm
