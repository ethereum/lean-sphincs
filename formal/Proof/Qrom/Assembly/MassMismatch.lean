module

public import Proof.Quantum.Stopped.EventsRecord
public import Proof.Quantum.Stopped.EventsCost

@[expose] public section

/-!
# QROM change/reveal mismatch: the windows of the private bases

Changing the hidden coordinates of the randomizer windows (the cells the stopped signer may read
for message `m` from its private base `b`, `window (lbl m) b L`) changes the port masses of a
template by at most the record mass of the changed coordinates (`Mismatch.totalWeight_le_mismatch`):
the trace at the record calls that reveal one of them. Averaged over independent uniform bases,
each label of message `m` lies in the window of at most `L` of the `2^160` bases (`lbl m`
injective, `card_filter_mem_window_le`), so each recorded candidate costs `L · 2^-160`.

* `uavg_revW_windows_le`: the record mass of the union over all messages of the changed windows
  averages to at most `∑ₘ Rₘ · L · 2^-160` times the trace, for at most `Rₘ` candidate labels of
  `m` recorded on every path of the reference program (cross-message records included);
* `uavg_portMass_le_mismatch_windows`: **the change/reveal cost**: the port masses of the run at the
  changed values average to at most those of the reference run plus `N ∑ₘ Rₘ · L · 2^-160` times the
  trace, for at most `N` calls of the ports.
* `windowRate`: `L · 2^-160` at the cutoff of each profile, `2^-160` (automated, `L = 1`) and
  `2^-140` (standard, `L = 2^20`).
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrom.Mass

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
open _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Stopped

/-! ## Windows of uniform bases -/

/-- **A label lies in at most `L` windows.** For an injective labelling of the bases, the bases
whose window of length `L` holds a given label are at most `L`. -/
theorem card_filter_mem_window_le {S : Type} [DecidableEq S] (lbl : Base → S)
    (hlbl : Function.Injective lbl) (L : ℕ) (s : S) :
    (Finset.univ.filter fun b : Base ↦ s ∈ (window lbl b L).toFinset).card ≤ L := by
  have hmem : ∀ b, s ∈ (window lbl b L).toFinset ↔
      ∃ i < L, lbl (b + BitVec.ofNat 160 i) = s := fun b ↦ by
    simp [window, List.mem_map, List.mem_range]
  by_cases h : ∃ b₀, lbl b₀ = s
  · obtain ⟨b₀, rfl⟩ := h
    calc _ ≤ ((Finset.range L).image fun i ↦ b₀ - BitVec.ofNat 160 i).card := by
          refine Finset.card_le_card fun b hb ↦ ?_
          obtain ⟨i, hi, he⟩ := (hmem b).mp (Finset.mem_filter.mp hb).2
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi,
            (eq_sub_of_add_eq (hlbl he)).symm⟩
      _ ≤ (Finset.range L).card := Finset.card_image_le
      _ = L := Finset.card_range L
  · push Not at h
    refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ hb ↦ ?_)).le.trans
      (Nat.zero_le _)
    obtain ⟨i, -, he⟩ := (hmem b).mp hb
    exact h _ he

/-- The fraction of bases whose window holds a label: `L · 2^-160`. -/
noncomputable def windowRate (L : ℕ) : ℝ≥0∞ := L * (2 ^ 160 : ℝ≥0∞)⁻¹

theorem card_filter_mem_window_le_rate {S : Type} [DecidableEq S] (lbl : Base → S)
    (hlbl : Function.Injective lbl) (L : ℕ) (s : S) :
    ((Finset.univ.filter fun b : Base ↦ s ∈ (window lbl b L).toFinset).card : ℝ≥0∞) ≤
      windowRate L * Fintype.card Base := by
  rw [windowRate, card_base, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  exact_mod_cast card_filter_mem_window_le lbl hlbl L s

theorem windowRate_automated : windowRate (limit .automated) = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  simp [windowRate, limit]

theorem windowRate_standard : windowRate (limit .standard) = (2 ^ 140 : ℝ≥0∞)⁻¹ := by
  rw [windowRate, limit, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 160 = 2 ^ 20 * 2 ^ 140 by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- The uniform average of a constant. -/
theorem uavg_const_eq {Θ : Type*} [Fintype Θ] [Nonempty Θ] (c : ℝ≥0∞) :
    uavg (fun _ : Θ ↦ c) = c := by
  unfold uavg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-! ## The record mass of the changed windows -/

section record

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, v}} {Ω : QReg → Type w}

/-- The changed coordinates at the bases `κ`: the windows of all messages. -/
def changedWindows {Msg : Type*} [Fintype Msg] (lbl : Msg → Base → S) (Lw : ℕ)
    (κ : Msg → Base) : Finset S :=
  Finset.univ.biUnion fun m ↦ (window (lbl m) (κ m) Lw).toFinset

/-- **The record mass of the changed windows, averaged over independent bases**: at most
`∑ₘ Rₘ · L · 2^-160` times the trace, for at most `Rₘ` recorded candidate labels of `m` (`J m`
holding every label of `m`) on every path, whichever requests make those records. -/
theorem uavg_revW_windows_le (m₀ : Finset S × M) (I : L.Interp) {A : QReg}
    (x : QuantumComp L (recHwSpec X Z S M) Ω A)
    {ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M))) (A × QReg.of (HwReg X Z (Finset S × M)))
      ℂ} (hρ : ρ.PosSemidef) {Msg : Type*} [Fintype Msg] [DecidableEq Msg]
    (lbl : Msg → Base → S) (hlbl : ∀ m, Function.Injective (lbl m)) (Lw : ℕ)
    (J : Msg → Finset S) (hJ : ∀ m b, lbl m b ∈ J m) (R : Msg → ℕ)
    (hR : ∀ m, IFreeM.IsChargeBound x (portCharge (candCharge X Z M (J m))) (R m)) :
    uavg (fun κ : Msg → Base ↦ revW m₀ I (changedWindows lbl Lw κ) x ρ) ≤
      ∑ m, R m * windowRate Lw * ENNReal.ofReal ρ.trace.re :=
  uavg_revW_iUnion_le m₀ I x hρ (fun m b ↦ (window (lbl m) b Lw).toFinset) J
    (fun m b s hs ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact hJ m _)
    (fun _ ↦ windowRate Lw) (fun m s _ ↦ card_filter_mem_window_le_rate (lbl m) (hlbl m) Lw s)
    R hR

end record

/-! ## The change/reveal cost of the port masses -/

section change

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {M : Type} [Fintype M] [DecidableEq M] {L : LocalSig.{u, v}} {Ω : QReg → Type w}
  {S' : Type} [Fintype S'] [DecidableEq S'] {D : S' → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {good : LazyProg X Z S' D → Prop}

/-- **The change/reveal cost.** Let the template `y` reveal before it programs and keep the
label, and let the hidden values `v κ` at the bases `κ` agree with a reference `v'` off the changed
windows. Averaged over independent uniform bases, the port masses of `realizeT (v κ) y` (at most
`N` calls of the ports) are at most those of the reference run plus `N ∑ₘ Rₘ · L · 2^-160` times
the trace, `Rₘ` bounding the recorded candidate labels of `m` in the reference run. -/
theorem uavg_portMass_le_mismatch_windows (m₀ : Finset S' × M) (I : L.Interp) {A : QReg}
    (y : QuantumComp L (tmplSpec X Z S' D M good) Ω A) (hdisc : Disc y ∅) (hy : KeepsLab y)
    (ρ : Matrix (A × QReg.of (HwReg X Z (Finset S' × M))) (A × QReg.of (HwReg X Z (Finset S' × M)))
      ℂ) (hρ : ρ.PosSemidef) {t₀ : Finset S'}
    (hs : QuerySupportedOn (fun p : A × QReg.of (HwReg X Z (Finset S' × M)) ↦ p.2.2.2.1) {t₀} ρ)
    (Q : (recHwSpec X Z S' M).Port → Prop) [DecidablePred Q] (Hh : Set Z) (Hk Hk' : Set X)
    {Msg : Type*} [Fintype Msg] [DecidableEq Msg] (lbl : Msg → Base → S')
    (hlbl : ∀ m, Function.Injective (lbl m)) (Lw : ℕ)
    (ht₀ : ∀ κ, Disjoint t₀ (changedWindows lbl Lw κ))
    (v : (Msg → Base) → (s : S') → D s) (v' : (s : S') → D s)
    (hv : ∀ κ, Agree (Finset.univ \ changedWindows lbl Lw κ) (v κ) v') {N : ℕ}
    (hN : ∀ κ, IFreeM.IsChargeBound (realizeT (v κ) y)
      (portCharge fun i ↦ if Q i then 1 else 0) N)
    (J : Msg → Finset S') (hJ : ∀ m b, lbl m b ∈ J m) (R : Msg → ℕ)
    (hR : ∀ m, IFreeM.IsChargeBound (realizeT v' y) (portCharge (candCharge X Z M (J m))) (R m)) :
    uavg (fun κ : Msg → Base ↦
        (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') (realizeT (v κ) y) ρ) ≤
      (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') (realizeT v' y) ρ +
        N * ∑ m, R m * windowRate Lw * ENNReal.ofReal ρ.trace.re := by
  calc uavg (fun κ : Msg → Base ↦
        (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') (realizeT (v κ) y) ρ)
      ≤ uavg (fun κ : Msg → Base ↦
          (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') (realizeT v' y) ρ +
            N * revW m₀ I (changedWindows lbl Lw κ) (realizeT v' y) ρ) :=
        uavg_mono fun κ ↦ totalWeight_portMass_le_mismatch m₀ I y hdisc hy ρ hρ hs
          (changedWindows lbl Lw κ) (ht₀ κ) Q Hh Hk Hk' (hv κ) (hN κ)
    _ = (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') (realizeT v' y) ρ +
          N * uavg (fun κ : Msg → Base ↦
            revW m₀ I (changedWindows lbl Lw κ) (realizeT v' y) ρ) := by
        rw [uavg_add, uavg_const_eq, uavg_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (uavg_revW_windows_le m₀ I (realizeT v' y) hρ lbl hlbl Lw J hJ R hR) zero_le)

end change

end leanSphincs.QuantumGame.Qrom.Mass

end
