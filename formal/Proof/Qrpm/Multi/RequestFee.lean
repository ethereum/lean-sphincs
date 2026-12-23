module

public import Proof.Qrpm.Multi.Request
public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Qrpm.Parallel.Crossing
public import Proof.Qrpm.Parallel.Guards

@[expose] public section

/-!
# The per-attempt fee of a fresh request

`fSign p = L (2^-callExp p + 2 · 2^-176)` with `L = limit p` (`Arithmetic`) majorizes, for a
window of at most `L` candidates, the two capacity crossings of mass `≤ crossFee p` (`2^-232`
standard, `2^-182` automated, `Ceiling`), the exempt `h` read, the two cell witnesses `2/2^512`
and the two guards of miss fraction `2^-352` of every call (`window_fee_le`). `tapes_fresh_fSign` is the fresh request of user `i` paid by `fSign p`, once per
attempt; the scalar rounding is not multiplied by the number of attempts.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm
open Matrix leanSphincs.QuantumGame.StaticWave leanSphincs.QuantumGame.StaticWave.Cut
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid _root_.leanSphincs.QuantumGame.Qrpm.Live leanSphincs.QuantumBridge
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.Trial
  leanSphincs.QuantumGame.Stopped leanSphincs.Spec leanSphincs.QuantumGame.Private
  _root_.leanSphincs.QuantumGame.Qrpm.Paths _root_.leanSphincs.QuantumGame.Qrpm.Load
  leanSphincs.Base.Domination
open scoped Kronecker ENNReal ComplexOrder

/-- **The amplitude of a call's crossings** (two capacity reads of mass `≤ crossFee p`, the exempt
`h` read and two cell witnesses of mass `2/2^512`) is at most `4 √crossFee p = 2^-callExp p`. -/
theorem call_small (p : Profile) :
    crossFee p ^ (2⁻¹ : ℝ) + crossFee p ^ (2⁻¹ : ℝ) + (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
        2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ callExp p)⁻¹ := by
  have hw : 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ crossFee p := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
    have h : ((2:ℝ≥0∞)^512)⁻¹ ≤ (2^(crossExp p + 1))⁻¹ :=
      ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by cases p <;> decide))
    refine (mul_le_mul' le_rfl h).trans (le_of_eq ?_)
    unfold crossFee
    rw [pow_succ, ENNReal.mul_inv (by simp) (by simp), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have h : (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ (callExp p + 2))⁻¹ :=
    (ENNReal.rpow_le_rpow hw (by norm_num)).trans_eq (crossFee_root p)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), add_zero, crossFee_root]
  calc _ ≤ ((2 : ℝ≥0∞) ^ (callExp p + 2))⁻¹ + ((2 : ℝ≥0∞) ^ (callExp p + 2))⁻¹ +
        2 * ((2 : ℝ≥0∞) ^ (callExp p + 2))⁻¹ := by gcongr
    _ = 4 * ((2 : ℝ≥0∞) ^ (callExp p + 2))⁻¹ := by ring
    _ = _ := by
        rw [pow_add, ENNReal.mul_inv (by simp) (by simp), mul_comm, mul_assoc,
          show ((2 : ℝ≥0∞) ^ 2)⁻¹ * 4 = 1 from by
            rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num]
            exact ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- **The reads, witnesses and guards of a window fit `fSign`.** -/
theorem window_fee_le {pr : Profile} {bs : List Base} (hL : bs.length ≤ limit pr) {ηK ηK' : ℝ≥0∞}
    (hK : ηK ≤ crossFee pr) (hK' : ηK' ≤ crossFee pr) :
    (bs.length : ℝ≥0∞) * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
      2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) +
      (((2 : ℝ≥0∞)^352)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^352)⁻¹ ^ (2⁻¹ : ℝ))) ≤ fSign pr := by
  have hc := call_small pr
  have hg : ((2 : ℝ≥0∞)^352)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^352)⁻¹ ^ (2⁻¹ : ℝ) =
      2 * ((2 : ℝ≥0∞)^176)⁻¹ :=
    _root_.leanSphincs.QuantumGame.Parallel.Qrpm.guards_small
  have hr : ∀ {a b : ℝ≥0∞}, a ≤ b → a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) :=
    fun h ↦ ENNReal.rpow_le_rpow h (by norm_num)
  refine mul_le_mul' (Nat.cast_le.2 hL) (add_le_add ?_ hg.le)
  exact (add_le_add (add_le_add (add_le_add (hr hK) (hr hK')) le_rfl) le_rfl).trans hc

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  {κ : Type} (G₁ : κ → X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) →
    Set (Live.State X Z S M))
  (upd : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → κ)
  (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)
  (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
  {N : ℕ} {V : Type} [Fintype V] [Nonempty V] (Tp : Tapes N V)

local notation "St" => Live.State X Z S M

/-- **A fresh request of user `i` paid by `fSign p`**, for guards missing at most `2^-352` per
read, capacity crossings `≤ crossFee p` and the exempt `h` read. -/
theorem tapes_fresh_fSign {view : HashOutput → V} {cF : ℕ} (hfib : Fibers hit view cF)
    {r : Tp.Res} {i : Fin N} (hr : Tp.Allows r i) (B : (Fin N → Multiset V) → Set St)
    (B' : List (Base × HashOutput) → (Fin N → Multiset V) → Set St)
    (hBB : ∀ tr e, B' tr e ⊆ B e) (ε : (Fin N → Multiset V) → ℝ≥0∞) (hε : Monotone ε)
    (d : Fin N → Multiset V) (k err : ℝ≥0∞) {T : ℕ} {ηK ηK' : ℝ≥0∞}
    (hK : ηK ≤ crossFee p) (hK' : ηK' ≤ crossFee p)
    (bs : List Base) (hL : bs.length ≤ limit p)
    (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)}
    {t : ℕ} (hpay : ∀ tr, Payoff (G tr)) (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix)
    (hg : Graded π p mat y f t ρ) (hT : t + 3 * bs.length ≤ T)
    (hm : Misses (A := A) m₀ π G₁ G₂ inp p mat y f T bs ((2 : ℝ≥0∞)^352)⁻¹ ((2 : ℝ≥0∞)^352)⁻¹)
    (hB : Monotone fun e ↦ mass (B e) ρ)
    (hc : ∀ tr e, (∀ b ∈ tr.map Prod.fst, b ∈ bs) →
      Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr.map Prod.fst) ηK ηK' 0 (B' tr e))
    (hG : ∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
      Graded π p mat y f T σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤
        reserve (Tp.expect (Tp.step r i) (pushKept hit view d i tr) fun e ↦ mass (B' tr e) σ)
          (Tp.expect (Tp.step r i) (pushKept hit view d i tr) ε * wt σ) (wt σ) k err) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect r d fun e ↦ mass (B e) ρ) (Tp.expect r d ε * wt ρ) (wt ρ) k
        (err + fSign p) :=
  tapes_fresh_fee m₀ π G₁ G₂ upd inp u hit p mat y f Tp hfib hr B B' hBB ε hε d k err (fSign p) bs
    (window_fee_le hL hK hK') h hpay hnd hρ hg hT hm hB hc hG

end leanSphincs.QuantumGame.Multi.Qrpm
