module

public import Proof.Qrom.Assembly.Closed
public import Proof.Qrom.Parallel.Account
public import Proof.Qrom.Parallel.Commit
public import Proof.Quantum.Parallel.Backward

@[expose] public section

/-!
# The pruned event of a serial expansion

The grouped backward induction (`Cut.grouped_backward`) instantiated on the QROM cut, with the
book `accountWith (2^12) 0` and one unit `√N` of verifier coefficient per layer of width `N`.
The signer, journal, stopping trajectory, final verifier and static sectors are those of the
scalar proof, on the serial expansion. The frozen-target estimate of one layer is the
hypothesis `LayerStep`; everything else is proved here.

* `sector_grouped`: on a committed sector, `√played ≤ event N q · √wt`.
* `pruned_grouped`: `prunedWin (serial N b) ≤ event N q ^ 2 + commitment`.
-/

namespace leanSphincs.QuantumGame.Qrom.Parallel

open Assembly Assembly.Staged
open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal Classical

attribute [local instance] storeDec

/-- The scalar wires of the QROM cut. -/
abbrev Wires : Unit → QReg := Stopped.wires hPort DigestResponse Address

/-- The coefficient paid by one layer of width `N`. -/
noncomputable def width (N : ℕ) : ℝ≥0∞ := (N : ℝ≥0∞) ^ (2⁻¹ : ℝ)

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests) (N : ℕ)

/-- The book of the grouped induction: verifier coefficient `2^12`, no per-request allowance. -/
noncomputable def book : Cut.Account (@Trial.Rt p.params).D (@Journal p.params) :=
  accountWith p P w H (2^12) 0

/-- The frozen-target estimate of one layer: the root of the predicted bank grows by at most
`√N` times the root of the forecast rate times the weight, on any input. -/
def LayerStep : Prop :=
  letI := p.params
  ∀ {A : QReg} (i : Fin N → Unit) (E : QReg) (e : A ≃ Parallel.reg N Wires i × E)
    (j : Journal) (s : ℕ) (ρ : SubState (A × Trial.Rt.D)),
    Cut.predicted (event p P w H j) j.seen s
        (Cut.flow hPort oracle (Parallel.callMacro (R := Wires) i E e) ρ ()) ^ (2⁻¹ : ℝ) ≤
      Cut.predicted (event p P w H j) j.seen s ρ ^ (2⁻¹ : ℝ) +
        width N * (Cut.forecast (fun d ↦ 6 * rateH d) j.seen s * Cut.wt ρ) ^ (2⁻¹ : ℝ)

/-- **A layer keeps a stable book**: `stable_direct` and `stable_prim` through the whole
serialized layer, as one support argument. -/
theorem stable_layer {A : QReg} (i : Fin N → Unit) (E : QReg) (e : A ≃ Parallel.reg N Wires i × E)
    (j : @Journal p.params) (ρ : SubState (A × (@Trial.Rt p.params).D))
    (hρ : Stable p P w H j ρ) :
    letI := p.params
    Stable p P w H j (Cut.flow hPort oracle (Parallel.callMacro (R := Wires) i E e) ρ ()) := by
  let _ := p.params
  refine Stable.of_dsupp p P w H j hρ fun G hG ↦ ?_
  exact Cut.flow_preserve hPort oracle (Q := fun σ ↦ Trial.DSupp G σ)
    (fun _ hf ↦ Trial.DSupp.tsum hf) (fun _ b _ h ↦ Trial.dsupp_dframe _ b h)
    (fun i E e _ h ↦ Trial.dsupp_post_sponge (@empty p.params) G (hPort i) E e () h)
    _ (Parallel.callMacro_charge_signing i E e) ρ hG

theorem grouped_rules (hc : letI := p.params; Commit.Committed (parameter p P w)
      (trialData p P w) (xorTable H)) (hl : LayerStep p P w H N) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    Cut.GroupedRules hPort oracle w (issue p P w) (judge p P w) Won (openings p P w) N
      (book p P w H) (width N) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  constructor
  · rintro o j t s ρ ⟨hl',hi⟩
    refine (terminal p P w H hc o j t ρ hl' hi).trans
      (Cut.reserve_mono ?_ ?_ le_rfl le_self_add le_self_add)
    · exact Cut.predicted_current ρ (event_mono p P w H j) _ _
    · exact mul_le_mul_left (Cut.forecast_le monotone_rate) _
  · rintro A o j l t s ρ ⟨hl',hi⟩
    exact ⟨fun b ↦ ⟨hl',stable_prim p P w H j o ρ hi b⟩,
      Cut.predicted_frame (event p P w H j) j.seen s ρ o⟩
  · rintro A i E e j l t s ρ ⟨hl',hi⟩
    exact ⟨⟨hl',stable_layer p P w H N i E e j ρ hi⟩, hl i E e j s ρ⟩
  · intro k
    exact request_with p P w H (2^12 + k * width N) 0 hc

/-- **The committed sector.** One selected verifier at `2^12` rate units and `2^-44` fixed
amplitude; each of the `q` layers adds `√N` to the coefficient, independently of the
number of signing requests. -/
theorem sector_grouped (hc : letI := p.params; Commit.Committed (parameter p P w)
      (trialData p P w) (xorTable H)) (hl : LayerStep p P w H N)
    {b : Parallel.Adversary N OnlyH} {q : ℕ} (hb : Parallel.Bounded b q p.limit) :
    played p P w (Parallel.serial N b) (startAt p P w H) ^ (2⁻¹ : ℝ) ≤
      Parallel.event p N q * Cut.wt (startAt p P w H) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let pk := publicBytes p P w ++ (Surrogates.nodes p (tab w)).flatten
  have h := Cut.grouped_backward hPort oracle w (issue p P w) (judge p P w) Won
    (openings p P w) MeasurableSpace.measurableSet_top N (book p P w H) (width N)
    (grouped_rules p P w H N hc hl) (b pk) (hb pk).1 (hb pk).2 Journal.start [] (fun _ ↦ none)
    (startAt p P w H) ⟨Journal.fits_start,initial_stable p P w H⟩
  have h0 : (book p P w H).bank (A := U) Journal.start p.limit (startAt p P w H) = 0 :=
    initial_zero p P w H p.limit
  unfold Cut.Account.bound at h
  refine h.trans ((Cut.reserve_mono h0.le le_rfl le_rfl ?_ ?_).trans
    (initial_parallel p N q _))
  · change (2^12 + (q : ℝ≥0∞) * width N) + ((0 : ℕ) : ℝ≥0∞) ≤ _
    rw [Nat.cast_zero, add_zero]
    exact le_rfl
  · change (2^44 : ℝ≥0∞)⁻¹ + (p.limit : ℝ≥0∞) * 0 ≤ _
    rw [mul_zero, add_zero]

/-- **The pruned event of the serial expansion.** The static failure mass is paid once,
and no factor for rounds, pages or the width multiplies the verifier. -/
theorem pruned_grouped (hl : ∀ P w H, LayerStep p P w H N)
    {b : Parallel.Adversary N OnlyH} {q : ℕ} (hb : Parallel.Bounded b q p.limit) :
    prunedWin p (Parallel.serial N b) ≤ Parallel.event p N q ^ 2 + Parallel.commitment p := by
  let _ := p.params
  exact avg_le fun P ↦ avg_le fun w ↦ integrate_parallel p P w (Parallel.serial N b) N q
    fun H hc ↦ sector_grouped p P w H N hc (hl P w H) hb

end leanSphincs.QuantumGame.Qrom.Parallel
