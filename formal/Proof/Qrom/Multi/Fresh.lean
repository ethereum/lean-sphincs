module

public import Proof.Qrom.Multi.Registry
public import Proof.Quantum.Parallel.Fresh
public import Proof.Quantum.Parallel.Forecast

@[expose] public section

/-!
# One fresh layer against the global target operator

The global targets `targetsₙ` are frozen during a direct layer. Their density bound
`card_targetsₙ_div_le` gives the fresh bound of every slice at every grade
(`freshBound_eventₙ`), with the rate `rateₙ d = 2^-144 + sup_u price (d u)` and no
user-dependent prefactor. The generic layer theorem
`Quantum.Parallel.rpow_inv_two_potential_serialOp_cellTargetBad_le` then gives, for the `P`
framed calls of a layer on the one shared hardwired register, any spectator and any positive
semidefinite input (`layer_eventₙ`):

`√mass(E, layer ρ) ≤ √mass(E, ρ) + √(P · 6 rateₙ d · tr ρ)`.

No measurement of address patterns, distinctness promise or sequential separation of users.
`layer_eventₙ_le` weakens the rate to any upper bound. For a pooled completion, one multiset for
every user, the scalar mixing over forecasts (`Cut.forecast_layer`) applies unchanged
(`pooled_layer`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Parallel
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Staged leanSphincs.Quantum.Fibers
open scoped ENNReal ComplexOrder

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (w : Fin n → @Staged.World p.params)
  (H : Address → DigestResponse) (j : Fin n → @Journal p.params)

/-- **The fresh bound of every slice of the global event**, at every grade. -/
theorem freshBound_eventₙ {M : Type} (d : Fin n → Multiset (@ForsPrice.View p.params))
    (W : Hw DigestResponse Address) (m : M) (t : ℕ) :
    FreshBound (slice (eventₙ (M := M) p A w H j d) W m) t (rateₙ p d) :=
  freshBound_slice_cellTargetBad (tgt := fun _ _ z ↦ targetsₙ p A w H j d z) W m
    (fun z _ ↦ card_targetsₙ_div_le d z) t

theorem upClosed_eventₙ {M : Type} (d : Fin n → Multiset (@ForsPrice.View p.params))
    (W : Hw DigestResponse Address) (m : M) :
    UpClosed (slice (eventₙ (M := M) p A w H j d) W m) :=
  upClosed_slice_cellTargetBad W m

variable {M E : Type} [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]

/-- **The `6 P ε(d)` layer bound for the global event.** For `N` framed calls of `h` in sequence
on the one shared hardwired register, every `W₀`, `m₀`, spectator `E` and positive semidefinite
`ρ`. -/
theorem layer_eventₙ (N : ℕ) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (W₀ : Hw DigestResponse Address) (m₀ : M)
    {ρ : Matrix (Lane N Address DigestResponse E × HwReg DigestResponse Address M)
      (Lane N Address DigestResponse E × HwReg DigestResponse Address M) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (hwProjector (eventₙ p A w H j d))
        (MatrixMap.conj (serialOp (P := N) (E := E)
          ((spongeHardwired DigestResponse Address W₀ m₀).U .h) N) ρ) ^ (2⁻¹ : ℝ) ≤
      potential (hwProjector (eventₙ p A w H j d)) ρ ^ (2⁻¹ : ℝ) +
        ((N : ℝ≥0∞) * (6 * rateₙ p d) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_potential_serialOp_cellTargetBad_le (P := N) (E := E)
    (fun _ _ z ↦ targetsₙ p A w H j d z) (rateₙ_ne_top p d)
    (fun W m t ↦ freshBound_eventₙ p w H j d W m t) W₀ m₀ hρ

/-- The layer bound at any upper bound `r` of the rate. -/
theorem layer_eventₙ_le (N : ℕ) (d : Fin n → Multiset (@ForsPrice.View p.params)) {r : ℝ≥0∞}
    (hr : rateₙ p d ≤ r) (W₀ : Hw DigestResponse Address) (m₀ : M)
    {ρ : Matrix (Lane N Address DigestResponse E × HwReg DigestResponse Address M)
      (Lane N Address DigestResponse E × HwReg DigestResponse Address M) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (hwProjector (eventₙ p A w H j d))
        (MatrixMap.conj (serialOp (P := N) (E := E)
          ((spongeHardwired DigestResponse Address W₀ m₀).U .h) N) ρ) ^ (2⁻¹ : ℝ) ≤
      potential (hwProjector (eventₙ p A w H j d)) ρ ^ (2⁻¹ : ℝ) +
        ((N : ℝ≥0∞) * (6 * r) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  refine (layer_eventₙ p w H j N d W₀ m₀ hρ).trans (add_le_add le_rfl ?_)
  gcongr

/-- **The pooled frozen layer**: one completed multiset for every user, mixed over the pooled
forecast of `s` further kept views, at the scalar rate `6 rateH`. -/
theorem pooled_layer {S : Type} [Fintype S] [DecidableEq S] {B : QReg} {N : ℕ}
    (m₀ : Finset S × M) (i : Fin N → Unit) (E : QReg)
    (e : B ≃ Parallel.reg N (Parallel.wiresOf Address DigestResponse) i × E)
    (ρ : SubState (B × Cut.Reg DigestResponse Address S M))
    (D : Multiset (@ForsPrice.View p.params)) (s : ℕ) :
    Cut.predicted (fun D' ↦ eventₙ p A w H j fun _ ↦ D') D s
        (Cut.flow (fun _ : Unit ↦ .h) (runtimeR m₀)
          (Parallel.callMacro (R := Parallel.wiresOf Address DigestResponse) i E e) ρ ()) ^
          (2⁻¹ : ℝ) ≤
      Cut.predicted (fun D' ↦ eventₙ p A w H j fun _ ↦ D') D s ρ ^ (2⁻¹ : ℝ) +
        (N : ℝ≥0∞) ^ (2⁻¹ : ℝ) *
          (Cut.forecast (fun D' ↦ 6 * @rateH p.params D') D s * Cut.wt ρ) ^ (2⁻¹ : ℝ) :=
  Cut.forecast_layer m₀ i E e ρ _ D s _ fun t σ ↦
    layer_eventₙ_le p w H j N (fun _ ↦ t) (rateₙ_const_le p t) (hwEmpty _ _) m₀ σ.posSemidef

end leanSphincs.QuantumGame.Multi.Shared

end
