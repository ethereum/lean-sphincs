module

public import Proof.Qrom.Multi.BookBase

@[expose] public section

/-!
# One parallel layer keeps the book of `n` users

A direct layer of width `N` on the global comparison runtime `oracleₙ n = runtimeR (emptyₙ n)`
(`hwLayer (emptyₙ n)`) is a program of sponge calls and framed local operations without signing
requests: every decompressed support survives (`Cut.flow_preserve` with
`Trial.dsupp_post_sponge`), hence the stable register, while the record and context are
untouched. With the global target frozen at every completion, the fresh bound of every slice
(`freshBound_eventₙ`) gives the averaged layer estimate (`cellTarget_layer_rule`):

`√bank(layer ρ) ≤ √bank ρ + √N √(rate · wt ρ)`,

with no distinctness of addresses, no separation of users and no pair term. This is the `layer`
law of `GroupedRules` with coefficient `√N` for both forecasts.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Assembly Qrom.Assembly.Staged
  StaticWave.Cut Qrom.Assembly.Coordinates _root_.Quantum.QuantumRuntime
open scoped ENNReal

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance gmemDecLayer [Params] {n : ℕ} :
    DecidableEq (GMem n Coord Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  {H : Address → DigestResponse} {B : QReg} {N : ℕ}

/-- The width coefficient of one layer. -/
noncomputable def widthₙ (N : ℕ) : ℝ≥0∞ := (N : ℝ≥0∞) ^ (2⁻¹ : ℝ)

/-- The state map of one direct layer on the global comparison runtime. -/
noncomputable abbrev layerₙ (p : Profile) (n N : ℕ) :
    LayerMap (Parallel.reg N (Parallel.wiresOf Address DigestResponse)) (BookD p n) :=
  letI := p.params
  hwLayer (emptyₙ n)

/-- **A layer keeps the stable register.** -/
theorem stableₙ_layer {j : BookH p n} (b : Fin N → Unit) (E : QReg)
    (e : B ≃ Parallel.reg N (Parallel.wiresOf Address DigestResponse) b × E)
    {ρ : SubState (B × BookD p n)} (hρ : Stableₙ p A w H j ρ) :
    Stableₙ p A w H j (layerₙ p n N b E e ρ) := by
  let _ := p.params
  refine hρ.of_dsupp fun G hG ↦ ?_
  exact flow_preserve (fun _ : Unit ↦ .h) (oracleₙ n) (Q := fun σ ↦ Trial.DSupp G σ)
    (fun _ hf ↦ Trial.DSupp.tsum hf) (fun _ b _ h ↦ Trial.dsupp_dframe _ b h)
    (fun _ E e _ h ↦ Trial.dsupp_post_sponge (emptyₙ n) G .h E e () h)
    _ (Parallel.callMacro_charge_signing b E e) ρ hG

variable {Q : Type} (T : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → T.Res)

/-- **A layer keeps validity**: the record and context are untouched. -/
theorem bookOf_valid_layer (b : Fin N → Unit) (E : QReg)
    (e : B ≃ Parallel.reg N (Parallel.wiresOf Address DigestResponse) b × E) (j : BookH p n)
    (cl : BookC n) (cap : Q → ℕ) (ρ : SubState (B × BookD p n))
    (hv : (bookOf p A w H T res).valid j cl cap ρ) :
    (bookOf p A w H T res).valid j cl cap (layerₙ p n N b E e ρ) :=
  ⟨hv.1, stableₙ_layer b E e hv.2⟩

/-- **The layer law** (`GroupedRules.layer`): one direct layer of width `N` keeps validity, does
not increase the weight and moves one unit `√N` of the coefficient into the bank. -/
theorem bookOf_layer (b : Fin N → Unit) (E : QReg)
    (e : B ≃ Parallel.reg N (Parallel.wiresOf Address DigestResponse) b × E) (j : BookH p n)
    (cl : BookC n) (cap : Q → ℕ) (ρ : SubState (B × BookD p n))
    (hv : (bookOf p A w H T res).valid j cl cap ρ) :
    let σ := layerₙ p n N b E e ρ
    (bookOf p A w H T res).valid j cl cap σ ∧ wt σ ≤ wt ρ ∧
      (bookOf p A w H T res).bank j cap σ ^ (2⁻¹ : ℝ) ≤
        (bookOf p A w H T res).bank j cap ρ ^ (2⁻¹ : ℝ) +
          widthₙ N * ((bookOf p A w H T res).rate j cap * wt ρ) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  exact cellTarget_layer_rule T res seenₙ (emptyₙ n)
    (fun j d _ _ z ↦ targetsₙ p A w H j d z) (rateₙ p) (rateₙ_ne_top p)
    (fun j d W m t ↦ freshBound_eventₙ p w H j d W m t) (validₙ p A w H) 4096 (2 ^ 44)⁻¹
    (fun b E e j cl cap ρ hv ↦ bookOf_valid_layer T res b E e j cl cap ρ hv) b E e j cl cap ρ hv

end leanSphincs.QuantumGame.Multi.Shared

end
