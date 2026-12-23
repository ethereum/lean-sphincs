module

public import Proof.Qrpm.Parallel.Difference

@[expose] public section

/-!
# Mixed sublayers of every width

`Round.mixSpec X Z S M' P` has one sublayer port of the fixed width `P`. A wide adversary has
rounds of any width, so its grouped program needs sublayers of every width in one signature:
`wlayerSpec` has the ports `⟨w, b⟩` with `b : Fin w → SpongePort`, and the operator at such a
port is the sublayer operator of width `w` (`layerKraus2`, `layerKraus1`). Every per-port fact of
`Round` and `Difference` is stated for a port vector of any width and applies at `b`.

* `wmixSpec`, `wmixR`, `wmix1R`: the grouped signature and runtimes, with the labels, masses and
  clock of `Round` (`wmixCls`, `wmixLaneMass`, `wmixClock`, …).
* `sqrt_win_wmix1R_le_total`, `uavg_win_wmix1R_le_total`: with at most `n` quantum calls on every
  path, `√P₁ ≤ √P₂ + √(4 n μ) + √ν`, exactly as for one width.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {N : ℕ}

variable (X Z) in
/-- **Sublayers of every width**: one simultaneous call of `w` sponge lanes with ports `b`. -/
@[reducible]
def wlayerSpec (N : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Σ w : Fin (N + 1), Fin w → SpongePort
  In b := QReg.of (Lane X Z b.2)
  Out b := QReg.of (Lane X Z b.2)
  Result _ := Unit

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

variable (X Z S M') in
/-- **The grouped signature of every width**: runtime 2's ports with record ports, then the
sublayer ports. -/
@[reducible]
def wmixSpec (N : ℕ) : QuantumOracleSpec.{0, 0} :=
  (recHwSpec X Z S M').sum (wlayerSpec X Z N)

variable [AddCommGroup X] [AddCommGroup Z]

section kraus

variable {M : Type} [Fintype M] [DecidableEq M]

variable (X Z M) in
noncomputable def wlayerKraus2 (N : ℕ) : ∀ b : (wlayerSpec X Z N).Port, (wlayerSpec X Z N).Result b →
    Matrix ((wlayerSpec X Z N).Out b × QReg.of (HwReg X Z M))
      ((wlayerSpec X Z N).In b × QReg.of (HwReg X Z M)) ℂ :=
  fun b ↦ layerKraus2 X Z M b.1 b.2

variable (X Z M) in
noncomputable def wlayerKraus1 (N : ℕ) (L : Hw X Z) : ∀ b : (wlayerSpec X Z N).Port,
    (wlayerSpec X Z N).Result b →
      Matrix ((wlayerSpec X Z N).Out b × QReg.of (HwReg X Z M))
        ((wlayerSpec X Z N).In b × QReg.of (HwReg X Z M)) ℂ :=
  fun b ↦ layerKraus1 X Z M L b.1 b.2

variable (X Z M) in
noncomputable def wlayerStep2 (N : ℕ) : ∀ b : (wlayerSpec X Z N).Port,
    SubInstrument ((wlayerSpec X Z N).In b × QReg.of (HwReg X Z M))
      ((wlayerSpec X Z N).Out b × QReg.of (HwReg X Z M)) ((wlayerSpec X Z N).Result b) :=
  fun b ↦ layerStep2 X Z M b.1 b.2

variable (X Z M) in
noncomputable def wlayerStep1 (N : ℕ) (L : Hw X Z) : ∀ b : (wlayerSpec X Z N).Port,
    SubInstrument ((wlayerSpec X Z N).In b × QReg.of (HwReg X Z M))
      ((wlayerSpec X Z N).Out b × QReg.of (HwReg X Z M)) ((wlayerSpec X Z N).Result b) :=
  fun b ↦ layerStep1 X Z M L b.1 b.2

theorem wlayerStep2_branch (b : (wlayerSpec X Z N).Port) (r : Unit) :
    (wlayerStep2 X Z M N b).branch r = MatrixMap.conj (wlayerKraus2 X Z M N b r) :=
  rfl

theorem wlayerStep1_branch (L : Hw X Z) (b : (wlayerSpec X Z N).Port) (r : Unit) :
    (wlayerStep1 X Z M N L b).branch r = MatrixMap.conj (wlayerKraus1 X Z M N L b r) :=
  rfl

end kraus

section runtimes

variable [Nonempty X] [Nonempty Z]

variable (X Z) in
/-- **The grouped runtime 2 of every width.** -/
@[reducible]
noncomputable def wmixR (N : ℕ) (m₀ : Finset S × M') : QuantumRuntime (wmixSpec X Z S M' N) :=
  (runtimeR (X := X) (Z := Z) m₀).extend (t := wlayerSpec X Z N) (wlayerStep2 X Z (Finset S × M') N)

variable (X Z) in
/-- **The grouped runtime 1 of every width.** -/
@[reducible]
noncomputable def wmix1R (N : ℕ) (L : Hw X Z) (m₀ : Finset S × M') : QuantumRuntime (wmixSpec X Z S M' N) :=
  (runtime1R X Z L m₀).extend (t := wlayerSpec X Z N) (wlayerStep1 X Z (Finset S × M') N L)

variable (X Z S M') in
noncomputable abbrev wmixKraus2 (N : ℕ) (m₀ : Finset S × M') :
    ∀ i : (wmixSpec X Z S M' N).Port, (wmixSpec X Z S M' N).Result i →
      Matrix ((wmixSpec X Z S M' N).Out i × QReg.of (HwReg X Z (Finset S × M')))
        ((wmixSpec X Z S M' N).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ :=
  sumKraus (s := recHwSpec X Z S M') (t := wlayerSpec X Z N)
    (sumKraus (s := hwSpec X Z (Finset S × M')) (t := recSpec S M') (kraus2 X Z m₀)
      fun T m ↦ recKraus (X := X) (Z := Z) T m)
    (wlayerKraus2 X Z (Finset S × M') N)

variable (X Z S M') in
noncomputable abbrev wmixKraus1 (N : ℕ) (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i : (wmixSpec X Z S M' N).Port, (wmixSpec X Z S M' N).Result i →
      Matrix ((wmixSpec X Z S M' N).Out i × QReg.of (HwReg X Z (Finset S × M')))
        ((wmixSpec X Z S M' N).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ :=
  sumKraus (s := recHwSpec X Z S M') (t := wlayerSpec X Z N)
    (sumKraus (s := hwSpec X Z (Finset S × M')) (t := recSpec S M') (kraus1 X Z L m₀)
      fun T m ↦ recKraus (X := X) (Z := Z) T m)
    (wlayerKraus1 X Z (Finset S × M') N L)

theorem wmixR_branch (m₀ : Finset S × M') :
    ∀ i r, ((wmixR X Z N m₀).step i).branch r = MatrixMap.conj (wmixKraus2 X Z S M' N m₀ i r) :=
  extend_branch_eq_conj _ _
    (extend_branch_eq_conj (t := recSpec S M') (runtime2 X Z m₀) recStep (runtime2_branch m₀)
      fun T r ↦ recStep_branch T r)
    wlayerStep2_branch

theorem wmix1R_branch (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i r, ((wmix1R X Z N L m₀).step i).branch r =
      MatrixMap.conj (wmixKraus1 X Z S M' N L m₀ i r) :=
  extend_branch_eq_conj _ _
    (extend_branch_eq_conj (t := recSpec S M') (runtime1 X Z L m₀) recStep (runtime1_branch L m₀)
      fun T r ↦ recStep_branch T r)
    (wlayerStep1_branch L)

end runtimes

/-! ## The labels -/

variable (X Z S M') in
def wmixCls (N : ℕ) : (wmixSpec X Z S M' N).Port → Bool
  | .inl i => extCls X Z (Finset S × M') (recSpec S M') i
  | .inr _ => false

variable (S M') in
def wmixLabMap (N : ℕ) :
    ∀ i : (wmixSpec X Z S M' N).Port, (wmixSpec X Z S M' N).Result i → Hw X Z → Hw X Z
  | .inl i, r => hwLabMap i r
  | .inr _, _ => id

variable (S M') in
def wmixHidSet (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) : (wmixSpec X Z S M' N).Port → Set (Hw X Z)
  | .inl i => readHidSet Hh Hk Hk' i
  | .inr _ => ∅

theorem hwLab_wmixKraus2 (m₀ : Finset S × M') (i : (wmixSpec X Z S M' N).Port)
    (r : (wmixSpec X Z S M' N).Result i) (o : (wmixSpec X Z S M' N).Out i)
    (d' : HwReg X Z (Finset S × M')) (j : (wmixSpec X Z S M' N).In i)
    (d : HwReg X Z (Finset S × M')) (h : wmixKraus2 X Z S M' N m₀ i r (o, d') (j, d) ≠ 0) :
    hwLab d' = wmixLabMap S M' N i r (hwLab d) := by
  rcases i with i | b
  · exact hwLab_sumKraus2 m₀ i r o d' j d h
  · exact congrArg Prod.fst (hwPort_ne_zero_snd _ h)

theorem hwLab_wmixKraus1 (L : Hw X Z) (m₀ : Finset S × M')
    (i : (wmixSpec X Z S M' N).Port) (r : (wmixSpec X Z S M' N).Result i)
    (o : (wmixSpec X Z S M' N).Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (wmixSpec X Z S M' N).In i) (d : HwReg X Z (Finset S × M'))
    (h : wmixKraus1 X Z S M' N L m₀ i r (o, d') (j, d) ≠ 0) :
    hwLab d' = wmixLabMap S M' N i r (hwLab d) := by
  rcases i with i | b
  · exact hwLab_sumKraus1 L m₀ i r o d' j d h
  · exact congrArg Prod.fst (hwPort_ne_zero_snd _ h)

theorem wmixKraus_eq_of_not_mem_wmixHidSet {Hh : Set Z} {Hk Hk' : Set X} (L : Hw X Z)
    (m₀ : Finset S × M') (hL : Covers L Hh Hk Hk') (i : (wmixSpec X Z S M' N).Port)
    (hi : wmixCls X Z S M' N i = true) (r : (wmixSpec X Z S M' N).Result i)
    (o : (wmixSpec X Z S M' N).Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (wmixSpec X Z S M' N).In i) (d : HwReg X Z (Finset S × M'))
    (hd : hwLab d ∉ wmixHidSet S M' N Hh Hk Hk' i) :
    wmixKraus2 X Z S M' N m₀ i r (o, d') (j, d) = wmixKraus1 X Z S M' N L m₀ i r (o, d') (j, d) := by
  rcases i with i | b
  · exact sumKraus_eq_of_not_mem_readHidSet L m₀ hL i hi r o d' j d hd
  · exact absurd hi (by simp [wmixCls])

noncomputable def wmixReadMass (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (t := wlayerSpec X Z N) (D := QReg.of (HwReg X Z (Finset S × M')))
    (readMass (S := S) (M' := M') Hh Hk Hk') fun _ _ ↦ 0

theorem clsMass_wmixHidSet (Hh : Set Z) (Hk Hk' : Set X) :
    clsMass (D := QReg.of (HwReg X Z (Finset S × M'))) (wmixCls X Z S M' N) hwLab
      (wmixHidSet S M' N Hh Hk Hk') = wmixReadMass (S := S) (M' := M') N Hh Hk Hk' := by
  funext i σ
  rcases i with i | b
  · exact congrFun (congrFun (clsMass_readHidSet (S := S) (M' := M') Hh Hk Hk') i) σ
  · simp [clsMass, wmixCls, wmixReadMass, sumWeight]

variable (S M') in
noncomputable def wmixLaneMass (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := wlayerSpec X Z N)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun b σ ↦ ∑ j, laneMass Hh Hk Hk' b.2 j σ

variable (S M') in
noncomputable def wmixWeight (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := wlayerSpec X Z N)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (extWeight (t := recSpec S M') (hiddenMass Hh Hk Hk')) fun b ↦ layerMass Hh Hk Hk' b.2

variable (S M') in
noncomputable def wmixQMass (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := wlayerSpec X Z N)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun b ↦ layerMass Hh Hk Hk' b.2

variable (X Z S M') in
/-- One unit per scalar sponge call and per sublayer, of any width. -/
def wmixClock (N : ℕ) (i : (wmixSpec X Z S M' N).Port) : ℕ :=
  if wmixCls X Z S M' N i then 0 else 1

/-! ## The graded hybrid -/

section weights

theorem wmixQMass_eq (Hh : Set Z) (Hk Hk' : Set X) :
    wmixQMass S M' N Hh Hk Hk' = fun i σ ↦
      if wmixCls X Z S M' N i then 0 else wmixWeight S M' N Hh Hk Hk' i σ := by
  funext i σ
  rcases i with i | b
  · exact congrFun (congrFun (spongeMass_eq (S := S) (M' := M') Hh Hk Hk') i) σ
  · rfl

theorem wmixQMass_le_wmixLaneMass (Hh : Set Z) (Hk Hk' : Set X)
    (i : (wmixSpec X Z S M' N).Port) (σ) :
    wmixQMass S M' N Hh Hk Hk' i σ ≤ wmixLaneMass S M' N Hh Hk Hk' i σ := by
  rcases i with i | b
  · exact le_rfl
  · exact layerMass_le_sum Hh Hk Hk' b.2 σ

variable [Nonempty X] [Nonempty Z]

theorem krausWeight_wmix_le {Hh : Set Z} {Hk Hk' : Set X} (L : Hw X Z)
    (m₀ : Finset S × M') (hL : Covers L Hh Hk Hk') (i : (wmixSpec X Z S M' N).Port)
    {σ : Matrix ((wmixSpec X Z S M' N).In i × QReg.of (HwReg X Z (Finset S × M')))
      ((wmixSpec X Z S M' N).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ}
    (hσ : σ.PosSemidef) :
    krausWeight (fun i r ↦ wmixKraus2 X Z S M' N m₀ i r - wmixKraus1 X Z S M' N L m₀ i r) i σ ≤
      4 * wmixWeight S M' N Hh Hk Hk' i σ := by
  rcases i with i | b
  · refine (krausWeight_sumKraus_sub_inl (s := recHwSpec X Z S M') (t := wlayerSpec X Z N)
      (D := QReg.of (HwReg X Z (Finset S × M'))) _ _ _ _ i σ).trans_le ?_
    exact krausWeight_le_hidden_extend (t := recSpec S M') L m₀ hL
      (fun T m ↦ recKraus (X := X) (Z := Z) T m) i hσ
  · refine (krausWeight_sum_inr (s := recHwSpec X Z S M') (t := wlayerSpec X Z N) _ b σ).trans_le ?_
    exact tsum_layer_sub_le L hL b.2 hσ

end weights

variable [Nonempty X] [Nonempty Z]

variable {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ] {Hh : Set Z} {Hk Hk' : Set X}

theorem sqrt_win_wmix1R_le_graded (L : Hw X Z) (m₀ : Finset S × M')
    (hL : Covers L Hh Hk Hk') (x : QuantumComp Λ (wmixSpec X Z S M' N) Xf A) (ρ : SubState A)
    (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) :
    (wmix1R X Z N L m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (wmixR X Z N m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        ∑' n, (4 * kindWeight (wmixR X Z N m₀) I (wmixCls X Z S M' N)
          (wmixWeight S M' N Hh Hk Hk') x
            (ρ.matrix ⊗ₖ (wmixR X Z N m₀).init.matrix) n) ^ (2⁻¹ : ℝ) +
        (wmixR X Z N m₀).totalWeight I (wmixReadMass N Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (wmixR X Z N m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_outcomeLawWith_le_graded I (initHw X Z m₀)
    (wmixR_branch m₀) (wmix1R_branch L m₀)
    (cls := wmixCls X Z S M' N) (κ := hwLab) (F := wmixLabMap S M' N)
    (S := wmixHidSet S M' N Hh Hk Hk') (hwLab_wmixKraus2 m₀) (hwLab_wmixKraus1 L m₀)
    (wmixKraus_eq_of_not_mem_wmixHidSet L m₀ hL) (hwEmpty X Z) (querySupportedOn_initHw m₀)
    x ρ f hE
  rw [clsMass_wmixHidSet] at h
  refine h.trans (add_le_add (add_le_add le_rfl
    (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow ?_ (by norm_num))) le_rfl)
  refine le_of_le_of_eq ?_ (kindWeight_const_mul (wmixR X Z N m₀) I (wmixCls X Z S M' N)
    (w := wmixWeight S M' N Hh Hk Hk') 4 x _ n)
  exact kindWeight_mono _ I _ (fun i σ hσ ↦ krausWeight_wmix_le L m₀ hL i hσ) x
    (ρ.prod (wmixR X Z N m₀).init).posSemidef n

theorem sqrt_win_wmix1R_le_total (L : Hw X Z) (m₀ : Finset S × M')
    (hL : Covers L Hh Hk Hk') (x : QuantumComp Λ (wmixSpec X Z S M' N) Xf A) (ρ : SubState A)
    (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (n : ℕ)
    (hn : IFreeM.IsChargeBound x (portCharge (wmixClock X Z S M' N)) n) :
    (wmix1R X Z N L m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (wmixR X Z N m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        (4 * (n * (wmixR X Z N m₀).totalWeight I (wmixQMass S M' N Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (wmixR X Z N m₀).init.matrix))) ^ (2⁻¹ : ℝ) +
        (wmixR X Z N m₀).totalWeight I (wmixReadMass N Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (wmixR X Z N m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
  refine (sqrt_win_wmix1R_le_graded I L m₀ hL x ρ f hE).trans
    (add_le_add (add_le_add le_rfl ((tsum_rpow_kindWeight_le (wmixR X Z N m₀) I _ x hn
      _ 4).trans_eq ?_)) le_rfl)
  rw [wmixQMass_eq, mul_left_comm]
  rfl

theorem totalWeight_wmixQMass_le (m₀ : Finset S × M')
    (x : QuantumComp Λ (wmixSpec X Z S M' N) Xf A) {ρ : Matrix (A × QReg.of (HwReg X Z
      (Finset S × M'))) (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ} (hρ : ρ.PosSemidef) :
    (wmixR X Z N m₀).totalWeight I (wmixQMass S M' N Hh Hk Hk') x ρ ≤
      (wmixR X Z N m₀).totalWeight I (wmixLaneMass S M' N Hh Hk Hk') x ρ :=
  totalWeight_mono_weight I _ (fun i σ _ ↦ wmixQMass_le_wmixLaneMass Hh Hk Hk' i σ) x hρ

/-- **Sublayers of every width summed, averaged.** -/
theorem uavg_win_wmix1R_le_total {Θ : Type*} [Fintype Θ] (L : Θ → Hw X Z)
    (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X) (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (wmixSpec X Z S M' N) Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (n : ℕ)
    (hn : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge (wmixClock X Z S M' N)) n)
    (μ ν : ℝ≥0∞)
    (hμ : uavg (fun θ ↦ (wmixR X Z N m₀).totalWeight I
      (wmixLaneMass S M' N (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (wmixR X Z N m₀).init.matrix)) ≤ μ)
    (hν : uavg (fun θ ↦ (wmixR X Z N m₀).totalWeight I
      (wmixReadMass N (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (wmixR X Z N m₀).init.matrix)) ≤ ν) :
    uavg (fun θ ↦ (wmix1R X Z N (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦ (wmixR X Z N m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        (4 * (n * μ)) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)) ^ 2 := by
  set T : Θ → ℝ≥0∞ := fun θ ↦ (wmixR X Z N m₀).totalWeight I
    (wmixLaneMass S M' N (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
      ((ρ θ).matrix ⊗ₖ (wmixR X Z N m₀).init.matrix) with hT
  have hz : ∀ (c : ℝ≥0∞), ∑' k : ℕ, (4 * if k = 0 then c else 0) ^ (2⁻¹ : ℝ) =
      (4 * c) ^ (2⁻¹ : ℝ) := fun c ↦ by
    rw [tsum_eq_single 0 fun k hk ↦ by
      simp [hk, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]]
    simp
  have hθ : ∀ θ, (wmix1R X Z N (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E ^ (2⁻¹ : ℝ) ≤
      (wmixR X Z N m₀).evalDistMap I (x θ) (ρ θ) (f θ) E ^ (2⁻¹ : ℝ) +
        ∑' k : ℕ, (4 * if k = 0 then (n : ℝ≥0∞) * T θ else 0) ^ (2⁻¹ : ℝ) +
        (wmixR X Z N m₀).totalWeight I (wmixReadMass N (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
          ((ρ θ).matrix ⊗ₖ (wmixR X Z N m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
    intro θ
    rw [hz]
    refine (sqrt_win_wmix1R_le_total I (L θ) m₀ (hL θ) (x θ) (ρ θ) (f θ) hE n (hn θ)).trans
      (add_le_add (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))) le_rfl)
    gcongr
    exact totalWeight_wmixQMass_le I m₀ (x θ) ((ρ θ).prod (wmixR X Z N m₀).init).posSemidef
  refine (uavg_le_of_hybrid_graded _ _ _ _ hθ).trans ?_
  have hu : ∀ k : ℕ, uavg (fun θ ↦ if k = 0 then (n : ℝ≥0∞) * T θ else 0) =
      if k = 0 then (n : ℝ≥0∞) * uavg T else 0 := fun k ↦ by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, uavg_const_mul]
    · simp [hk, uavg]
  simp only [hu, hz]
  exact pow_le_pow_left₀ zero_le (add_le_add (add_le_add le_rfl
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ zero_le)
      zero_le) (by norm_num)))
    (ENNReal.rpow_le_rpow hν (by norm_num))) 2

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
