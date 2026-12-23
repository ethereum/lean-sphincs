module

public import Proof.Qrpm.Assembly.MassAssembly

public import Proof.Qrpm.Parallel.Groups
public import Proof.Qrpm.Assembly.ProgrammedCost
public import Proof.Qrpm.Assembly.SingleBound

@[expose] public section

/-!
# The grouped hybrid of the parallel QRPM game

The clean hardware comparison of the scalar proof (`Staged.Joint.hybrid`) at the serial expansion
`b = serial P a` of a parallel adversary with `q` layers. The scalar program makes `6 P q` sponge
calls; charging each at the averaged single-source weight `u' = Joint.wtU = (1 + 2^-70) 2^-160`
(`Joint.avg_srcWeight_le`: `2^-160`, twice that on the `2^-70` heavy keys) gives the total sponge
mass `μ ≤ 6 W u'` with `W = P q`, and the read mass `ν ≤ Kp u'` with `Kp = graphReads p`
(`uavg_portMass_le_weighted`, on the **uncut** scalar program, before any pruning or static
projection).
The grouped witness has the same channel in both runtimes, total lane mass at most `μ` and read
mass at most `ν`, with at most `6 q` quantum calls on every path. Cauchy-Schwarz over the `6 q`
sublayers only gives

  `√(4 · 6q · μ) + √ν = 12 q √P √(1 + 2^-70) / 2^80 + √(Kp u')`

(`hiddenAmp`; `hiddenAmp_search` at `u = 2^-160`), instead of the scalar `12 P q / 2^80`;
`Ledger.grouped_le` rounds it up to `(12 + 2^-56) x + 2^-56`.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphCost Spec
  Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint Round

/-! ## Scalar masses from a single source -/

section scalar

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)]

/-- The read mass is the port mass of the read ports. -/
theorem readMass_le_readPort (h : Set Z) (k k' : Set X) (i : (recHwSpec X Z S M).Port)
    (σ : Matrix ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M)))
      ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M))) ℂ) :
    readMass h k k' i σ ≤ portMass (fun i ↦ Qrom.Mass.readPort i = true) h k k' i σ := by
  rcases i with (((_ | _ | _) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩)) | c) | T
  all_goals exact le_rfl

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {good : LazyProg X Z S D → Prop} {B : QReg} {β : Type}

/-- **Scalar masses from one source.** With at most `n` calls at the ports `Q` on every path, all
of them observed by the invariant, a source of weight `κ` bounds the averaged port mass by
`n κ`. -/
theorem uavg_portMass_le (m₀ : Finset S × M) (y : QComp (tmplSpec X Z S D M good) U B β)
    (hy : Disc y ∅) (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (inv v)) (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X) (κ : ℝ≥0∞)
    (src : Qrpm.Mass.Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ)
    (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q]
    (ho : ∀ i, Q i → Support.observe i) {n : ℕ}
    (hN : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦ if Q i then 1 else 0) n) :
    uavg (fun v ↦ (runtimeR m₀).totalWeight .instruments (portMass Q (H v) (K v) (K' v))
      (realizeT v y) ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤
      n * κ := by
  let ρ := (SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init
  let e : ((s : S) → D s) ≃ Unit × ((s : S) → D s) := (Equiv.punitProd _).symm
  unfold uavg
  refine avg_le_of_sum_le e _ _ fun _ ↦ ?_
  have hv := fun j ↦ (viewBy_runtimeR_of_disc .instruments m₀ y ∅ hy (fun _ ↦ ρ.matrix)
    (lazy_const (D := D) _ ρ.matrix) (fun _ ↦ suppAt_empty _ _) j).viewByOn (fun i ↦ i.isLeft = true)
  exact (Qrpm.Mass.sum_totalWeight_portMass_runtimeR_le_inv .instruments Q m₀ (fun r ↦ r.2.2.1)
    (fun v ↦ realizeT v y) (fun _ ↦ ρ.matrix) (fun _ ↦ ρ.posSemidef) hv inv
    (fun v ↦ (hs v).mono _ fun i _ _ h hi ↦ h (ho i hi)) H K K' κ src hN).trans
      (Qrom.Mass.sum_mul_trace_le _ _ (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one) _)

/-- **Scalar masses from one source, weighted**: as `uavg_portMass_le`, with a source weight
`κ v` depending on the hidden values; the bound is `n` times its average. -/
theorem uavg_portMass_le_weighted (m₀ : Finset S × M)
    (y : QComp (tmplSpec X Z S D M good) U B β)
    (hy : Disc y ∅) (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (inv v)) (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X)
    (κ : ((s : S) → D s) → ℝ≥0∞)
    (src : Qrpm.Mass.SourcesW X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ)
    (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q]
    (ho : ∀ i, Q i → Support.observe i) {n : ℕ}
    (hN : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦ if Q i then 1 else 0) n) :
    uavg (fun v ↦ (runtimeR m₀).totalWeight .instruments (portMass Q (H v) (K v) (K' v))
      (realizeT v y) ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤
      n * uavg κ := by
  let ρ := (SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init
  have hv := fun j ↦ (viewBy_runtimeR_of_disc .instruments m₀ y ∅ hy (fun _ ↦ ρ.matrix)
    (lazy_const (D := D) _ ρ.matrix) (fun _ ↦ suppAt_empty _ _) j).viewByOn (fun i ↦ i.isLeft = true)
  have h := Qrpm.Mass.sum_totalWeight_portMass_runtimeR_le_inv_weighted .instruments Q m₀
    (fun r ↦ r.2.2.1) (fun v ↦ realizeT v y) (fun _ ↦ ρ.matrix) (fun _ ↦ ρ.posSemidef) hv inv
    (fun v ↦ (hs v).mono _ fun i _ _ h hi ↦ h (ho i hi)) H K K' κ src hN
  have ht : ENNReal.ofReal ρ.matrix.trace.re ≤ 1 := ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one
  unfold uavg
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) zero_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  calc κ v * ((n : ℝ≥0∞) * ENNReal.ofReal ρ.matrix.trace.re) ≤ κ v * ((n : ℝ≥0∞) * 1) := by
        gcongr
    _ = (n : ℝ≥0∞) * κ v := by ring

end scalar

/-! ## The hybrid term -/

/-- **The grouped hybrid term** `√(4 · 6q · μ) + √ν` at `μ = 6 W u'`, `ν = Kp u'`, `W = P q`, with
`u' = Joint.wtU = (1 + 2^-70) 2^-160` the averaged single-source weight. -/
noncomputable def hiddenAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * Joint.wtU))) ^ (2⁻¹ : ℝ) +
    (graphReads p * Joint.wtU) ^ (2⁻¹ : ℝ)

/-- **The search term is `12 x`**, `x = q √P / 2^80`, at the weight `2^-160`: the width enters
under the square root. -/
theorem hiddenAmp_search (P q : ℕ) :
    (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) ^
      (2⁻¹ : ℝ) = 12 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80 := by
  have h : 4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) =
      (12 * q) ^ 2 * ((P : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    push_cast
    ring
  rw [h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Qrpm.Mass.sqrt_sq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Curves.root_inv_pow' 80 160 rfl, div_eq_mul_inv,
    mul_assoc (12 * (q : ℝ≥0∞))]

end leanSphincs.QuantumGame.Parallel.Qrpm

end
