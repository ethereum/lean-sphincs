module

public import Proof.Qrom.Multi.JudgeHeld
public import Proof.Qrom.Multi.Fresh
public import Proof.Qrom.Assembly.Closed
public import Proof.Qrom.Multi.Journal

@[expose] public section

/-!
# The global terminal bound

The selected user's verifier is run **once** on the output branch, against the one shared
register. With the held leaf of `heldₙ`, the global event `eventₙ` (up-closed slices, fresh bound
`rateₙ d = 2⁻¹⁶⁰ + ⨆ u, price (d u)` at every grade) and at most `920` memory-keeping reads, the
read transport of `JudgeStaged.runtimeR_le_keep` at the tagged coordinates and per-user memories
gives the squared bound (`judgeₙ_le_event`). `JudgeClose.close` turns it into

`√win ≤ √mass(eventₙ, ρ) + 4096·√(6·rateₙ·wt ρ) + 2⁻⁴⁴·√(wt ρ)`

(`terminalₙ`): the constants `4096` and `2⁻⁴⁴` are paid once, on the aggregate event, with no
factor of the number of users, requests or candidates. The grade hypothesis is discharged at the
finite supremum (`supported_sup`), since QROM freshness is uniform over grades.
`terminalₙ_mono` passes to any larger disclosure forecast.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Coordinates
  Qrom.Assembly.Staged Qrom.Assembly.JudgeLeaf Qrom.Assembly.JudgeRead Qrpm.Judge
  leanSphincs.Quantum.Fibers
open scoped ENNReal Kronecker ComplexOrder

attribute [local instance] labelsDec

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
  (H : Qrom.Digests) (j : Fin n → @Journal p.params)

open scoped Classical in
/-- **The selected user's judge against the global event**, squared form. -/
theorem judgeₙ_le_event (o : Multi.Output n) (d : Fin n → Multiset (@ForsPrice.View p.params))
    {N t : ℕ} (htn : t + 920 ≤ N)
    (Inv : Hw DigestResponse Address × (Finset (@Coordₙ p.params n) ×
      (Fin n → @Selector.Memory p.params)) → Prop) (I : @Storeₙ p.params n → Prop)
    (hx : letI := p.params
      Held (T := recSpec (@Coordₙ p.params n) (Fin n → @Selector.Memory p.params))
        (LeafGoodD (eventₙ p A w H j d) Inv I Won 920 0 0) (judgeₙ p A w o) [])
    (ρ : SubState (U × @Storeₙ p.params n))
    (hs : QuerySupportedOn (fun m : U × @Storeₙ p.params n ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg DigestResponse Address
        (Finset (@Coordₙ p.params n) × (Fin n → @Selector.Memory p.params))) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × @Storeₙ p.params n ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ((oracleₙ n).run₂ .instruments (judgeₙ p A w o)).outcomeMeasure ρ Won ≤
      ((920 : ℕ) * (rateₙ p d * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector (eventₙ p A w H j d)) ρ.matrix +
          (920 : ℕ) * keepCost DigestResponse Address (rateₙ p d) *
            ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError DigestResponse Address 920 0 0) *
          ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  let : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact runtimeR_le_keep (S := Coordₙ n) (M' := Fin n → Selector.Memory) (eventₙ p A w H j d)
    (fun W m ↦ upClosed_eventₙ p w H j d W m) (rateₙ_ne_top p d)
    (fun W m ↦ freshBound_eventₙ p w H j d W m (N + 1)) Inv I
    MeasurableSpace.measurableSet_top (emptyₙ n) (judgeₙ p A w o) hx (judgeₙ_calls p A w o)
    (judgeₙ_nonKeep p A w o) htn ρ hs hg

open scoped Classical in
/-- **The selected user's judge in square-root form against the global event.** -/
theorem judgeₙ_sqrt_event (o : Multi.Output n) (d : Fin n → Multiset (@ForsPrice.View p.params))
    {N t : ℕ} (htn : t + 920 ≤ N)
    (Inv : Hw DigestResponse Address × (Finset (@Coordₙ p.params n) ×
      (Fin n → @Selector.Memory p.params)) → Prop) (I : @Storeₙ p.params n → Prop)
    (hx : letI := p.params
      Held (T := recSpec (@Coordₙ p.params n) (Fin n → @Selector.Memory p.params))
        (LeafGoodD (eventₙ p A w H j d) Inv I Won 920 0 0) (judgeₙ p A w o) [])
    (ρ : SubState (U × @Storeₙ p.params n))
    (hs : QuerySupportedOn (fun m : U × @Storeₙ p.params n ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg DigestResponse Address
        (Finset (@Coordₙ p.params n) × (Fin n → @Selector.Memory p.params))) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × @Storeₙ p.params n ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ((oracleₙ n).run₂ .instruments (judgeₙ p A w o)).outcomeMeasure ρ Won ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential (hwProjector (eventₙ p A w H j d)) ρ.matrix) ^ (2⁻¹ : ℝ) +
        4096 * (6 * rateₙ p d * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (2 ^ 44 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) := by
  let := p.params
  let : MeasurableSpace (Multi.Output n × Bool) := ⊤
  have h := judgeₙ_le_event p A w H j o d htn Inv I hx ρ hs hg
  have hk : keepCost DigestResponse Address (rateₙ p d) =
      rateₙ p d + (2 / (Fintype.card DigestResponse : ℝ≥0∞) +
        2 / (Fintype.card Address : ℝ≥0∞)) := by
    unfold keepCost
    ring
  rw [hk] at h
  exact JudgeClose.close _ JudgeClose.two_mul_half JudgeClose.small_a JudgeClose.small_c h

/-- **The global terminal bound.** On a journal of the selected user fitting its projected log,
its trials committed under `H`, and a state whose decompressed support has no empty cell, the
global hardware invariant and the decompressed book, the root of the winning mass of the
selected user's verifier is at most `√mass + 4096 √(6 rateₙ wt) + 2⁻⁴⁴ √wt` for the global event
at the journals' disclosed views. No factor of the number of users. -/
theorem terminalₙ (hA : Function.Injective A) (o : Multi.Output n) (t : Cut.Memo)
    (hc : CommittedAt p A w o.1.1 H)
    (hf : letI := p.params; Journal.Fits (pageValid p (A o.1.1) (w o.1.1) H)
      (pageReply p (A o.1.1) (w o.1.1)) (j o.1.1) (localLog o.1.1 o.2) t)
    (ρ : SubState (U × @Storeₙ p.params n))
    (hs : Trial.DSupp {s | NoBotDb s.1 ∧ Hardwareₙ p A w j s.2.1 ∧ LeafBookₙ p A w H j s}
      ρ.matrix) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ((oracleₙ n).run₂ .instruments (judgeₙ p A w o)).outcomeMeasure ρ Won ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (eventₙ p A w H j fun v ↦ (j v).seen) ρ)
        (6 * rateₙ p (fun v ↦ (j v).seen) * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12) ((2 ^ 44)⁻¹) := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  have hsup := hs
  unfold Trial.DSupp Trial.Supp Trial.dec at hsup
  rw [MatrixMap.amplifyLeft_conj] at hsup
  have hg := supported_sup (fun a : U × @Storeₙ p.params n ↦ dbGrade a.2.1) ρ
  have h := judgeₙ_sqrt_event p A w H j o (fun v ↦ (j v).seen) le_rfl _ _
    (heldₙ hA o t hc hf) ρ hsup hg
  rw [Cut.reserve, show (2 : ℝ≥0∞) ^ 12 = 4096 by norm_num]
  exact h

/-- **The terminal bound at any larger forecast** `d ≥ (j ·).seen`. -/
theorem terminalₙ_mono (hA : Function.Injective A) (o : Multi.Output n) (t : Cut.Memo)
    (hc : CommittedAt p A w o.1.1 H)
    (hf : letI := p.params; Journal.Fits (pageValid p (A o.1.1) (w o.1.1) H)
      (pageReply p (A o.1.1) (w o.1.1)) (j o.1.1) (localLog o.1.1 o.2) t)
    (ρ : SubState (U × @Storeₙ p.params n))
    (hs : Trial.DSupp {s | NoBotDb s.1 ∧ Hardwareₙ p A w j s.2.1 ∧ LeafBookₙ p A w H j s}
      ρ.matrix)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (hd : letI := p.params; ∀ u, (j u).seen ≤ d u) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    ((oracleₙ n).run₂ .instruments (judgeₙ p A w o)).outcomeMeasure ρ Won ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (eventₙ p A w H j d) ρ) (6 * rateₙ p d * Cut.wt ρ) (Cut.wt ρ)
        (2 ^ 12) ((2 ^ 44)⁻¹) := by
  let _ := p.params
  refine (terminalₙ p A w H j hA o t hc hf ρ hs).trans
    (Cut.reserve_mono (Cut.mass_subset _ ρ (eventₙ_mono hd)) ?_ le_rfl le_rfl le_rfl)
  exact mul_le_mul_left (mul_le_mul_right (rateₙ_mono p hd) _) _

/-- **The global terminal property** for a support predicate `Stab` of the book state: on every
output, journal vector fitting the tagged log and memo, and state of `Stab`, the selected user's
verifier is bounded by the reserve of the global event at the journals' disclosed views. -/
def Terminalₙ (Stab : (Fin n → @Journal p.params) → SubState (U × @Storeₙ p.params n) → Prop) :
    Prop :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  ∀ (o : Multi.Output n) (j : Fin n → Journal) (t : Keyed.Memo (Keyed.Key n))
    (ρ : SubState (U × Storeₙ n)),
    Fitsₙ (fun u ↦ pageValid p (A u) (w u) H) (fun u ↦ pageReply p (A u) (w u)) j o.2 t →
    Stab j ρ →
    ((oracleₙ n).run₂ .instruments (judgeₙ p A w o)).outcomeMeasure ρ Won ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (eventₙ p A w H j fun v ↦ (j v).seen) ρ)
        (6 * rateₙ p (fun v ↦ (j v).seen) * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12) ((2 ^ 44)⁻¹)

/-- **The global terminal property holds** under committed trials of every user, for every
support predicate whose states are decompressed-supported on no empty cell, the global hardware
invariant and the decompressed book. -/
theorem terminalₙ_holds (hA : Function.Injective A) (hc : Committed p A w H)
    (Stab : (Fin n → @Journal p.params) → SubState (U × @Storeₙ p.params n) → Prop)
    (hStab : ∀ j ρ, Stab j ρ →
      Trial.DSupp {s | NoBotDb s.1 ∧ Hardwareₙ p A w j s.2.1 ∧ LeafBookₙ p A w H j s} ρ.matrix) :
    Terminalₙ p A w H Stab :=
  fun o j t ρ hf hs ↦ terminalₙ p A w H j hA o (memoAt t o.1.1) (hc o.1.1) (hf o.1.1) ρ (hStab j ρ hs)

end leanSphincs.QuantumGame.Multi.Shared

end
