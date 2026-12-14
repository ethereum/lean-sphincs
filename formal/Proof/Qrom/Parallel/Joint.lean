module

public import Proof.Qrom.Assembly.Compressed
public import Proof.Qrom.Parallel.Curve

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Chunks Coordinates QuantumBridge Spec
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Support
open scoped ENNReal Kronecker

variable (p : Profile) (a : Word) (R : Bases) (m : @Selector.Memory p.params)
  {b : Adversary OnlyH} {n : ℕ}

/-- The scalar expansion is used for its *total mass*, not its number of hybrid steps. -/
theorem programmed_read_count (hb : Bounded b n p.limit) (w : @World p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (programmed p a R b))
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address)
        (S := Coord) (M' := Selector.Memory) i then 1 else 0) (Parallel.reads p) := by
  let _ := p.params
  exact (programmed_charge p a R _ (d := 0) (r := 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (Nat.zero_le _) hb w).mono (by
      rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.one_mul, Nat.mul_comm]
      cases p <;> decide)

noncomputable def rowsHw (w : @World p.params) :=
  letI := p.params
  (Graph.Tg p a (tab w)).toLazy.hwOf (rows w)

def rowSet (w : @World p.params) : Set Address := {z | (rowsHw p a w).1 z ≠ none}

theorem row_covers (w : @World p.params) :
    _root_.Quantum.Xmss.Hybrid.Covers (rowsHw p a w) (rowSet p a w) ∅ ∅ :=
  ⟨fun _ hz ↦ hz, fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim⟩

theorem joint_mass (hb : Bounded b n p.limit) :
    letI := p.params
    let r := runtimeR (X := DigestResponse) (Z := Address) (S := Coord) (∅,m)
    let ρ := (SubState.basis ()).matrix ⊗ₖ r.init.matrix
    let x := fun w : World ↦ realizeT w (programmed p a R b)
    uavg (fun w ↦ r.totalWeight .instruments (spongeMass (rowSet p a w) ∅ ∅) (x w) ρ) ≤
      n * Mass.hiddenRate ∧
    uavg (fun w ↦ r.totalWeight .instruments (readMass (rowSet p a w) ∅ ∅) (x w) ρ) ≤
      Parallel.reads p * Mass.hiddenRate := by
  let _ := p.params
  have hsb := shakeBytes_profile p
  have hH : ∀ w z, z ∈ rowSet p a w → ∃ s, cellOf a w s = z := fun w z hz ↦ by
    by_contra h
    push Not at h
    exact hz ((Graph.Tg p a (tab w)).toLazy.tableDb_of_forall_ne h)
  let src := sources a hsb (X := DigestResponse) (S := Coord) (M' := Selector.Memory)
    (fun r ↦ r.2.2.1) (JointHybrid.CellInv a hsb) (rowSet p a) hH
    (JointHybrid.exists_rd_not_mem a hsb)
  let e : World ≃ Unit × World := (Equiv.punitProd _).symm
  let ρ₀ := (SubState.basis ()).matrix ⊗ₖ
    (runtimeR (X := DigestResponse) (Z := Address) (S := Coord) (M := Selector.Memory) (∅,m)).init.matrix
  let y := programmed p a R b
  have hview := fun (_ : Unit) j ↦ (viewBy_runtimeR_of_disc .instruments (∅,m) y ∅
    (programmed_legal p a R b).disc (fun _ ↦ ρ₀) (lazy_const (D := Val) _ ρ₀)
    (fun _ ↦ suppAt_empty _ _) j).viewByOn (fun i ↦ i.isLeft = true)
  constructor
  · exact Mass.uavg_spongeMass_le .instruments e (∅,m) (fun r ↦ r.2.2.1) (fun w ↦ realizeT w y)
      (SubState.basis ()) hview (fun _ ↦ JointHybrid.CellInv a hsb)
      (fun _ w ↦ safe_initial (∅,m) (programmed_safe p a R b w) _ (by
        rintro (((i | c) | c) | t) h <;> trivial) (SubState.basis ()).matrix)
      (rowSet p a) Mass.hiddenRate (fun _ ↦ src) (programmed_sponge p a R hb)
  · exact Mass.uavg_readMass_le_reads .instruments e (∅,m) (fun r ↦ r.2.2.1) (fun w ↦ realizeT w y)
      (SubState.basis ()) hview (fun _ ↦ JointHybrid.CellInv a hsb)
      (fun _ w ↦ safe_initial (∅,m) (programmed_safe p a R b w) _ (by
        rintro (((i | c) | c) | t) h <;> trivial) (SubState.basis ()).matrix)
      (rowSet p a) Mass.hiddenRate (fun _ ↦ src) (programmed_read_count p a R hb)

theorem layer_cost (P q : ℕ) :
    (4 * ((q : ℝ≥0∞) * (↑(P*q) * Mass.hiddenRate))) ^ (2⁻¹ : ℝ) +
      (Parallel.reads p * Mass.hiddenRate) ^ (2⁻¹ : ℝ) = Parallel.hidden p P q := by
  rw [Nat.cast_mul, mul_right_comm (P : ℝ≥0∞), mul_comm (P * Mass.hiddenRate : ℝ≥0∞),
    Mass.hidden_amp_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Parallel.hidden,
    Mass.hiddenRate, Curves.root_inv_pow' 80 160 rfl, ← mul_assoc, div_eq_mul_inv, div_eq_mul_inv]

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
