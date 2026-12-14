module

public import Quantum.ProgramFlip
public import Quantum.GameAgreement

@[expose] public section

/-!
# The flips of a signing path, charged at its head call

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). A program call costs the weight of its flip set
(`flipCost_programPortKraus_zero_le`, `Quantum/ProgramFlip.lean`). The coins of a signing path are
disclosed at its head call (`coinLabel`, `Quantum/CoinLabel.lean`), so the flips of the path's
later calls are averaged over the coins at the head call. The signer programs a path's cells one
after the other, with no other call in between, and a program call is classical, so the weight of
a set of runtime states at a later call is the weight of its preimage under the moves of the
earlier calls at the head call.

* **A program step moves weights to preimages** (`tsum_potential_programPortKraus`): the weights
  of a set of runtime states after a program call, summed over the call's results, are the
  weight of its preimage under the call's move before it.
* **The flip sets of a path pulled back to its head** (`pathSets`): for sets `X port` charged at
  each port, the set of the first port, then the sets of the rest pulled back along the first
  move.
* **The weight of a batch of program calls** (`totalWeight_programCalls_le`): for weights at the
  program ports at most the weights of `X port`, the total weight of the program calls of a list
  of ports is at most the sum of the weights of its pulled-back sets at the start.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section step

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

theorem hardwiredProjector_conjTranspose_mul_self
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)] :
    (hardwiredProjector event)ᴴ * hardwiredProjector event = hardwiredProjector event := by
  rw [hardwiredProjector_eq_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases h : s ∈ event <;> simp [h]

/-- The real trace of a positive semidefinite state against a projector of the hardwired
register beside a trivial register is nonnegative. -/
theorem re_trace_one_kronecker_hardwiredProjector_mul_nonneg
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    {σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    0 ≤ (((1 : Matrix Unit Unit ℂ) ⊗ₖ hardwiredProjector event) * σ).trace.re := by
  have h := re_trace_one_kronecker_diagonal_mul_le (A := Unit) (fun _ ↦ 0)
    (fun s ↦ if s ∈ event then 1 else 0) (fun s ↦ by by_cases h : s ∈ event <;> simp [h]) hσ
  simp only [Complex.ofReal_zero, diagonal_zero, kronecker_zero, Matrix.zero_mul, trace_zero,
    Complex.zero_re] at h
  rwa [hardwiredProjector_eq_diagonal]

/-- **A program step moves weights to preimages**: the weights of a set of runtime states after
a program call, summed over the call's results, are the weight before the call of the states the
call moves into the set. -/
theorem tsum_potential_programPortKraus [Nonempty Rate] [Nonempty Capacity]
    (port : ProgramPort Rate Capacity) (S : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ S)]
    {τ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ} (hτ : τ.PosSemidef) :
    ∑' r, potential (hardwiredProjector S) (MatrixMap.conj (programPortKraus port r) τ) =
      potential (hardwiredProjector {s | hardwiredProgramMove port.cell port.value s ∈ S}) τ := by
  simp only [potential_eq, hardwiredProjector_conjTranspose_mul_self, MatrixMap.conj_apply]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
    re_trace_one_kronecker_hardwiredProjector_mul_nonneg S
      (hτ.mul_mul_conjTranspose_same (programPortKraus port r))]
  congr 1
  rw [← Complex.re_sum, ← sum_programPortKraus_conj_projector, Finset.sum_mul, trace_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end step

/-! ## Local operations do not increase sums of potentials -/

section localOps

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec) {Z : Type} [Fintype Z]

/-- **A local subinstrument before a program does not increase a bound by potentials**: if the
total weight of `k a` is at most a sum of potentials from every positive state, so is that of
the subinstrument followed by `k`. -/
theorem totalWeight_act_bind_le {A B : QReg} {α : Type}
    (w : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (p : SubInstrument A B α) (k : α → QComp spec B B Unit) {n : ℕ} (K : ℕ → Matrix Z R.D ℂ)
    (hk : ∀ a (τ : Matrix (B × R.D) (B × R.D) ℂ), τ.PosSemidef →
      R.totalWeight .instruments w (k a) τ ≤ ∑ i ∈ Finset.range n, potential (K i) τ)
    {τ : Matrix (A × R.D) (A × R.D) ℂ} (hτ : τ.PosSemidef) :
    R.totalWeight .instruments w ((QComp.act p).bind k) τ ≤
      ∑ i ∈ Finset.range n, potential (K i) τ := by
  rw [QComp.act_bind]
  erw [QuantumRuntime.totalWeight_primBind]
  calc _ ≤ ∑' b, ∑ i ∈ Finset.range n, potential (K i)
          (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).branch b τ) :=
        tsum_le_tsum fun b ↦ hk b _
          (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).posSemidef_branch_apply b hτ)
    _ = ∑ i ∈ Finset.range n, ∑' b, potential (K i)
          (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).branch b τ) :=
        Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ tsum_potential_frame_le (K i) _ hτ

/-- **A local subinstrument before a program keeps a bound by potentials and another weight**:
if the total weight of `k a` under `w` is at most a sum of potentials plus its total weight under
`w'` from every positive state, so is that of the subinstrument followed by `k`. -/
theorem totalWeight_act_bind_le_add {A B C : QReg} {α β : Type}
    (w w' : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (p : SubInstrument A B α) (k : α → QComp spec B C β) {n : ℕ} (K : ℕ → Matrix Z R.D ℂ)
    (hk : ∀ a (τ : Matrix (B × R.D) (B × R.D) ℂ), τ.PosSemidef →
      R.totalWeight .instruments w (k a) τ ≤
        ∑ i ∈ Finset.range n, potential (K i) τ + R.totalWeight .instruments w' (k a) τ)
    {τ : Matrix (A × R.D) (A × R.D) ℂ} (hτ : τ.PosSemidef) :
    R.totalWeight .instruments w ((QComp.act p).bind k) τ ≤
      ∑ i ∈ Finset.range n, potential (K i) τ +
        R.totalWeight .instruments w' ((QComp.act p).bind k) τ := by
  rw [QComp.act_bind]
  erw [QuantumRuntime.totalWeight_primBind, QuantumRuntime.totalWeight_primBind]
  calc _ ≤ ∑' b, (∑ i ∈ Finset.range n, potential (K i)
          (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).branch b τ) +
          R.totalWeight .instruments w' (k b)
            (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).branch b τ)) :=
        tsum_le_tsum fun b ↦ hk b _
          (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).posSemidef_branch_apply b hτ)
    _ = ∑ i ∈ Finset.range n, ∑' b, potential (K i)
          (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).branch b τ) +
        ∑' b, R.totalWeight .instruments w' (k b)
            (((LocalSig.Interp.instruments ⟨α, fun _ ↦ B, p⟩).frame R.D).branch b τ) := by
        rw [tsum_add, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ ↦ tsum_potential_frame_le (K i) _ hτ) le_rfl

end localOps

/-! ## The flip sets of a path pulled back to its head -/

section path

variable [Params]

open SufCma

/-- **The sets of a path pulled back to its head**: for sets `X port` of runtime states charged
at each port, the `i`-th set of the path `ports`, pulled back along the moves of the ports before
it: the states from which the program calls of the first `i` ports lead into the `i`-th port's
set. -/
def pathSet (X : ProgramPort RateBits CapacityBits →
      Set (HardwiredRegister RateBits CapacityBits Unit)) :
    List (ProgramPort RateBits CapacityBits) → ℕ →
      Set (HardwiredRegister RateBits CapacityBits Unit)
  | [], _ => ∅
  | port :: _, 0 => X port
  | port :: rest, i + 1 => {s | hardwiredProgramMove port.cell port.value s ∈ pathSet X rest i}

open scoped Classical in
/-- **The weight of a batch of program calls**: for weights at the program ports at most the
weights of sets `X port` of runtime states (and any weights at the other ports), the total weight
of the program calls of a list of ports, from a positive state, is at most the sum of the weights
of the path's sets pulled back to the start (`pathSet`), plus nothing at the other ports: the
calls are classical moves of the runtime state, and the relabellings between them act on the
program register alone. -/
theorem totalWeight_programCalls_le (hardwired₀ : HardwiredCells RateBits CapacityBits)
    (w : ∀ port : HardwiredSpec.Port, Matrix (HardwiredSpec.In port ×
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) (HardwiredSpec.In port ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ → ℝ≥0∞)
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    {B : QReg} (ports : List (ProgramPort RateBits CapacityBits))
    {σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hσ : σ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        (programCalls ports : QComp HardwiredSpec B B Unit) σ ≤
      ∑ i ∈ Finset.range ports.length,
        potential (hardwiredProjector (pathSet X ports i)) σ := by
  induction ports generalizing σ with
  | nil =>
    show QuantumRuntime.totalWeight _ _ w (QuantumComp.pure _) σ ≤ _
    rw [QuantumRuntime.totalWeight_pure]
    exact bot_le
  | cons port rest ih =>
    show QuantumRuntime.totalWeight _ _ w ((programCall port).bind fun _ ↦ programCalls rest) σ ≤ _
    rw [programCall_bind]
    erw [QuantumRuntime.totalWeight_queryBind]
    have hin := posSemidef_callInput (D := (spongeHardwiredRuntime RateBits CapacityBits
      hardwired₀ ()).D) (unitSplit B port) hσ
    refine (add_le_add (hw port _ hin) (tsum_le_tsum fun r ↦
      totalWeight_act_bind_le _ w _ _ (fun i ↦ hardwiredProjector (pathSet X rest i))
        (fun _ τ hτ ↦ ih hτ)
        (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep (.inr port) B
          (unitSplit B port)).posSemidef_branch_apply r hσ))).trans (le_of_eq ?_)
    erw [potential_callInput]
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, List.length_cons,
      Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    erw [tsum_congr fun r ↦ potential_queryStep _ _ _ _ _ _ _]
    have hstep : ∀ r τ, ((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).step
        (.inr port)).branch r τ = MatrixMap.conj (programPortKraus port r) τ := fun r τ ↦
      LinearMap.congr_fun (spongeHardwiredRuntime_step_program hardwired₀ () port r) τ
    simp only [hstep]
    have h := tsum_potential_programPortKraus (Memory := Unit) port (pathSet X rest i) hin
    refine h.trans ((potential_callInput _ (unitSplit B port) σ).trans ?_)
    congr 1

open scoped Classical in
/-- **A program call moves weights to preimages**: the weights of a set of runtime states after
a program call of the sponge-hardwired runtime, summed over its results, are the weight before
the call of the states the call moves into the set. -/
theorem tsum_potential_queryStep_program (hardwired₀ : HardwiredCells RateBits CapacityBits)
    (port : ProgramPort RateBits CapacityBits)
    (S : Set (HardwiredRegister RateBits CapacityBits Unit)) {B : QReg}
    {σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hσ : σ.PosSemidef) :
    ∑' r, potential (hardwiredProjector S)
        (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep (.inr port) B
          (unitSplit B port)).branch r σ) =
      potential (hardwiredProjector
        {s | hardwiredProgramMove port.cell port.value s ∈ S}) σ := by
  have hin := posSemidef_callInput (D := (spongeHardwiredRuntime RateBits CapacityBits
    hardwired₀ ()).D) (unitSplit B port) hσ
  erw [tsum_congr fun r ↦ potential_queryStep
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()) (hardwiredProjector S) (.inr port)
    B (unitSplit B port) r σ]
  have hstep : ∀ r τ, ((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).step
      (.inr port)).branch r τ = MatrixMap.conj (programPortKraus port r) τ := fun r τ ↦
    LinearMap.congr_fun (spongeHardwiredRuntime_step_program hardwired₀ () port r) τ
  simp only [hstep]
  have h := tsum_potential_programPortKraus (Memory := Unit) port S hin
  refine h.trans ((potential_callInput _ (unitSplit B port) σ).trans ?_)
  congr 1

/-- **The total weight of a program call followed by a continuation**: the weight of the call's
input, then the continuation's from the branches of the call and of the relabelling. -/
theorem totalWeight_programCall_bind (hardwired₀ : HardwiredCells RateBits CapacityBits)
    (W : ∀ port : HardwiredSpec.Port, Matrix (HardwiredSpec.In port ×
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) (HardwiredSpec.In port ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ → ℝ≥0∞)
    (port : ProgramPort RateBits CapacityBits) {B C : QReg} {α : Type}
    (k : Unit → QComp HardwiredSpec B C α)
    (σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments W
        ((programCall port).bind k) σ =
      W (.inr port) (callInput (unitSplit B port) _ σ) +
        ∑' r, (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight
          .instruments W ((QComp.act (A := QReg.of (HardwiredSpec.Out (.inr port) × B)) (B := B)
            (SubInstrument.relabel (unitSplit B port).symm)).bind fun _ ↦ k ())
          (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep (.inr port) B
            (unitSplit B port)).branch r σ) := by
  rw [programCall_bind]
  erw [QuantumRuntime.totalWeight_queryBind]

variable (hardwired₀ : HardwiredCells RateBits CapacityBits)
  (w w' : ∀ port : HardwiredSpec.Port, Matrix (HardwiredSpec.In port ×
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) (HardwiredSpec.In port ×
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ → ℝ≥0∞)
  (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))

open scoped Classical in
/-- **One program call of a batch**: if the weight under `w` of the rest of a batch followed by
a continuation is at most the weights of the rest's pulled-back sets plus its weight under
`w'`, then the weight under `w` of the whole batch is at most the weights of its pulled-back
sets plus the weight under `w'` of what follows the first call. -/
theorem totalWeight_programCalls_cons_bind_le
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    {B C : QReg} {α : Type} (k : Unit → QComp HardwiredSpec B C α)
    (port : ProgramPort RateBits CapacityBits) (rest : List (ProgramPort RateBits CapacityBits))
    (hrest : ∀ τ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
            ((programCalls rest).bind k) τ ≤
          ∑ i ∈ Finset.range rest.length, potential (hardwiredProjector (pathSet X rest i)) τ +
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight
              .instruments w' ((programCalls rest).bind k) τ)
    {σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hσ : σ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        ((programCalls (port :: rest)).bind k) σ ≤
      ∑ i ∈ Finset.range (port :: rest).length,
          potential (hardwiredProjector (pathSet X (port :: rest) i)) σ +
        ∑' r, (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight
            .instruments w' ((QComp.act (A := QReg.of (HardwiredSpec.Out (.inr port) × B))
              (B := B) (SubInstrument.relabel (unitSplit B port).symm)).bind
                fun _ ↦ (programCalls rest).bind k)
            (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep (.inr port)
              B (unitSplit B port)).branch r σ) := by
  have hassoc : (programCalls (port :: rest) : QComp HardwiredSpec B B Unit).bind k =
      (programCall port).bind fun _ ↦ (programCalls rest).bind k :=
    QuantumComp₂.bind_assoc _ _ _
  rw [hassoc, totalWeight_programCall_bind]
  have hin := posSemidef_callInput (D := (spongeHardwiredRuntime RateBits CapacityBits
    hardwired₀ ()).D) (unitSplit B port) hσ
  have hbr := fun r ↦ ((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep
    (.inr port) B (unitSplit B port)).posSemidef_branch_apply r hσ
  calc _ ≤ potential (hardwiredProjector (X port)) (callInput (unitSplit B port) _ σ) +
        ∑' r, (∑ i ∈ Finset.range rest.length,
          potential (hardwiredProjector (pathSet X rest i))
            (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep (.inr port)
              B (unitSplit B port)).branch r σ) +
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight
            .instruments w' ((QComp.act (A := QReg.of (HardwiredSpec.Out (.inr port) × B))
              (B := B) (SubInstrument.relabel (unitSplit B port).symm)).bind
                fun _ ↦ (programCalls rest).bind k)
            (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).queryStep (.inr port)
              B (unitSplit B port)).branch r σ)) :=
      add_le_add (hw port _ hin) (tsum_le_tsum fun r ↦
        totalWeight_act_bind_le_add (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ())
          w w' (A := QReg.of (HardwiredSpec.Out (.inr port) × B)) (B := B)
          (SubInstrument.relabel (unitSplit B port).symm) (fun _ ↦ (programCalls rest).bind k)
          (n := rest.length) (fun i ↦ hardwiredProjector (pathSet X rest i))
          (fun _ τ hτ ↦ hrest τ hτ) (hbr r))
    _ = _ := by
      rw [tsum_add, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← add_assoc,
        List.length_cons, Finset.sum_range_succ' _ rest.length]
      congr 1
      rw [add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (potential_callInput _ (unitSplit B port) σ)
      rw [tsum_potential_queryStep_program hardwired₀ port _ hσ]
      congr 1

open scoped Classical in
/-- **The weight of a batch of program calls with a continuation**: for weights `w` at the
program ports at most the weights of sets `X port`, and a continuation whose weight under `w` is
at most its weight under `w'` from every positive state, the weight under `w` of the program
calls of a list of ports followed by the continuation is at most the weights of the path's sets
pulled back to the start plus the weight under `w'` of the whole program. -/
theorem totalWeight_programCalls_bind_le
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    {B C : QReg} {α : Type} (k : Unit → QComp HardwiredSpec B C α)
    (hk : ∀ τ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
            (k ()) τ ≤
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
            (k ()) τ)
    (ports : List (ProgramPort RateBits CapacityBits))
    {σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hσ : σ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        ((programCalls ports).bind k) σ ≤
      ∑ i ∈ Finset.range ports.length, potential (hardwiredProjector (pathSet X ports i)) σ +
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
          ((programCalls ports).bind k) σ := by
  induction ports generalizing σ with
  | nil =>
    show QuantumRuntime.totalWeight _ _ w ((QuantumComp₂.pure ()).bind k) σ ≤
      _ + QuantumRuntime.totalWeight _ _ w' ((QuantumComp₂.pure ()).bind k) σ
    rw [QuantumComp₂.pure_bind, List.length_nil, Finset.range_zero, Finset.sum_empty, zero_add]
    exact hk σ hσ
  | cons port rest ih =>
    refine (totalWeight_programCalls_cons_bind_le hardwired₀ w w' X hw k port rest
      (fun τ hτ ↦ ih hτ) hσ).trans (add_le_add le_rfl ?_)
    have hassoc : (programCalls (port :: rest) : QComp HardwiredSpec B B Unit).bind k =
        (programCall port).bind fun _ ↦ (programCalls rest).bind k :=
      QuantumComp₂.bind_assoc _ _ _
    rw [hassoc, totalWeight_programCall_bind]
    exact le_add_self

open scoped Classical in
/-- **A path charged at its head call**: if the weight under `w'` at the head port is at least
the weights of the path's pulled-back sets, the weight under `w` of the path's program calls
followed by a dominated continuation is at most the weight under `w'`. -/
theorem totalWeight_programCalls_bind_le_of_head
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    {B C : QReg} {α : Type} (k : Unit → QComp HardwiredSpec B C α)
    (hk : ∀ τ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
            (k ()) τ ≤
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
            (k ()) τ)
    (head : ProgramPort RateBits CapacityBits) (rest : List (ProgramPort RateBits CapacityBits))
    (hhead : ∀ τ : Matrix (HardwiredSpec.In (.inr head) ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (HardwiredSpec.In (.inr head) ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
      ∑ i ∈ Finset.range (head :: rest).length,
          potential (hardwiredProjector (pathSet X (head :: rest) i)) τ ≤ w' (.inr head) τ)
    {σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hσ : σ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        ((programCalls (head :: rest)).bind k) σ ≤
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
        ((programCalls (head :: rest)).bind k) σ := by
  refine (totalWeight_programCalls_cons_bind_le hardwired₀ w w' X hw k head rest
    (fun τ hτ ↦ totalWeight_programCalls_bind_le hardwired₀ w w' X hw k hk rest hτ) hσ).trans ?_
  have hassoc : (programCalls (head :: rest) : QComp HardwiredSpec B B Unit).bind k =
      (programCall head).bind fun _ ↦ (programCalls rest).bind k :=
    QuantumComp₂.bind_assoc _ _ _
  rw [hassoc, totalWeight_programCall_bind]
  refine add_le_add ?_ le_rfl
  have hin := posSemidef_callInput (D := (spongeHardwiredRuntime RateBits CapacityBits
    hardwired₀ ()).D) (unitSplit B head) hσ
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦
    (potential_callInput _ (unitSplit B head) σ).symm) (hhead _ hin)

open scoped Classical in
/-- **A batch of paths charged at their head calls**: if every path of a batch starts with a head
port whose weight under `w'` is at least the weights of the path's pulled-back sets, the weight
under `w` of the batch's program calls followed by a dominated continuation is at most the
weight under `w'`. -/
theorem totalWeight_programCalls_flatMap_bind_le
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    {B C : QReg} {α β : Type} (k : Unit → QComp HardwiredSpec B C α)
    (hk : ∀ τ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
            (k ()) τ ≤
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
            (k ()) τ)
    (paths : β → List (ProgramPort RateBits CapacityBits)) (inputs : List β)
    (hhead : ∀ input ∈ inputs, ∃ head rest, paths input = head :: rest ∧
      ∀ τ : Matrix (HardwiredSpec.In (.inr head) ×
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
        (HardwiredSpec.In (.inr head) ×
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
        ∑ i ∈ Finset.range (head :: rest).length,
            potential (hardwiredProjector (pathSet X (head :: rest) i)) τ ≤ w' (.inr head) τ)
    {σ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hσ : σ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        ((programCalls (inputs.flatMap paths)).bind k) σ ≤
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
        ((programCalls (inputs.flatMap paths)).bind k) σ := by
  induction inputs generalizing σ with
  | nil =>
    show QuantumRuntime.totalWeight _ _ w ((QuantumComp₂.pure ()).bind k) σ ≤
      QuantumRuntime.totalWeight _ _ w' ((QuantumComp₂.pure ()).bind k) σ
    rw [QuantumComp₂.pure_bind]
    exact hk σ hσ
  | cons input rest ih =>
    rw [List.flatMap_cons, programCalls_append, QuantumComp₂.bind_assoc]
    obtain ⟨head, tail, hpath, hhd⟩ := hhead input (List.mem_cons_self ..)
    rw [hpath]
    exact totalWeight_programCalls_bind_le_of_head hardwired₀ w w' X hw _
      (fun τ hτ ↦ ih (fun z hz ↦ hhead z (List.mem_cons_of_mem _ hz)) hτ) head tail hhd hσ

end path

end leanSphincs.Quantum
