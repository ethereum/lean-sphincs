module

public import Quantum.TargetBadGame
public import Quantum.DigestCoins

@[expose] public section

/-!
# The coverage event on the databases

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, the event `CoverageHit`), step 2 of route
(a) of `quantum-security/OPEN-DECISIONS.md` §2, "The other cases of a win". With the signer's
walk digests programmed from coins, the covered landings are a function of the coins fixed in
advance, and the signer's own attempts are hardwired cells, never database cells. So the event
is one of the databases alone: a database tail of one digest-shaped block whose output's landing
is covered.

* **Events of the databases alone** (`databaseEvent`): their slices are the event itself, and a
  program call, which only clears a database cell, flips nothing into an event closed under
  extension (`programFlipSet_databaseEvent_eq_empty`). So the graded bound charges the sponge and
  read calls only (`eventWeight_databaseEvent_le`): `(∑ √(8 ε_n))²`.
* **The coverage event** (`CoverBad`): `TargetBad` with the output type `Unit ⊕ RateBits`, where
  a rate truncates to `inl ()` exactly when the landing of its first `256` bits is covered
  (`coverTruncate`), and the target `inl ()` at the one-block tails of the digest inputs of the
  public parameter and root (`coverTarget`). Its fibers are at most the covered rates or one
  (`card_fiber_coverTruncate_le`), so its fresh-cell rate is `preimageRateBound` at that fiber
  bound (`eventWeight_coverBad_le`).

**Status.** The event bound for any program of the hardwired runtime. The game with programmed
walk digests and the reduction of a canonical opening to this event are later parts. No security
theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime IPFunctor

/-! ## Events of the databases alone -/

section database

universe u v w

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Memory) in
/-- **An event of the databases alone**, on the hardwired register. -/
def databaseEvent (E : Set (SpongeDatabases Rate Capacity)) :
    Set (HardwiredRegister Rate Capacity Memory) :=
  {s | s.1.toSpongeDatabases ∈ E}

instance (E : Set (SpongeDatabases Rate Capacity)) [DecidablePred (· ∈ E)] :
    DecidablePred (· ∈ databaseEvent Memory E) :=
  fun s ↦ inferInstanceAs (Decidable (s.1.toSpongeDatabases ∈ E))

/-- The slices of an event of the databases are the event. -/
theorem eventSlice_databaseEvent (E : Set (SpongeDatabases Rate Capacity))
    (hardwired : HardwiredCells Rate Capacity) (memory : Memory) :
    eventSlice (databaseEvent Memory E) hardwired memory = E :=
  rfl

/-- **A program call flips nothing into an event of the databases closed under extension**: it
only clears a database cell. -/
theorem programFlipSet_databaseEvent_eq_empty {E : Set (SpongeDatabases Rate Capacity)}
    (hmono : ∀ D D', ExtendsAll D D' → D' ∈ E → D ∈ E) (port : ProgramPort Rate Capacity) :
    programFlipSet (databaseEvent Memory E) port = ∅ := by
  ext s
  simp only [programFlipSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs hmove
  exact absurd (hmono _ _ (extendsAll_setCell_none_right s.1 port.cell) hmove) hs

/-- The projector on an empty event vanishes. -/
theorem hardwiredProjector_eq_zero_of_forall_notMem {S : Set (HardwiredRegister Rate Capacity Memory)}
    [DecidablePred (· ∈ S)] (h : ∀ s, s ∉ S) : hardwiredProjector S = 0 := by
  unfold hardwiredProjector labelProjector
  ext i j
  simp [diagonal, h]

/-- **A vanishing weight weighs nothing.** -/
theorem _root_.Quantum.QuantumRuntime.queryWeight_eq_zero_of_forall.{u₁, v₁, u', v', w'}
    {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u', v'}}
    (I : L.Interp) {w : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i σ, w i σ = 0) {X : QReg → Type w'} {B : QReg} (x : QuantumComp L spec X B)
    (ρ : Matrix (B × R.D) (B × R.D) ℂ) (j : ℕ) :
    R.queryWeight I w x ρ j = 0 := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ _ => rfl
  | primBind _ o k ih => simp [ih]
  | queryBind _ i E ℓ k ih =>
    cases j with
    | zero => exact hw _ _
    | succ j => simp [ih]

/-- **The graded bound for an event of the databases alone.** For an event of the databases
closed under extension, upward closed, without the empty databases, with fresh-cell rates
`ε n` below `n + programCalls + 1` entries, a program of at most `queryCalls` sponge and read
calls and `programCalls` program calls ends in the event with weight at most
`(∑_{n < queryCalls} √(8 ε n))²`: the program calls cost nothing. -/
theorem eventWeight_databaseEvent_le (E : Set (SpongeDatabases Rate Capacity))
    [DecidablePred (· ∈ E)] (hmono : ∀ D D', ExtendsAll D D' → D' ∈ E → D ∈ E)
    (hup : UpwardClosed E) (hempty : emptyDatabases Rate Capacity ∉ E)
    {queryCalls programCalls : ℕ} (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < queryCalls, ε n ≠ ⊤)
    (hε : ∀ n < queryCalls, FreshCellBound E (n + programCalls + 1) (ε n)) (memory₀ : Memory)
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hxq : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).eventWeight
        I (hardwiredProjector (databaseEvent Memory E)) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity (emptyHardwiredCells Rate Capacity)
          memory₀).init.matrix) ≤
      (∑ n ∈ Finset.range queryCalls, (8 * ε n) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have hprogram : ∀ (port : ProgramPort Rate Capacity)
      (σ : Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ), σ.PosSemidef →
      ∑' r, potential (hardwiredProjector (databaseEvent Memory E))
        (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector (databaseEvent Memory E)) σ + 0 := by
    intro port σ hσ
    refine (potential_programPortKraus_le (databaseEvent Memory E) (fun _ ↦ 0)
      (fun _ ↦ conjTranspose_zero) (fun _ ↦ Matrix.zero_mul 0) port σ hσ).trans
      (add_le_add le_rfl ?_)
    refine (flipCost_programPortKraus_zero_le (databaseEvent Memory E) port σ hσ).trans ?_
    rw [hardwiredProjector_eq_zero_of_forall_notMem fun s hs ↦ by
      rw [programFlipSet_databaseEvent_eq_empty hmono port] at hs
      exact hs]
    simp [potential, MatrixMap.conj, MatrixMap.amplifyLeft, Matrix.trace]
  refine (eventWeight_spongeHardwiredRuntime_le_reads (databaseEvent Memory E)
    (fun _ _ _ _ h ↦ h) (fun _ _ ↦ hup) (emptyHardwiredCells Rate Capacity) memory₀ hempty ε
    hεtop (fun n hn _ _ ↦ by convert hε n hn; exact eventSlice_databaseEvent E _ _) (fun _ _ ↦ 0) hprogram I x hxq hxP ρ).trans ?_
  rw [QuantumRuntime.totalWeight, tsum_congr fun j ↦ QuantumRuntime.queryWeight_eq_zero_of_forall _ I
    (fun port σ ↦ by rcases port with (_ | _) | _ <;> rfl) x _ j, tsum_zero]
  rw [ENNReal.zero_rpow_of_pos (by norm_num), add_zero]

end database

/-! ## The coverage event -/

section cover

variable [Params]

open leanSphincs.Keccak (padFirst)

/-- **The truncation of the coverage event**: `inl ()` when the landing of the rate's first `256`
bits is covered by the disclosures, the rate itself otherwise. -/
def coverTruncate (S : Disclosures Index FTree FLeaf) (rate : RateBits) : Unit ⊕ RateBits :=
  if Covered S (outputLanding (rateOutput hashOutputBits (by decide) rate)) then .inl ()
  else .inr rate

open scoped Classical in
/-- **The target of the coverage event**: `inl ()` at the one-block tails of the digest inputs of
the parameter and root, none elsewhere. -/
noncomputable def coverTarget (parameter : PublicParameter) (root : Digest)
    (tail : List RateBits) : Option (Unit ⊕ RateBits) :=
  if ∃ message randomness, blocks padFirst (messageDigestInput parameter root message randomness)
      = tail then some (.inl ()) else none

/-- **The coverage event**: a tail of a digest input of the parameter and root whose output's
landing is covered. -/
noncomputable def CoverBad (π : Equiv.Perm SpongeState) (parameter : PublicParameter) (root : Digest)
    (S : Disclosures Index FTree FLeaf) : Set (SpongeDatabases RateBits CapacityBits) :=
  TargetBad π (coverTruncate S) (coverTarget parameter root)

/-- **The covered rates**: the rates whose first `256` bits land covered. -/
def coveredRates (S : Disclosures Index FTree FLeaf) : ℕ :=
  #(univ.filter fun rate : RateBits ↦
    Covered S (outputLanding (rateOutput hashOutputBits (by decide) rate)))

set_option maxRecDepth 100000 in
/-- **The fibers of the coverage truncation** are the covered rates, or single rates. -/
theorem card_fiber_coverTruncate_le (S : Disclosures Index FTree FLeaf) (output : Unit ⊕ RateBits) :
    #(univ.filter fun rate ↦ coverTruncate S rate = output) ≤ max (coveredRates S) 1 := by
  have key : ∀ rate rate₀, coverTruncate S rate = .inr rate₀ → rate = rate₀ := by
    intro rate rate₀ h
    unfold coverTruncate at h
    split_ifs at h
    exact Sum.inr.inj h
  rcases output with _ | rate₀
  · refine le_max_of_le_left (card_le_card fun rate hrate ↦ ?_)
    rw [Finset.mem_filter] at hrate ⊢
    refine ⟨mem_univ _, by_contra fun h ↦ ?_⟩
    have := hrate.2
    simp only [coverTruncate, h, ite_false] at this
    cases this
  · refine le_max_of_le_right (card_le_one.2 fun a ha b hb ↦ ?_)
    rw [Finset.mem_filter] at ha hb
    exact (key _ _ ha.2).trans (key _ _ hb.2).symm

universe u v w

open scoped Classical in
/-- **The coverage event bound.** For a permutation with `GoodPermutation π bound`, a program of
the hardwired runtime making at most `queryCalls` sponge and read calls and `programCalls`
program calls ends with its databases in `CoverBad` with weight at most
`(∑_{n < queryCalls} √(8 ε_n))²`, `ε_n` the rate of `preimageRateBound` at the fiber bound
`max (coveredRates S) 1`. -/
theorem eventWeight_coverBad_le {bound : ℕ} {π : Equiv.Perm SpongeState}
    (hπ : GoodPermutation π bound) (parameter : PublicParameter) (root : Digest)
    (S : Disclosures Index FTree FLeaf) {queryCalls programCalls : ℕ}
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L (hardwiredSpec RateBits CapacityBits Unit) W A)
    (hxq : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
        ()).eventWeight I (hardwiredProjector (databaseEvent Unit (CoverBad π parameter root S)))
        x (ρ.matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) ≤
      (∑ n ∈ Finset.range queryCalls, (8 * preimageRateBound RateBits CapacityBits
        (n + programCalls + 1) bound (max (coveredRates S) 1)) ^ (2⁻¹ : ℝ)) ^ 2 :=
  eventWeight_databaseEvent_le (CoverBad π parameter root S) (fun _ _ hext hD ↦ TargetBad.mono hext hD)
    upwardClosed_targetBad not_mem_targetBad_emptyDatabases _
    (fun _ _ ↦ preimageRateBound_ne_top _ _ _)
    (fun _ _ ↦ freshCellBound_targetBad hπ (card_fiber_coverTruncate_le S) _) () I x hxq hxP ρ

end cover

end leanSphincs.Quantum

end
