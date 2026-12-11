module

public import Quantum.CallsWithin
public import Quantum.FixedKeysEquivalence

@[expose] public section

/-!
# The hardwired game within the public cells

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The source condition of the
adaptive view (`Quantum/AdaptiveView.lean`) cannot hold at every register state: inside a
disclosure batch the hardwired cells are a partial batch, and a position several slots consume
(a lower root every counter trial of a key names, the seed every derivation names) has no single
source. It is only needed where the hardwired runtime makes a charged call, and there the
hardwired cells are exactly the public cells of the transcript so far. This file establishes that
support, as a `CallsWithin` triple (`Quantum/CallsWithin.lean`) for the hardwired game:

* `programmed W ports`: the hardwired cells after the program calls of `ports` from `W`
  (`cell_programmed`: when every port carries the keys' value of its cell, `keyValue`, a cell a
  port names holds that value and the others are `W`'s).
* `roundCells keys π round`: the three cells of a round; `cell_cellsOf`: the cells of a set of
  rounds hold the keys' value at the cells of its rounds and nothing elsewhere.
  `NamedBy keys π inputs cell`: a round of some input of `inputs` has the cell `cell`;
  `cell_hardwiredOfInputs`: the hardwired cells of a set of inputs, cell by cell;
  `programmed_hardwiredOfInputs`: programming the ports of a list of inputs over the cells of a
  set of inputs gives the cells of the union.
* `publicCells θ D`: the hardwired cells of the pool inputs public at the disclosed positions
  `D` (`PublicInput`, `Quantum/HardwiredGame.lean`). `programmed_batchPorts`: the disclosure
  batch of a request programs the public cells of the transcript into those of the transcript
  extended by the request (`publicInput_mono`: public inputs stay public). `publicCells_nil`:
  at the start only the root is disclosed, and from the root alone nothing is computable
  (`known_root`, `not_payloadIn_root`) nor public (`not_publicInput_root`), so the public cells
  are the empty cells the hybrid starts from.
* The fixed-register API of `CallsWithin`: `callsWithin_pure₂`, `callsWithin_bind₂`,
  `callsWithin_query₂`, `callsWithin_act`; `callsWithin_of_callsOnly`: a program calling only
  ports that keep a support stays in it (`callsOnly_iff_isChargeBound`).
* `spongeOrRead`: the sponge and read ports, the ports the adaptive view charges (hidden cells
  are never charged for a program port); `keeps_of_spongeOrRead`: they keep the hardwired cells.
  `callsOnly_spongeOrRead_liftedCall`, `callsOnly_spongeOrRead_digestReads`,
  `callsOnly_spongeOrRead_verifyReads`: the simulated permutation calls, the signer's reads and
  the verifier's reads make no program call.
* `publicStates θ`: the register states whose hardwired cells are the public cells of some
  transcript; `publicAt θ log`: those of the transcript `log`. `callsWithin_hardwiredGame`: the
  hardwired game, from the public cells of the empty transcript, makes every sponge or read call
  at a public state and ends at one (`callsWithin_hardwiredSigningAnswer`: a signing request
  moves the cells from the public cells of the transcript to those of the extended transcript;
  `callsWithin_hardwiredChallenged`: the challenged adversary from any transcript).

**Status.** No security bound is stated here. The triple feeds the adaptive view's source
condition, which the later parts of S3 only require at the states this file characterises.
-/

open IPFunctor OracleComp OracleSpec Quantum
open leanSphincs.Keccak (padFirst)
open leanSphincs.Concrete (rootTree childTree)

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Fixed-register programs -/

section qcomp

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {R : QuantumRuntime spec}
  {charged : spec.Port → Prop} {Inv : Set R.D}

/-- A fixed-register program that stops: the support is inside the postcondition at the leaf. -/
theorem callsWithin_pure₂ {A : QReg} {α : Type w} (S : Set R.D) (a : α)
    (T : ∀ u, QuantumComp₂.Leaf A α u → Set R.D) (hT : S ⊆ T A ⟨rfl, a⟩) :
    CallsWithin R charged Inv S (QuantumComp₂.pure a : QuantumComp₂ L spec A A α) T :=
  .pure S _ T hT

/-- Sequencing fixed-register programs: the continuation at each value starts at the
postcondition of the first program at that value. -/
theorem callsWithin_bind₂ {A B C : QReg} {α β : Type w} {S : Set R.D}
    {T : ∀ u, QuantumComp₂.Leaf B α u → Set R.D} {T' : ∀ u, QuantumComp₂.Leaf C β u → Set R.D}
    {x : QuantumComp₂ L spec A B α} {g : α → QuantumComp₂ L spec B C β}
    (h : CallsWithin R charged Inv S x T)
    (hg : ∀ a, CallsWithin R charged Inv (T B ⟨rfl, a⟩) (g a) T') :
    CallsWithin R charged Inv S (x.bind g) T' :=
  h.bind fun _ l ↦ by
    obtain ⟨rfl, a⟩ := l
    exact hg a

/-- A single call that returns its result: charged only inside the invariant, the support moving
along the port's step. -/
theorem callsWithin_query₂ {A : QReg} (S S' : Set R.D) (port : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In port × E) (hS : charged port → S ⊆ Inv)
    (hstep : ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) S' ((R.step port).branch r σ)) :
    CallsWithin R charged Inv S (QuantumComp₂.query (L := L) port E ℓ) (fun _ _ ↦ S') :=
  .queryBind S S' port E ℓ _ _ hS hstep fun _ ↦ .pure S' _ _ subset_rfl

/-- A local subinstrument keeps the support. -/
theorem callsWithin_act {A B : QReg} {α : Type} (S : Set R.D) (p : SubInstrument A B α) :
    CallsWithin R charged Inv S (QComp.act (spec := spec) p) (fun _ _ ↦ S) :=
  .primBind S _ _ _ fun _ ↦ .pure S _ _ subset_rfl

/-- `CallsOnly` as a charge bound of a port charge: one per forbidden port, zero budget. -/
theorem callsOnly_iff_isChargeBound {W : QReg → Type w} (Allowed : spec.Port → Prop)
    [DecidablePred Allowed] {A : QReg} (x : QuantumComp L spec W A) :
    CallsOnly Allowed x ↔
      IFreeM.IsChargeBound x (portCharge fun port ↦ if Allowed port then 0 else 1) 0 := by
  have h : (fun (A : QReg) (c : QuantumComp.Cmd L spec A) ↦ forbiddenCharge Allowed c) =
      portCharge fun port ↦ if Allowed port then 0 else 1 := by
    funext A c
    cases c <;> rfl
  exact Iff.of_eq (congrArg (fun c ↦ IFreeM.IsChargeBound x c 0) h)

/-- **A program calling only ports that keep `S` stays in `S`**, from `S` inside the
invariant. -/
theorem callsWithin_of_callsOnly {W : QReg → Type w} (Allowed : spec.Port → Prop)
    [DecidablePred Allowed] (S : Set R.D) (hS : S ⊆ Inv)
    (hkeep : ∀ port, Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) S σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) S ((R.step port).branch r σ))
    {A : QReg} {x : QuantumComp L spec W A} (hx : CallsOnly Allowed x) :
    CallsWithin R charged Inv S x (fun _ _ ↦ S) := by
  induction x using QuantumComp.inductionOn with
  | pure A y => exact .pure S y _ subset_rfl
  | primBind A o k ih =>
    exact .primBind S o k _ fun b ↦ ih b ((callsOnly_primBind_iff Allowed o k).1 hx b)
  | queryBind A port E ℓ k ih =>
    obtain ⟨hport, hk⟩ := (callsOnly_queryBind_iff Allowed port E ℓ k).1 hx
    exact .queryBind S S port E ℓ k _ (fun _ ↦ hS) (hkeep port hport) fun r ↦ ih r (hk r)

end qcomp

/-! ## The sponge and read ports, and the programmed cells -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **The sponge and read ports** of the hardwired runtime: the ports the adaptive view charges
(a hidden cell is never charged for a program port). -/
def spongeOrRead (port : (hardwiredSpec Rate Capacity Memory).Port) : Prop := port.isLeft = true

instance : DecidablePred (spongeOrRead (Rate := Rate) (Capacity := Capacity) (Memory := Memory)) :=
  fun port ↦ inferInstanceAs (Decidable (port.isLeft = true))

theorem spongeOrRead_inl (port : SpongeKeyPort ⊕ ReadPort Rate Capacity Memory) :
    spongeOrRead (.inl port : (hardwiredSpec Rate Capacity Memory).Port) :=
  rfl

theorem not_spongeOrRead_inr (port : ProgramPort Rate Capacity) :
    ¬ spongeOrRead (.inr port : (hardwiredSpec Rate Capacity Memory).Port) :=
  fun h ↦ Bool.false_ne_true h

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **A sponge or read port keeps a set of register states closed under the hardwired cells**
(two states with the same hardwired cells are both in or both out). -/
theorem keeps_of_spongeOrRead (memory₀ : Memory) (S : Set (HardwiredRegister Rate Capacity Memory))
    (hS : ∀ s ∈ S, ∀ s' : HardwiredRegister Rate Capacity Memory, s'.2.1 = s.2.1 → s' ∈ S)
    (port : (hardwiredSpec Rate Capacity Memory).Port) (hport : spongeOrRead port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port)
    {σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
      QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In port ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ}
    (hσ : QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).In port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2) S σ) :
    QuerySupportedOn (fun m : (hardwiredSpec Rate Capacity Memory).Out port ×
      HardwiredRegister Rate Capacity Memory ↦ m.2) S
      (((programmedRuntime Rate Capacity memory₀).step port).branch r σ) := by
  cases port with
  | inl port =>
    refine (querySupportedOn_programmedRuntime_step_inl memory₀ port r
      {W | ∃ s ∈ S, s.2.1 = W} (hσ.mono fun s hs ↦ ⟨s, hs, rfl⟩)).mono ?_
    rintro s ⟨s', hs', heq⟩
    exact hS s' hs' s heq.symm
  | inr port => exact absurd hport (not_spongeOrRead_inr port)

/-- **The hardwired cells after the program calls of a list of ports**, each setting its cell
to its value, in order. -/
def programmed (W : HardwiredCells Rate Capacity) (ports : List (ProgramPort Rate Capacity)) :
    HardwiredCells Rate Capacity :=
  ports.foldl (fun W port ↦ W.setCell port.cell (some port.value)) W

@[simp]
theorem programmed_nil (W : HardwiredCells Rate Capacity) : programmed W [] = W :=
  rfl

@[simp]
theorem programmed_cons (W : HardwiredCells Rate Capacity) (port : ProgramPort Rate Capacity)
    (rest : List (ProgramPort Rate Capacity)) :
    programmed W (port :: rest) = programmed (W.setCell port.cell (some port.value)) rest :=
  rfl

/-- The keys' value of a cell. -/
def keyValue (keys : SpongeKeys Rate Capacity) : (cell : SpongeCell Rate Capacity) → cell.Value
  | .capacityKeyIn block => keys.capacityKeyIn block
  | .capacityKeyOut rateMid => keys.capacityKeyOut rateMid
  | .rateKey capacity => keys.rateKey capacity

open Classical in
/-- **A programmed cell**: when every port of the list carries the keys' value of its cell, a
cell some port names holds the keys' value, and the others are `W`'s. -/
theorem cell_programmed (keys : SpongeKeys Rate Capacity) :
    ∀ (ports : List (ProgramPort Rate Capacity)) (W : HardwiredCells Rate Capacity),
      (∀ port ∈ ports, port.value = keyValue keys port.cell) →
      ∀ cell : SpongeCell Rate Capacity,
        (programmed W ports).cell cell =
          if ∃ port ∈ ports, port.cell = cell then some (keyValue keys cell) else W.cell cell
  | [], W, _, cell => by simp
  | port :: rest, W, hvals, cell => by
    rw [programmed_cons,
      cell_programmed keys rest _ (fun p hp ↦ hvals p (List.mem_cons_of_mem port hp)) cell]
    by_cases hrest : ∃ p ∈ rest, p.cell = cell
    · rw [ite_eq_left hrest, ite_eq_left ⟨hrest.choose,
        List.mem_cons_of_mem port hrest.choose_spec.1, hrest.choose_spec.2⟩]
    · rw [ite_eq_right hrest]
      by_cases hport : port.cell = cell
      · subst hport
        rw [ite_eq_left ⟨port, List.mem_cons_self .., rfl⟩,
          SpongeDatabaseRegister.cell_setCell_self, hvals port (List.mem_cons_self ..)]
      · rw [ite_eq_right fun h ↦ ?_,
          SpongeDatabaseRegister.cell_setCell_of_ne _ fun h ↦ hport h.symm]
        obtain ⟨p, hp, hpc⟩ := h
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hport hpc
        · exact hrest ⟨p, hp, hpc⟩

variable (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))

/-- **The three cells of a round**: `capacityKeyIn` at its rate, `capacityKeyOut` at the rate `π`
leaves, `rateKey` at the capacity reached. -/
def roundCells (round : Rate × Capacity) : List (SpongeCell Rate Capacity) :=
  [.capacityKeyIn round.1, .capacityKeyOut (roundPair keys π round.1 round.2).1,
    .rateKey (roundCapacityOut keys π round)]

open Classical in
/-- **The cells of a set of rounds, cell by cell**: the keys' value at a cell of a round of the
set, nothing elsewhere. -/
theorem cell_cellsOf (rounds : Set (Rate × Capacity)) (cell : SpongeCell Rate Capacity) :
    (cellsOf keys π rounds).cell cell =
      if ∃ round ∈ rounds, cell ∈ roundCells keys π round then some (keyValue keys cell)
      else none := by
  cases cell with
  | capacityKeyIn block =>
    have hiff : (∃ round ∈ rounds, round.1 = block) ↔
        ∃ round ∈ rounds, SpongeCell.capacityKeyIn block ∈ roundCells keys π round := by
      constructor
      · rintro ⟨round, hr, hb⟩
        exact ⟨round, hr, by rw [← hb]; exact List.mem_cons_self ..⟩
      · rintro ⟨round, hr, hmem⟩
        simp only [roundCells, List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with h | h | h
        · exact ⟨round, hr, (SpongeCell.capacityKeyIn.inj h).symm⟩
        · cases h
        · cases h
    simp only [cellsOf, SpongeDatabaseRegister.cell]
    split_ifs with hP hQ hQ
    · rfl
    · exact absurd (hiff.1 hP) hQ
    · exact absurd (hiff.2 hQ) hP
    · rfl
  | capacityKeyOut rateMid =>
    have hiff : (∃ round ∈ rounds, (roundPair keys π round.1 round.2).1 = rateMid) ↔
        ∃ round ∈ rounds, SpongeCell.capacityKeyOut rateMid ∈ roundCells keys π round := by
      constructor
      · rintro ⟨round, hr, hb⟩
        exact ⟨round, hr, by rw [← hb]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · rintro ⟨round, hr, hmem⟩
        simp only [roundCells, List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with h | h | h
        · cases h
        · exact ⟨round, hr, (SpongeCell.capacityKeyOut.inj h).symm⟩
        · cases h
    simp only [cellsOf, SpongeDatabaseRegister.cell]
    split_ifs with hP hQ hQ
    · rfl
    · exact absurd (hiff.1 hP) hQ
    · exact absurd (hiff.2 hQ) hP
    · rfl
  | rateKey capacity =>
    have hiff : (∃ round ∈ rounds, roundCapacityOut keys π round = capacity) ↔
        ∃ round ∈ rounds, SpongeCell.rateKey capacity ∈ roundCells keys π round := by
      constructor
      · rintro ⟨round, hr, hb⟩
        exact ⟨round, hr, by
          rw [← hb]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
      · rintro ⟨round, hr, hmem⟩
        simp only [roundCells, List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with h | h | h
        · cases h
        · cases h
        · exact ⟨round, hr, (SpongeCell.rateKey.inj h).symm⟩
    simp only [cellsOf, SpongeDatabaseRegister.cell]
    split_ifs with hP hQ hQ
    · rfl
    · exact absurd (hiff.1 hP) hQ
    · exact absurd (hiff.2 hQ) hP
    · rfl

end hardwired

/-! ## The public cells of the transcript -/

namespace SufCma

open leanSphincs.Model

variable [Params]

section cells

variable (keys : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)

/-- The ports of a round carry the keys' values. -/
theorem value_of_mem_roundPorts {round : SpongeState} {port : ProgramPort RateBits CapacityBits}
    (h : port ∈ roundPorts keys π round) : port.value = keyValue keys port.cell := by
  simp only [roundPorts, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- The ports of an input carry the keys' values. -/
theorem value_of_mem_inputPorts {input : HashInput} {port : ProgramPort RateBits CapacityBits}
    (h : port ∈ inputPorts keys π input) : port.value = keyValue keys port.cell := by
  unfold inputPorts at h
  obtain ⟨round, -, hp⟩ := List.mem_flatMap.1 h
  exact value_of_mem_roundPorts keys π hp

/-- The cells the ports of a round name are its three cells. -/
theorem mem_roundPorts_cell_iff (round : SpongeState) (cell : SpongeCell RateBits CapacityBits) :
    (∃ port ∈ roundPorts keys π round, port.cell = cell) ↔ cell ∈ roundCells keys π round := by
  simp only [roundPorts, roundCells, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
    exists_eq_left, ProgramPort.cell]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

/-- **The rounds of some input of `inputs` name `cell`.** -/
def NamedBy (inputs : Set HashInput) (cell : SpongeCell RateBits CapacityBits) : Prop :=
  ∃ input ∈ inputs, ∃ round ∈ absorbRounds (spongePerm keys π) (blocks padFirst input),
    cell ∈ roundCells keys π round

/-- **The hardwired cells of a set of inputs, cell by cell**: the keys' value at a named cell,
nothing elsewhere. -/
theorem cell_hardwiredOfInputs (inputs : Set HashInput) (cell : SpongeCell RateBits CapacityBits) :
    (hardwiredOfInputs keys π inputs).cell cell =
      open Classical in
      if NamedBy keys π inputs cell then some (keyValue keys cell) else none := by
  rw [hardwiredOfInputs, cell_cellsOf]
  have hiff : (∃ round ∈ roundsOfInputs keys π inputs, cell ∈ roundCells keys π round) ↔
      NamedBy keys π inputs cell := by
    constructor
    · rintro ⟨round, ⟨input, hin, hr⟩, hc⟩
      exact ⟨input, hin, round, hr, hc⟩
    · rintro ⟨input, hin, round, hr, hc⟩
      exact ⟨round, ⟨input, hin, hr⟩, hc⟩
  by_cases h : NamedBy keys π inputs cell
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right fun h' ↦ h (hiff.1 h'), ite_eq_right h]

/-- The cells the ports of a list of inputs name are those its inputs' rounds name. -/
theorem exists_mem_flatMap_inputPorts (inputs : List HashInput)
    (cell : SpongeCell RateBits CapacityBits) :
    (∃ port ∈ inputs.flatMap (inputPorts keys π), port.cell = cell) ↔
      NamedBy keys π {input | input ∈ inputs} cell := by
  constructor
  · rintro ⟨port, hp, hc⟩
    obtain ⟨input, hin, hp⟩ := List.mem_flatMap.1 hp
    unfold inputPorts at hp
    obtain ⟨round, hr, hp⟩ := List.mem_flatMap.1 hp
    exact ⟨input, hin, round, hr, (mem_roundPorts_cell_iff keys π round cell).1 ⟨port, hp, hc⟩⟩
  · rintro ⟨input, hin, round, hr, hc⟩
    obtain ⟨port, hp, hc⟩ := (mem_roundPorts_cell_iff keys π round cell).2 hc
    refine ⟨port, List.mem_flatMap.2 ⟨input, hin, ?_⟩, hc⟩
    unfold inputPorts
    exact List.mem_flatMap.2 ⟨round, hr, hp⟩

/-- Naming splits along a cover of the inputs. -/
theorem namedBy_iff_of_cover {S S' : Set HashInput} {inputs : List HashInput}
    (hcover : ∀ input, input ∈ S' ↔ input ∈ S ∨ input ∈ inputs)
    (cell : SpongeCell RateBits CapacityBits) :
    NamedBy keys π S' cell ↔
      NamedBy keys π S cell ∨ NamedBy keys π {input | input ∈ inputs} cell := by
  constructor
  · rintro ⟨input, hin, rest⟩
    rcases (hcover input).1 hin with h | h
    · exact Or.inl ⟨input, h, rest⟩
    · exact Or.inr ⟨input, h, rest⟩
  · rintro (⟨input, hin, rest⟩ | ⟨input, hin, rest⟩)
    · exact ⟨input, (hcover input).2 (Or.inl hin), rest⟩
    · exact ⟨input, (hcover input).2 (Or.inr hin), rest⟩

/-- **Programming the ports of a list of inputs over the cells of a set of inputs gives the
cells of the union.** -/
theorem programmed_hardwiredOfInputs {S S' : Set HashInput} {inputs : List HashInput}
    (hcover : ∀ input, input ∈ S' ↔ input ∈ S ∨ input ∈ inputs) :
    programmed (hardwiredOfInputs keys π S) (inputs.flatMap (inputPorts keys π)) =
      hardwiredOfInputs keys π S' := by
  have hvals : ∀ port ∈ inputs.flatMap (inputPorts keys π), port.value = keyValue keys port.cell :=
    fun port hp ↦ by
      obtain ⟨input, -, hp⟩ := List.mem_flatMap.1 hp
      exact value_of_mem_inputPorts keys π hp
  refine SpongeDatabaseRegister.ext_cell fun cell ↦ ?_
  rw [cell_programmed keys _ _ hvals cell, cell_hardwiredOfInputs, cell_hardwiredOfInputs]
  by_cases hnew : NamedBy keys π {input | input ∈ inputs} cell
  · rw [ite_eq_left ((exists_mem_flatMap_inputPorts keys π inputs cell).2 hnew),
      ite_eq_left ((namedBy_iff_of_cover keys π hcover cell).2 (Or.inr hnew))]
  · rw [ite_eq_right fun h ↦ hnew ((exists_mem_flatMap_inputPorts keys π inputs cell).1 h)]
    by_cases hold : NamedBy keys π S cell
    · rw [ite_eq_left hold, ite_eq_left ((namedBy_iff_of_cover keys π hcover cell).2 (Or.inl hold))]
    · rw [ite_eq_right hold,
        ite_eq_right fun h ↦ ((namedBy_iff_of_cover keys π hcover cell).1 h).elim hold hnew]

/-- The hardwired cells of no input are the empty cells. -/
theorem hardwiredOfInputs_empty :
    hardwiredOfInputs keys π ∅ = emptyHardwiredCells RateBits CapacityBits := by
  refine SpongeDatabaseRegister.ext_cell fun cell ↦ ?_
  rw [cell_hardwiredOfInputs, ite_eq_right]
  · cases cell <;> rfl
  · rintro ⟨input, hin, -⟩
    exact hin

end cells

/-- Public inputs stay public as more positions are disclosed. -/
theorem publicInput_mono (L : SeededHashes) {D D' : Set ValuePosition} (h : D ⊆ D')
    {input : HashInput} (hin : PublicInput L D input) : PublicInput L D' input := by
  rcases hin with ⟨s, hs, hinput⟩ | ⟨lay, tree, leaf, counter, heq, hknown⟩
  · exact Or.inl ⟨s, public_mono h hs, hinput⟩
  · exact Or.inr ⟨lay, tree, leaf, counter, heq, known_mono h hknown⟩

/-- **The public cells at the disclosed positions `D`**: the hardwired cells of the pool inputs
public at `D`, the cells the hybrid has programmed once `D` is disclosed. -/
noncomputable def publicCells (θ : DecomposedTable) (D : Set ValuePosition) :
    HardwiredCells RateBits CapacityBits :=
  hardwiredOfInputs θ.1 θ.2.1
    {input | input ∈ honestPool (disclosureTable θ) ∧ PublicInput (disclosureTable θ) D input}

/-- The pool inputs public at `D'` are those public at `D` and the batch from `D` to `D'`. -/
theorem mem_batchInputs_cover (L : SeededHashes) {D D' : Set ValuePosition} (h : D ⊆ D')
    (input : HashInput) :
    input ∈ {input | input ∈ honestPool L ∧ PublicInput L D' input} ↔
      input ∈ {input | input ∈ honestPool L ∧ PublicInput L D input} ∨
        input ∈ batchInputs L D D' := by
  simp only [Set.mem_ofPred_eq, batchInputs, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hpool, hpub⟩
    by_cases hD : PublicInput L D input
    · exact Or.inl ⟨hpool, hD⟩
    · exact Or.inr ⟨hpool, hpub, hD⟩
  · rintro (⟨hpool, hpub⟩ | ⟨hpool, hpub, -⟩)
    · exact ⟨hpool, publicInput_mono L h hpub⟩
    · exact ⟨hpool, hpub⟩

/-- **The batch from `D` to `D'` programs the public cells at `D` into those at `D'`.** -/
theorem programmed_publicCells (θ : DecomposedTable) {D D' : Set ValuePosition} (h : D ⊆ D') :
    programmed (publicCells θ D)
      ((batchInputs (disclosureTable θ) D D').flatMap (inputPorts θ.1 θ.2.1)) =
      publicCells θ D' :=
  programmed_hardwiredOfInputs θ.1 θ.2.1 (mem_batchInputs_cover (disclosureTable θ) h)

/-- The transcript extended discloses more. -/
theorem disclosedLog_subset_append (L : SeededHashes)
    (log log' : SigningLog Message SigningAnswer) :
    disclosedLog L log ⊆ disclosedLog L (log ++ log') := by
  rintro p (hp | hp)
  · exact Or.inl hp
  · obtain ⟨e, he, hp⟩ := Set.mem_iUnion₂.1 hp
    exact Or.inr (Set.mem_iUnion₂.2 ⟨e, List.mem_append_left _ he, hp⟩)

/-- **The disclosure batch of a request programs the public cells of the transcript into those
of the transcript extended by the request.** -/
theorem programmed_batchPorts (θ : DecomposedTable) (log : SigningLog Message SigningAnswer)
    (message : Message) (answer : SigningAnswer) :
    programmed (publicCells θ (disclosedLog (disclosureTable θ) log))
      (batchPorts θ log message answer) =
      publicCells θ (disclosedLog (disclosureTable θ) (log ++ [⟨message, answer⟩])) :=
  programmed_publicCells θ (disclosedLog_subset_append _ log _)

/-! ## At the start only the root is disclosed -/

theorem disclosedLog_nil (L : SeededHashes) : disclosedLog L [] = {rootPosition} := by
  simp [disclosedLog]

/-- A tree position below the top level is not the root. -/
theorem treePosition_ne_rootPosition {lay : Layer} {tree : TreeIndex} {level node : ℕ}
    (h : level < maxLayerHeight) : treePosition lay tree level node ≠ rootPosition := by
  intro heq
  simp only [treePosition, rootPosition, ValuePosition.tree.injEq, Fin.mk.injEq] at heq
  obtain ⟨-, -, hlevel, -⟩ := heq
  rw [Nat.mod_eq_of_lt (h.trans (Nat.lt_succ_self _)),
    Nat.mod_eq_of_lt (Nat.lt_succ_self _)] at hlevel
  omega

/-- **No structural slot of the table has its whole payload at the root**: the root is at the
top level of the top tree, and payloads are chain positions, nodes below their output's level,
surrogates and FORS positions. -/
theorem not_payloadIn_rootPosition (s : Slot) (hs : InTable s)
    (hp : PayloadIn (· = rootPosition) s) : False := by
  cases s with
  | hash domain =>
    cases domain with
    | chain lay tree leaf chain step =>
      exact absurd hp (by simp [PayloadIn, chainPosition, rootPosition, treePosition])
    | leaf lay tree leaf =>
      exact absurd (hp ⟨0, numChains_pos⟩)
        (by simp [chainPosition, rootPosition, treePosition])
    | node lay tree level nodeIdx =>
      obtain ⟨-, hlevel, hheight, -, -⟩ := hs
      have hlt : level - 1 < maxLayerHeight := by
        have := layerHeight_le lay
        omega
      simp only [PayloadIn] at hp
      split_ifs at hp with hkept
      · exact treePosition_ne_rootPosition hlt hp.1
      · exact treePosition_ne_rootPosition hlt hp.1
    | encoding => exact hp
    | forsLeaf index κ leaf =>
      exact absurd hp (by simp [PayloadIn, rootPosition, treePosition])
    | forsNode index κ level node =>
      exact absurd hp.1 (by simp [forsPosition, rootPosition, treePosition])
    | forsRoots index =>
      exact absurd (hp ⟨0, Params.forsTrees_pos⟩)
        (by simp [forsPosition, rootPosition, treePosition])
  | keygen => exact hp
  | randomizer => exact hp
  | digest => exact hp

/-- **From the root alone nothing else is computable.** -/
theorem known_rootPosition {p : ValuePosition} (h : Known {rootPosition} p) : p = rootPosition :=
  Set.mem_singleton_iff.1 (known_subset (K := {rootPosition}) subset_rfl
    (fun s hs hp ↦ (not_payloadIn_rootPosition s hs
      (hp.mono fun _ hq ↦ Set.mem_singleton_iff.1 hq)).elim) h)

/-- **No input is public from the root alone.** -/
theorem not_publicInput_rootPosition (L : SeededHashes) (input : HashInput) :
    ¬ PublicInput L {rootPosition} input := by
  rintro (⟨s, ⟨hs, hp⟩, -⟩ | ⟨lay, tree, leaf, counter, -, hknown⟩)
  · exact not_payloadIn_rootPosition s hs (hp.mono fun _ hq ↦ known_rootPosition hq)
  · have h := known_rootPosition hknown
    unfold keyMessagePosition at h
    split_ifs at h with hbelow
    · simp [treePosition, rootPosition, topLayer] at h
    · simp [rootPosition, treePosition] at h

/-- **At the empty transcript the public cells are the empty cells** the hybrid starts from. -/
theorem publicCells_nil (θ : DecomposedTable) :
    publicCells θ (disclosedLog (disclosureTable θ) []) =
      emptyHardwiredCells RateBits CapacityBits := by
  rw [disclosedLog_nil]
  have h : {input | input ∈ honestPool (disclosureTable θ) ∧
      PublicInput (disclosureTable θ) {rootPosition} input} = ∅ :=
    Set.eq_empty_of_forall_notMem fun input hin ↦
      not_publicInput_rootPosition (disclosureTable θ) input hin.2
  rw [publicCells, h, hardwiredOfInputs_empty]

/-! ## The hardwired game within the public cells -/

section game

variable {Inv : Set (HardwiredRegister RateBits CapacityBits Unit)}

/-- A program call from the hardwired cells `W` sets its cell in `W`; it is not charged. -/
theorem callsWithin_programCall {B : QReg} (W : HardwiredCells RateBits CapacityBits)
    (port : ProgramPort RateBits CapacityBits) :
    CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead Inv
      {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 = W} (programCall (B := B) port)
      (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit |
        s.2.1 = W.setCell port.cell (some port.value)}) := by
  have hquery : CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead Inv
      {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 = W}
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := HardwiredSpec) (.inr port) B
        (unitSplit B port))
      (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit |
        s.2.1 = W.setCell port.cell (some port.value)}) :=
    callsWithin_query₂ _ _ _ _ _ (fun h ↦ absurd h (not_spongeOrRead_inr port)) fun r _ hσ ↦
      querySupportedOn_programmedRuntime_step_inr_singleton () port r W hσ
  refine callsWithin_bind₂ hquery fun _ ↦ ?_
  exact callsWithin_bind₂ (callsWithin_act _ _) fun _ ↦ callsWithin_pure₂ _ _ _ subset_rfl

/-- **The program calls of a list of ports** from the hardwired cells `W` end at
`programmed W ports`; none is charged. -/
theorem callsWithin_programCalls {B : QReg} :
    ∀ (ports : List (ProgramPort RateBits CapacityBits)) (W : HardwiredCells RateBits CapacityBits),
      CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead Inv
        {s : HardwiredRegister RateBits CapacityBits Unit | s.2.1 = W}
        (programCalls (B := B) ports)
        (fun _ _ ↦ {s : HardwiredRegister RateBits CapacityBits Unit |
          s.2.1 = programmed W ports})
  | [], W => by
    rw [programCalls]
    exact callsWithin_pure₂ _ _ _ subset_rfl
  | port :: rest, W => by
    rw [programCalls]
    exact callsWithin_bind₂ (callsWithin_programCall W port) fun _ ↦
      callsWithin_programCalls rest _

/-- A program of the hybrid's runtime calling only sponge and read ports keeps a set of states
closed under the hardwired cells, from inside the invariant. -/
theorem callsWithin_spongeOrRead (S : Set (HardwiredRegister RateBits CapacityBits Unit))
    (hcells : ∀ s ∈ S, ∀ s' : HardwiredRegister RateBits CapacityBits Unit,
      s'.2.1 = s.2.1 → s' ∈ S)
    (hS : S ⊆ Inv) {W : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} HardwiredSpec W A} (hx : CallsOnly spongeOrRead x) :
    CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead Inv S x
      (fun _ _ ↦ S) :=
  callsWithin_of_callsOnly spongeOrRead _ hS
    (fun port hport r _ hσ ↦ keeps_of_spongeOrRead () S hcells port hport r hσ) hx

/-- The simulated permutation calls make no program call. -/
theorem callsOnly_spongeOrRead_mapLens_keyLens {W : QReg → Type} {A : QReg}
    (y : QuantumComp LocalSig.instruments.{0} (spongeKeySpec RateBits CapacityBits) W A) :
    CallsOnly spongeOrRead (IFreeM.mapLens keyLens y) :=
  (callsOnly_iff_isChargeBound spongeOrRead _).2 (IFreeM.IsChargeBound.mapLens keyLens
    (isChargeBound_of_charge_eq_zero
      (c := fun s a ↦ portCharge (fun port ↦ if spongeOrRead port then 0 else 1) s
        (keyLens.toFunA s a))
      (fun _ c ↦ by rcases c with o | ⟨port, remainder, split⟩ <;> rfl) y))

/-- The adversary's permutation calls, simulated at the inner permutation, make no program
call. -/
theorem callsOnly_spongeOrRead_liftedCall (π : Equiv.Perm SpongeState) (p : PermutationPort)
    (E : QReg) {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E) :
    CallsOnly spongeOrRead (liftedCall π p E ℓ) :=
  callsOnly_spongeOrRead_mapLens_keyLens _

/-- The signer's reads make no program call. -/
theorem callsOnly_spongeOrRead_digestReads {B : QReg} (Δ : HardwiredData) (message : Message) :
    CallsOnly spongeOrRead (digestReads (B := B) Δ message) :=
  (callsOnly_iff_isChargeBound spongeOrRead _).2 (isChargeBound_map _ _
    (isChargeBound_readEval_zero Δ.inner _ (fun _ ↦ rfl) true _
      (digestComputation Δ.secretKey message)))

/-- The verifier's reads make no program call. -/
theorem callsOnly_spongeOrRead_verifyReads [ShakeTable] {B : QReg} (π : Equiv.Perm SpongeState)
    (publicKey : PublicKey) (message : Message) (signature : Signature) :
    CallsOnly spongeOrRead (verifyReads π (B := B) (Memory := Unit) publicKey message signature) :=
  (callsOnly_iff_isChargeBound spongeOrRead _).2
    (isChargeBound_readEval_zero π _ (fun _ ↦ rfl) _ _ _)

variable (θ : DecomposedTable)

/-- **The public states**: the register states whose hardwired cells are the public cells of
some transcript. -/
def publicStates : Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | ∃ log : SigningLog Message SigningAnswer,
    s.2.1 = publicCells θ (disclosedLog (disclosureTable θ) log)}

/-- The register states whose hardwired cells are the public cells of the transcript `log`. -/
def publicAt (log : SigningLog Message SigningAnswer) :
    Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | s.2.1 = publicCells θ (disclosedLog (disclosureTable θ) log)}

theorem publicAt_subset_publicStates (log : SigningLog Message SigningAnswer) :
    publicAt θ log ⊆ publicStates θ :=
  fun _ hs ↦ ⟨log, hs⟩

theorem publicAt_cells (log : SigningLog Message SigningAnswer) :
    ∀ s ∈ publicAt θ log, ∀ s' : HardwiredRegister RateBits CapacityBits Unit,
      s'.2.1 = s.2.1 → s' ∈ publicAt θ log :=
  fun _ hs _ h ↦ h.trans hs

theorem publicStates_cells :
    ∀ s ∈ publicStates θ, ∀ s' : HardwiredRegister RateBits CapacityBits Unit,
      s'.2.1 = s.2.1 → s' ∈ publicStates θ :=
  fun _ ⟨log, hs⟩ _ h ↦ ⟨log, h.trans hs⟩

/-- **A signing request** from the public cells of the transcript: the signer's reads keep them,
the batch moves them to the public cells of the transcript extended by the request and its
answer. -/
theorem callsWithin_hardwiredSigningAnswer (lr : LoggedRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead (publicStates θ)
      (publicAt θ lr.1) (hardwiredSigningAnswer (tableData θ) lr E ℓ)
      (fun _ l ↦ publicAt θ (lr.1 ++ [⟨lr.2, l.2⟩])) := by
  unfold hardwiredSigningAnswer
  refine callsWithin_bind₂ (callsWithin_act _ _) fun _ ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ publicAt θ lr.1)
    (callsWithin_spongeOrRead (publicAt θ lr.1) (publicAt_cells θ lr.1)
      (publicAt_subset_publicStates θ lr.1)
      (callsOnly_spongeOrRead_digestReads (tableData θ) lr.2))
    fun digest ↦ ?_
  refine callsWithin_bind₂ (callsWithin_programCalls _ _) fun _ ↦ ?_
  exact callsWithin_pure₂ _ _ _ fun s hs ↦ hs.trans (programmed_batchPorts θ lr.1 lr.2 _)

/-- **The challenged adversary** from the public cells of any transcript: every sponge or read
call at a public state, ending at one. -/
theorem callsWithin_hardwiredChallenged {α : Type} :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (log : SigningLog Message SigningAnswer),
      CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead (publicStates θ)
        (publicAt θ log)
        (hardwiredChallenged (tableData θ) (logRequests₂ (withSigningLogFrom plain y) log))
        (fun _ _ ↦ publicStates θ) := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_pure, hardwiredChallenged_pure]
    exact callsWithin_pure₂ _ _ _ (publicAt_subset_publicStates θ log)
  | primBind A B o k ih =>
    intro plain log
    rw [logRequests₂_withSigningLogFrom_primBind, hardwiredChallenged_primBind]
    exact .primBind _ _ _ _ fun b ↦ ih b plain log
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_permutation, hardwiredChallenged_permutation₂]
      exact callsWithin_bind₂ (T := fun _ _ ↦ publicAt θ log)
        (callsWithin_spongeOrRead (publicAt θ log) (publicAt_cells θ log)
          (publicAt_subset_publicStates θ log) (callsOnly_spongeOrRead_liftedCall θ.2.1 p E ℓ))
        fun _ ↦ ih () plain log
    | signing r =>
      intro plain log
      rw [logRequests₂_withSigningLogFrom_signing, hardwiredChallenged_signing]
      have hsign : CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead
          (publicStates θ) (publicAt θ log) (hardwiredSigningAnswer (tableData θ) (log, r) E ℓ)
          (fun _ l ↦ publicAt θ (log ++ [⟨r, l.2⟩])) :=
        callsWithin_hardwiredSigningAnswer θ (log, r) E ℓ
      refine callsWithin_bind₂ hsign fun a ↦ ?_
      have hih := ih a.1 (plain ++ [⟨r, a.1⟩]) (log ++ [⟨r, a⟩])
      exact hih

/-- **The hardwired game within the public cells**: from the public cells of the empty
transcript, every sponge or read call of the game is made at a public state, and the game ends
at one. -/
theorem callsWithin_hardwiredGame (A : SchemeAdversary) :
    CallsWithin (programmedRuntime RateBits CapacityBits ()) spongeOrRead (publicStates θ)
      (publicAt θ []) (hardwiredGame (tableData θ) A) (fun _ _ ↦ publicStates θ) := by
  let _ : ShakeTable := (decomposedTable θ).shakeTable
  rw [hardwiredGame, tableData_inner, tableData_publicKey]
  refine callsWithin_bind₂
    (callsWithin_hardwiredChallenged θ (A (decomposedTable θ).publicKey) [] []) fun run ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ publicStates θ)
    (callsWithin_spongeOrRead (publicStates θ) (publicStates_cells θ) subset_rfl
      (callsOnly_spongeOrRead_verifyReads θ.2.1 _ _ _)) fun _ ↦ ?_
  exact callsWithin_pure₂ _ _ _ subset_rfl

end game

end SufCma

end leanSphincs.Quantum
