module

public import Proof.V2.Front.Rows
public import Proof.V2.Lib.Expect
public import Proof.LazyRun.Resample
public import Proof.LazyRun.PreparedEncodings
public import Proof.Classification.Win
public import Proof.Scheme.Counter

@[expose] public section

/-!
# The eager world of the front end (BLUEPRINT §5.1, hops H1–H3; PLAN-FRONTEND §1.1)

After seed elimination (H1, `Det.forgeAdvantage_le_seedFree`), the seed-free game is an average over one `Sample`
of the run of the hidden-row program (`HiddenBridge.evalDist_seedFree_completion`): a key output, the structural
coordinate table `fixed`, the high parts of the programmed answers, the remaining structural outputs, the table of
outside answers, and the coordinate table completed uniformly off the known coordinates (H2). `prior` is that
law, as a `PMF`.

Given a sample, every query of the game has a fixed answer law:
- `answerFn`: the programmed oracle `HiddenGraph.answer` of the sample (canonical chain and FORS leaf rows from the
  coordinate table, pair rows from the pair labels, everything else from the structural cache or the outside table);
- `signAns`: the graph-reveal signer `GraphView.signCostSourceLoop` from a uniform start `R0`, run on that oracle
  with its reveals read from the coordinate table (H3: the signer is a disclosure signer).

`Virt` is the part of the sample that key generation fixes for the bookkeeping (P1A §1.1, virtual disclosure):
the sample's structural parts and every key's prepared counter search (`prepared`). The hidden cells (chain
values, FORS secrets and labels) and the outside answers at inputs not yet queried are not in it. `Bad₀` is the
counter failure of PHASE1A-errata Erratum 2: some key on the path of an index has no valid counter.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

noncomputable local instance : Fintype SampleCell := sampleCellFintype

/-! ## The sample and its law -/

/-- One sample of the seed-free game (`HiddenBridge.evalDist_seedFree_completion`). -/
structure Sample where
  keyOutput : HashOutput
  fixed : HiddenGraph.Table
  highs : CoordinateHighs
  remaining : RemainingOutputs
  outside : Eager.Table
  table : HiddenGraph.Table

/-- The law of a sample: independent uniform parts, the coordinate table uniform off the known coordinates of
`fixed` (H2). -/
noncomputable def prior : PMF Sample :=
  (unif HashOutput).bind fun keyOutput => (unif HiddenGraph.Table).bind fun fixed =>
    (unif CoordinateHighs).bind fun highs => (unif RemainingOutputs).bind fun remaining =>
      (unif Eager.Table).bind fun outside => (unif HiddenGraph.Table).map fun fresh =>
        ⟨keyOutput, fixed, highs, remaining, outside, tableExtending (knownOf fixed) fresh⟩

namespace Sample

variable (ω : Sample)

/-- The public parameter `P`. -/
def parameter : PublicParameter := truncateHash ω.keyOutput

/-- The public data of the key (the signer's labels and paths). -/
noncomputable def data : GraphView.PublicData :=
  GraphView.publicData (Assembly.labelsOf (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
    (splitAnswers ω.highs ω.remaining ω.fixed))

/-- The programmed oracle of the sample (the hash oracle of `HiddenBridge.hiddenRun`). -/
noncomputable def answerFn : HashInput → HashOutput :=
  HiddenGraph.answer ω.parameter candidateActive ω.table (fun address => ω.highs address.outputCoordinate)
    (pairLabel ω.remaining)
    (outsideFn (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed) (splitAnswers ω.highs ω.remaining ω.fixed)
      ω.outside)

/-- The signer's answer on `m` from the start `R0`: the graph-reveal scan of `HiddenBridge.hiddenRun`'s signer,
on the sample's oracle and coordinate table. -/
noncomputable def signAt (m : Message) (R0 : Randomness) : PMF (Option Signature) :=
  simulateQ (Stop.fixedCostPMF (fun y => ω.answerFn y) ω.table)
    (GraphView.signCostSourceLoop ω.parameter ω.data m digestAttemptLimit R0)

/-- The signer: a uniform start `R0`, then the scan from it; the start is kept with the signature. -/
noncomputable def signAns (m : Message) : PMF (Randomness × Option Signature) :=
  (unif Randomness).bind fun R0 => (ω.signAt m R0).map fun s => (R0, s)

end Sample

/-! ## Prepared counter searches -/

/-- The first of `n` trials from `t` that `g` accepts, with its trial number. -/
def firstSome {β : Type} (g : ℕ → Option β) : ℕ → ℕ → Option (ℕ × β)
  | 0, _ => none
  | n + 1, t => match g t with
    | some b => some (t, b)
    | none => firstSome g n (t + 1)

/-- The prepared counter search of every key: the first of the `2^32` counters whose answer decodes to a codeword
(the honest search of `ReferenceChoice.search`, read from the sample's oracle). -/
noncomputable def Sample.prepared (ω : Sample) (key : Concrete.OtsKey) : Option (Counter × Encoding) :=
  (firstSome (fun c => TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1
      key.2.2 (keyMessages ω.data key) c))) encodingAttemptLimit 0).map
    fun r => (BitVec.ofNat counterBits r.1, r.2)

/-! ## The bookkeeping's part of a sample -/

/-- What key generation fixes for the bookkeeping (P1A §1.1): the structural parts of the sample and the prepared
counter searches. -/
structure Virt where
  keyOutput : HashOutput
  fixed : HiddenGraph.Table
  highs : CoordinateHighs
  remaining : RemainingOutputs
  prepared : Concrete.OtsKey → Option (Counter × Encoding)

/-- The bookkeeping's part of a sample. -/
noncomputable def Sample.virt (ω : Sample) : Virt := ⟨ω.keyOutput, ω.fixed, ω.highs, ω.remaining, ω.prepared⟩

namespace Virt

variable (v : Virt)

/-- The public parameter `P`. -/
def parameter : PublicParameter := truncateHash v.keyOutput

/-- The public data of the key. -/
noncomputable def data : GraphView.PublicData :=
  GraphView.publicData (Assembly.labelsOf (splitMaterial v.keyOutput v.highs v.remaining v.fixed)
    (splitAnswers v.highs v.remaining v.fixed))

/-- The public key. -/
noncomputable def pk : PublicKey := ⟨v.data.root, v.parameter⟩

/-- The signed codeword of a key, when its counter search succeeded. -/
def word (key : Concrete.OtsKey) : Option Encoding := (v.prepared key).map Prod.snd

/-- **bad₀** (PHASE1A-errata Erratum 2): the counter search of some key on the path of an index fails. -/
def Bad₀ : Prop := ∃ (i : Index) (lay : Layer), v.prepared (Concrete.keyAt i lay) = none

end Virt

theorem Sample.virt_parameter (ω : Sample) : ω.virt.parameter = ω.parameter := rfl

theorem Sample.virt_data (ω : Sample) : ω.virt.data = ω.data := rfl

/-! ## Digests and views -/

/-- The message digest that a digest call's output gives. -/
def digestOfOutput (h : HashOutput) : MessageDigest := BitVec.ofNat messageDigestBits h.toNat

/-- A digest output lands in the kept instances. -/
def LandsOut (h : HashOutput) : Prop := Landed (Concrete.blockIndex h)

/-- The kept instance of an index in the kept range. -/
def instOf (i : Index) (h : Landed i) : Inst :=
  ⟨i.val, by
    have h' : i.val / 2 ^ subtreeHeight = 0 := h
    rcases Nat.lt_or_ge i.val (2 ^ subtreeHeight) with hlt | hge
    · exact hlt
    · exact absurd h' (Nat.ne_of_gt (Nat.div_pos hge (Nat.two_pow_pos _)))⟩

/-- The kept instance of an index, if it is kept. -/
noncomputable def instOpt (i : Index) : Option Inst := if h : Landed i then some (instOf i h) else none

/-- The kept view of a landed digest output: its instance and its FORS leaves. -/
noncomputable def viewOf (h : HashOutput) : Option View :=
  (instOpt (Concrete.blockIndex h)).map fun I => (I, Concrete.digestLeaves (digestOfOutput h))

/-- The signer's scan from `R`: the first randomizer of at most `A` whose digest output `g R` lands. -/
def scanFirst (lands : Randomness → Prop) [DecidablePred lands] : ℕ → Randomness → Option Randomness
  | 0, _ => none
  | A + 1, R => if lands R then some R else scanFirst lands A (succRand R)

/-- `R` is visited by the scan from `R0` that stops at `stop` (or runs all `digestAttemptLimit` attempts). -/
def InScan (R0 : Randomness) (stop : Option Randomness) (R : Randomness) : Prop :=
  ∃ i < digestAttemptLimit, (succRand^[i]) R0 = R ∧ ∀ j < i, some ((succRand^[j]) R0) ≠ stop

end leanSphincs.V2
