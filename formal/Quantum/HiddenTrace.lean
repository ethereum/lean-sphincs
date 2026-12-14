module

public import Quantum.HeadSources
public import Quantum.FinalAgreement

@[expose] public section

/-!
# The event `H`: the verifier's trace names an undisclosed value

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The win in the idealized game is stated at `f` = the
coin table at every honest input and the final databases elsewhere, with the event `H` split
off: verifying the forgery evaluates a hash whose input contains a value the attacker was never
shown. This file states `H` on the final states of the ideal game and bounds its mass, summed
over the coins, at the coin value of the hidden target.

* **Lazy sampling of the outcome, bit by bit, at the purified runtime.** The ideal law is taken
  at the purified hardwired runtime (`idealLaw`, `Quantum/SqueezeHybrid.lean`); the final states
  of the game's outcome (`hardwiredGameOutcome`, `Quantum/FinalAgreement.lean`) there are lazily
  sampled by the parameter-aware bit label of the hardwired cells at a fixed assignment of the
  bits of the base (`finalLazilySampled_purifiedHardwiredRuntime_domain`,
  `agreeUntil_hardwiredGameOutcome_bits`, `finalLazilySampled_purified_outcomeBitsAt`).
* **The trace and its candidates.** `verifierTrace π pk o`: the inputs the verifier queries at
  the union view of the read log of the outcome `o`. `payloadPositions domain`: the payload
  positions of a domain; `inputPositions t`: those of the domain the input's fields name, in
  range. `digestAt t k`: the `digestBits` bits of `t` from byte `k`.
* **The event** (`HiddenTrace`, `hiddenTraceSet`, `hiddenTraceMass`): some input of the trace
  carries, at some byte offset, the value of one of its candidate positions whose digest slots
  are all outside the bit label of the final hardwired cells. The offset is not tied to the
  payload layout, so the event contains the case of an honest input of a slot that is not
  public.
* **The bound** (`sum_hiddenTraceMass_le`): if every outcome's trace has
  `∑_t |inputPositions t| · |t| ≤ M` (`traceCount`), the masses of `H` summed over the coins are
  at most `M · 2^-digestBits` per coin assignment (`traceRate`), by the final view lemma with
  tuple sources (`sum_finalMass_adaptive_le_tuple`): the source of a final state in `H` is the
  digest slots of the position, which spell the digest at the offset.

**Status.** The event and its bound; the numeric value of `M` (the verifier's round bound times
the input lengths and payload sizes) and the classification of `win ∧ ¬H` are later parts. The
digest inputs and the randomizer inputs name no position, so they carry no candidate here. No
security theorem is proved in this file.
-/

open Matrix Finset
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma
open leanSphincs.Keccak (padFirst)

/-! ## Lazy sampling at the purified runtime -/

section purified

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **The lazy-sampling property of the final states of the purified hardwired runtime for a
domain label**, as `finalLazilySampled_programmedRuntime_domain`. -/
theorem finalLazilySampled_purifiedHardwiredRuntime_domain {Slot : Type} [Fintype Slot]
    [DecidableEq Slot] {Value : Slot → Type} [∀ slot, Fintype (Value slot)]
    [∀ slot, DecidableEq (Value slot)] {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w}
    {A : QReg} (T : HardwiredCells Rate Capacity)
    (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      DomainWithin W W' → disclosedOf W ⊆ disclosedOf W')
    (base : Finset Slot) (hbase : ∀ W : HardwiredCells Rate Capacity, base ⊆ disclosedOf W)
    (memory₀ : Memory)
    (x : ((slot : Slot) → Value slot) → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ₀ : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Memory))
      (A × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ)
    (hagree : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ (values values' : (slot : Slot) → Value slot), AgreeOn disclosed values values' →
        AgreeUntil (LeavesLabel disclosedOf disclosed) (x values) (x values')) :
    FinalLazilySampled (purifiedHardwiredRuntime Rate Capacity T memory₀) I
      (fun s : PurifiedRegister Rate Capacity Memory ↦ disclosedOf s.2.1) x (fun _ ↦ ρ₀) :=
  finalLazilySampled_of_agreeUntil_base (purifiedHardwiredRuntime Rate Capacity T memory₀) I
    (fun s : PurifiedRegister Rate Capacity Memory ↦ disclosedOf s.2.1)
    (LeavesLabel disclosedOf) (fun _ ↦ Set.univ) (fun _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ querySupportedOn_univ _ _)
    (fun disclosed _ port _ r σ hσ ↦ by
      have h := querySupportedOn_purifiedHardwired_step_domain T
        {W | ¬ disclosedOf W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((hmono W W' hWW').trans hW')) memory₀ port r
        (hσ.mono fun s hs ↦ hs.2)
      exact h.mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    (fun disclosed _ port hleave _ r σ hσ ↦
      (querySupportedOn_purifiedHardwired_step_of_leavesLabel_domain T disclosedOf memory₀
        disclosed hleave r hσ).mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    base (fun _ s _ ↦ hbase s.2.1) x (fun _ ↦ callsOnly_true _) ρ₀
    (fun _ ↦ querySupportedOn_univ _ _) hagree

end purified

variable [Params]

/-- **The outcome of the ideal game agrees under two coins agreeing on a disclosed set of bits
containing the bits of the base, until a program port leaves the set**, as the game does
(`agreeUntil_hardwiredGame_bits`). -/
theorem agreeUntil_hardwiredGameOutcome_bits {disclosed : Finset BitSlot}
    (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
    (cellLabel : RateBits → Finset BitSlot)
    (hhead : HeadLabel (coinSeeded seed coins).parameter cellLabel) (A : SchemeAdversary) :
    AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed)
      (hardwiredGameOutcome (coinData π seed coins) A)
      (hardwiredGameOutcome (coinData π seed coins') A) := by
  have hinit : InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGameOutcome
  rw [← coinData_publicKey_eq_of_agreeOn π seed (agreeOn_of_agreeBits hagree hbase)]
  simp only [coinData_inner]
  exact (agreeUntil_hardwiredChallenged_logRequests_bits hbase π seed hagree cellLabel hhead
    (withSigningLog (A (coinData π seed coins).publicKey)) [] hinit).bind₂
    fun run ↦ agreeUntil_refl _ _

/-- The outcome of the game under a family of bits, at a fixed assignment of the bits of the
base. -/
noncomputable def outcomeGameAt (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (A : SchemeAdversary) (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2) :
    QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit)
      (((Message × Signature) × SigningLog Message (Option Signature)) × (Bool × ReadLog × Bool)) :=
  hardwiredGameOutcome (coinData π seed (toCoins (updateOn (bitsOf base) bits baseBits))) A

/-- **The final states of the outcome at a fixed assignment of the base are lazily sampled by
the parameter-aware bit label** at the purified runtime of any hardwired cells. -/
theorem finalLazilySampled_purified_outcomeBitsAt (T : HardwiredCells RateBits CapacityBits)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (baseBits : (s : bitsOf base) → ZMod 2)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (PurifiedRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (PurifiedRegister RateBits CapacityBits Unit)) ℂ) :
    FinalLazilySampled (purifiedHardwiredRuntime RateBits CapacityBits T ()) .instruments
      (fun s : PurifiedRegister RateBits CapacityBits Unit ↦
        coinBitsAt (baseParameter seed baseBits) s.2.1)
      (outcomeGameAt π seed A baseBits) (fun _ ↦ ρ₀) :=
  finalLazilySampled_purifiedHardwiredRuntime_domain .instruments T
    (coinBitsAt (baseParameter seed baseBits)) (fun _ _ ↦ cellsLabel_mono _) (bitsOf base)
    (bitsOf_base_subset_cellsLabel _) () (outcomeGameAt π seed A baseBits) ρ₀
    (fun disclosed hbase bits bits' hagree ↦ by
      have h : AgreeBits disclosed (toCoins (updateOn (bitsOf base) bits baseBits))
          (toCoins (updateOn (bitsOf base) bits' baseBits)) := by
        unfold AgreeBits
        rw [coinBit_toCoins, coinBit_toCoins]
        exact agreeOn_updateOn_updateOn _ hagree baseBits
      unfold outcomeGameAt
      refine agreeUntil_hardwiredGameOutcome_bits hbase π seed h (cellBitsAt _) ?_ A
      rw [parameter_updateOn]
      exact headLabel_cellBitsAt _)

/-! ## The trace and its candidates -/

/-- The value of an outcome of the ideal game: the forgery with the signing log, and the
verifier's leaf. -/
abbrev OutcomeValue : Type :=
  ((Message × Signature) × SigningLog Message (Option Signature)) × (Bool × ReadLog × Bool)

/-- **The verifier's trace** of an outcome: the inputs the verifier queries at the union view of
its read log. -/
noncomputable def verifierTrace (π : Equiv.Perm SpongeState) (pk : PublicKey)
    (o : OutcomeValue) : List HashInput :=
  queries (unionKeccak π o.2.2.1.toSpongeDatabases)
    (Concrete.verify pk o.1.1.1 o.1.1.2 : OracleComp HashSpec Bool)

/-- **The payload positions of a domain**: the positions whose values the honest input of the
domain carries in its payload. -/
noncomputable def payloadPositions : HashDomain → Finset ValuePosition
  | .chain lay tree leaf chain step => {chainPosition lay tree leaf chain step.val}
  | .leaf lay tree leaf =>
    univ.image fun chain ↦ chainPosition lay tree leaf chain (chainLength - 1)
  | .node lay tree level nodeIdx =>
    if level ≤ keptHeight lay then
      {treePosition lay tree (level - 1) (2 * nodeIdx),
        treePosition lay tree (level - 1) (2 * nodeIdx + 1)}
    else {treePosition lay tree (level - 1) 0, surrogatePosition (level - 1)}
  | .encoding lay tree leaf => {keyMessagePosition lay tree leaf}
  | .forsLeaf index κ leaf => {.forsSecret index κ leaf}
  | .forsNode index κ level node =>
    {forsPosition index κ level.val (2 * node.val),
      forsPosition index κ level.val (2 * node.val + 1)}
  | .forsRoots index => univ.image fun κ ↦ forsPosition index κ forsHeight 0

open scoped Classical in
/-- **The candidate positions of an input**: the payload positions in range of the domain its
address fields name. -/
noncomputable def inputPositions (t : HashInput) : Finset ValuePosition :=
  match domainOfFields (slotFields t) with
  | some domain => (payloadPositions domain).filter PositionInRange
  | none => ∅

/-- **The digest an input carries from byte `k`**: its `digestBits` bits from there. -/
noncomputable def digestAt (t : HashInput) (k : ℕ) : Digest :=
  ofBits fun j : Fin digestBits ↦ inputBit (t.drop k) j.val

/-- **The trace count of an outcome**: the candidate positions times the byte offsets, summed
over the distinct inputs of the trace. -/
noncomputable def traceCount (π : Equiv.Perm SpongeState) (pk : PublicKey) (o : OutcomeValue) :
    ℕ :=
  ∑ t ∈ (verifierTrace π pk o).toFinset, (inputPositions t).card * t.length

/-! ## The size of the trace -/

theorem two_le_numChains : 2 ≤ numChains := by
  rw [Params.code.2.2.1]
  norm_num

/-- A domain has at most `numChains` payload positions. -/
theorem card_payloadPositions_le (domain : HashDomain) :
    (payloadPositions domain).card ≤ numChains := by
  cases domain with
  | chain => exact (Finset.card_singleton _).le.trans (by have := two_le_numChains; omega)
  | leaf lay tree leaf =>
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  | node lay tree level nodeIdx =>
    simp only [payloadPositions]
    split_ifs
    · exact (Finset.card_le_two).trans two_le_numChains
    · exact (Finset.card_le_two).trans two_le_numChains
  | encoding => exact (Finset.card_singleton _).le.trans (by have := two_le_numChains; omega)
  | forsLeaf => exact (Finset.card_singleton _).le.trans (by have := two_le_numChains; omega)
  | forsNode => exact (Finset.card_le_two).trans two_le_numChains
  | forsRoots index =>
    exact Finset.card_image_le.trans
      (by rw [Finset.card_univ, Fintype.card_fin]; exact Params.forsTrees_le)

open scoped Classical in
/-- An input has at most `numChains` candidate positions. -/
theorem card_inputPositions_le (t : HashInput) : (inputPositions t).card ≤ numChains := by
  unfold inputPositions
  split
  · exact (Finset.card_filter_le _ _).trans (card_payloadPositions_le _)
  · exact Nat.zero_le _

omit [Params] in
/-- A sum over the distinct elements of a list is at most the sum over the list (as
`sum_toFinset_le_sum_map` of `Quantum/DigestEntryCount.lean`, which this file does not import). -/
private theorem sum_toFinset_le_sum_map {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, ∑ t ∈ l.toFinset, f t ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact (sum_toFinset_le_sum_map f l).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left (sum_toFinset_le_sum_map f l) _

omit [Params] in
/-- An input is at most `136` bytes per block. -/
theorem length_le_blocks (t : HashInput) : t.length ≤ 136 * (blocks padFirst t).length := by
  rw [length_blocks]
  have := Nat.lt_mul_div_succ t.length (show 0 < 136 by norm_num)
  omega

/-- **The trace count is at most `numChains · 136 · verifyRoundBound`**: the candidate positions
of an input number at most `numChains`, and the verifier's inputs span at most
`verifyRoundBound` blocks of `136` bytes. -/
theorem traceCount_le (π : Equiv.Perm SpongeState) (pk : PublicKey) (o : OutcomeValue) :
    traceCount π pk o ≤ numChains * (136 * verifyRoundBound) := by
  let _ : ShakeTable := shakeTableOfView π
  unfold traceCount
  calc ∑ t ∈ (verifierTrace π pk o).toFinset, (inputPositions t).card * t.length
      ≤ ∑ t ∈ (verifierTrace π pk o).toFinset, numChains * t.length :=
        Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_right _ (card_inputPositions_le t)
    _ ≤ ((verifierTrace π pk o).map fun t ↦ numChains * t.length).sum :=
        sum_toFinset_le_sum_map _ _
    _ = numChains * ((verifierTrace π pk o).map List.length).sum := by
        rw [List.sum_map_mul_left]
    _ ≤ numChains * (136 * verifyRoundBound) := by
        refine Nat.mul_le_mul_left _ ?_
        have hrounds := hashRounds_queries_verify_le (unionKeccak π o.2.2.1.toSpongeDatabases)
          pk o.1.1.1 o.1.1.2
        unfold hashRounds at hrounds
        calc ((verifierTrace π pk o).map List.length).sum
            ≤ ((verifierTrace π pk o).map fun t ↦ 136 * (blocks padFirst t).length).sum :=
              List.sum_le_sum fun t _ ↦ length_le_blocks t
          _ = 136 * ((verifierTrace π pk o).map fun t ↦ (blocks padFirst t).length).sum := by
              rw [List.sum_map_mul_left]
          _ ≤ 136 * verifyRoundBound := Nat.mul_le_mul_left _ hrounds

/-- **The trace count is below `2^27`**: `36 · 136 · 2^14`. -/
theorem traceCount_lt (π : Equiv.Perm SpongeState) (pk : PublicKey) (o : OutcomeValue) :
    traceCount π pk o ≤ 2 ^ 27 := by
  refine (traceCount_le π pk o).trans ?_
  rw [Params.code.2.2.1]
  have := verifyRoundBound_le
  calc 36 * (136 * verifyRoundBound) ≤ 36 * (136 * 2 ^ 14) := by gcongr
    _ ≤ 2 ^ 27 := by norm_num

/-! ## The event -/

/-- **The event `H` at an outcome**: some input of the verifier's trace carries, at some byte
offset, the value under the coins of one of its candidate positions whose digest slots are all
outside the label `label`. -/
def HiddenTrace (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (label : Finset BitSlot) (o : OutcomeValue) : Prop :=
  ∃ t ∈ verifierTrace π (coinData π seed coins).publicKey o, ∃ q ∈ inputPositions t,
    ∃ k < t.length, Disjoint (positionSlots q) label ∧
      (coinSeeded seed coins).valueAt q = digestAt t k

/-- **The final states in `H`** at a leaf: those whose hardwired cells leave the trace's value
outside their parameter-aware bit label. -/
def hiddenTraceSet (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) :
    Set (p.1 × PurifiedState) :=
  {a | HiddenTrace π seed coins (coinBitsAt (coinSeeded seed coins).parameter a.2.2.1) p.2.2}

/-- The initial state of the ideal game at the purified runtime of the empty cells. -/
noncomputable abbrev purifiedInit : Matrix (QReg.of Unit × QReg.of PurifiedState)
    (QReg.of Unit × QReg.of PurifiedState) ℂ :=
  (SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix

/-- **The mass of `H`** in the final outcome of the ideal game against the purified runtime of
the empty cells. -/
noncomputable def hiddenTraceMass (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (A : SchemeAdversary) (coins : Coins) : ℝ≥0∞ :=
  finalMass (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (hiddenTraceSet π seed coins)

/-! ## The bound -/

section bound

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-- The public key at an assignment of the base bits. -/
noncomputable def basePublicKey (baseBits : (s : bitsOf base) → ZMod 2) : PublicKey :=
  (coinData π seed (toCoins (updateOn (bitsOf base) (fun _ ↦ 0) baseBits))).publicKey

/-- The public key is the base assignment's, whatever the other bits. -/
theorem publicKey_updateOn (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2) :
    (coinData π seed (toCoins (updateOn (bitsOf base) bits baseBits))).publicKey =
      basePublicKey π seed baseBits := by
  refine coinData_publicKey_eq_of_agreeOn π seed (agreeOn_of_agreeBits (disclosed := bitsOf base)
    ?_ subset_rfl)
  unfold AgreeBits
  rw [coinBit_toCoins, coinBit_toCoins]
  intro slot hslot
  rw [updateOn_apply_of_mem _ _ _ hslot, updateOn_apply_of_mem _ _ _ hslot]

open scoped Classical in
/-- **The sources of a final state**: the digest slots of the candidate positions of the inputs
of the trace. -/
noncomputable def traceSources (pk : PublicKey) (o : OutcomeValue) : Finset (Finset BitSlot) :=
  (verifierTrace π pk o).toFinset.biUnion fun t ↦ (inputPositions t).image positionSlots

open scoped Classical in
/-- **The admissible tuples on a set of slots**: the tuples a candidate position whose digest
slots are the set spells from a digest the input carries. -/
noncomputable def traceTuples (pk : PublicKey) (o : OutcomeValue) (S : Finset BitSlot) :
    Finset ((s : S) → ZMod 2) :=
  (verifierTrace π pk o).toFinset.biUnion fun t ↦
    ((inputPositions t).filter fun q ↦ positionSlots q = S).biUnion fun q ↦
      (range t.length).image fun k ↦ tupleOf q S (digestAt t k)

/-- **The trace rate** at a bound `M` on the trace counts: `M · 2^-digestBits`. -/
noncomputable def traceRate (M : ℕ) : ℝ≥0∞ := M * ((2 : ℝ≥0∞) ^ digestBits)⁻¹

open scoped Classical in
/-- **The admissible fraction of the tuples at the sources of a final state** is at most the
trace count times `2^-digestBits`. -/
theorem sum_card_traceTuples_le (pk : PublicKey) (o : OutcomeValue) :
    ∑ S ∈ traceSources π pk o, ((traceTuples π pk o S).card : ℝ≥0∞) *
      (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤ traceRate (traceCount π pk o) := by
  have hcard : ∀ S ∈ traceSources π pk o,
      (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
    intro S hS
    obtain ⟨t, -, hS⟩ := Finset.mem_biUnion.1 hS
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hS
    have hrange : PositionInRange q := by
      unfold inputPositions at hq
      split at hq
      · exact (Finset.mem_filter.1 hq).2
      · exact absurd hq (Finset.notMem_empty _)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_positionSlots hrange, Nat.cast_pow,
      Nat.cast_ofNat]
  have hnat : ∑ S ∈ traceSources π pk o, (traceTuples π pk o S).card ≤ traceCount π pk o := by
    calc ∑ S ∈ traceSources π pk o, (traceTuples π pk o S).card
        ≤ ∑ S ∈ traceSources π pk o, ∑ t ∈ (verifierTrace π pk o).toFinset,
            ((inputPositions t).filter fun q ↦ positionSlots q = S).card * t.length := by
          refine Finset.sum_le_sum fun S _ ↦ Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun t _ ↦ Finset.card_biUnion_le.trans ?_)
          calc ∑ q ∈ (inputPositions t).filter (fun q ↦ positionSlots q = S),
                ((range t.length).image fun k ↦ tupleOf q S (digestAt t k)).card
              ≤ ∑ _q ∈ (inputPositions t).filter (fun q ↦ positionSlots q = S), t.length :=
                Finset.sum_le_sum fun q _ ↦ Finset.card_image_le.trans (Finset.card_range _).le
            _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ t ∈ (verifierTrace π pk o).toFinset, (∑ S ∈ traceSources π pk o,
            ((inputPositions t).filter fun q ↦ positionSlots q = S).card) * t.length := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ traceCount π pk o := by
          refine Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_right _ ?_
          rw [Finset.sum_card_fiberwise_eq_card_filter]
          exact Finset.card_filter_le _ _
  calc ∑ S ∈ traceSources π pk o, ((traceTuples π pk o S).card : ℝ≥0∞) *
        (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹
      = ∑ S ∈ traceSources π pk o,
          ((traceTuples π pk o S).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ :=
        Finset.sum_congr rfl fun S hS ↦ by rw [hcard S hS]
    _ = ((∑ S ∈ traceSources π pk o, (traceTuples π pk o S).card : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ traceRate (traceCount π pk o) :=
        mul_le_mul' (by exact_mod_cast hnat) le_rfl

open scoped Classical in
/-- **Every final state in `H` has a source**: the digest slots of the position, outside the
label, on which the bits spell the digest the input carries at the offset. -/
theorem exists_traceSource (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2)
    (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) (a : p.1 × PurifiedState)
    (ha : a ∈ hiddenTraceSet π seed (toCoins (updateOn (bitsOf base) bits baseBits)) p) :
    ∃ S ∈ traceSources π (basePublicKey π seed baseBits) p.2.2,
      (∀ s ∈ S, s ∉ coinBitsAt (baseParameter seed baseBits) a.2.2.1) ∧
        restrictOn S bits ∈ traceTuples π (basePublicKey π seed baseBits) p.2.2 S := by
  obtain ⟨t, ht, q, hq, k, hk, hdisj, hvalue⟩ := ha
  rw [publicKey_updateOn] at ht
  rw [parameter_updateOn] at hdisj
  have hrange : PositionInRange q := by
    unfold inputPositions at hq
    split at hq
    · exact (Finset.mem_filter.1 hq).2
    · exact absurd hq (Finset.notMem_empty _)
  have htf : t ∈ (verifierTrace π (basePublicKey π seed baseBits) p.2.2).toFinset :=
    List.mem_toFinset.2 ht
  refine ⟨positionSlots q, Finset.mem_biUnion.2 ⟨t, htf, Finset.mem_image_of_mem _ hq⟩,
    fun s hs hlabel ↦ Finset.disjoint_left.1 hdisj hs hlabel, ?_⟩
  refine Finset.mem_biUnion.2 ⟨t, htf, Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨hq, rfl⟩,
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, ?_⟩⟩⟩
  rw [← hvalue, valueAt_coinSeeded_eq_ofBits seed _ hrange]
  funext s
  obtain ⟨j, hj⟩ := (mem_positionSlots q s.1).1 s.2
  have hex : ∃ j, positionSlot q j = s.1 := ⟨j, hj⟩
  have hchoose : Classical.choose hex = j :=
    positionSlot_injective hrange ((Classical.choose_spec hex).trans hj.symm)
  have hbit : coinBit (toCoins (updateOn (bitsOf base) bits baseBits)) (positionSlot q j) =
      bits s.1 := by
    rw [coinBit_toCoins, hj]
    refine updateOn_apply_of_notMem _ _ _ fun hbase ↦ ?_
    exact Finset.disjoint_left.1 hdisj s.2 (bitsOf_base_subset_cellsLabel _ _ hbase)
  simp only [tupleOf, hex, ↓reduceDIte, hchoose, getLsbD_ofBits _ j.1 j.2, Fin.eta, hbit,
    bitOf_decide, restrictOn]

variable (A : SchemeAdversary)

open scoped Classical in
/-- **The masses of `H` at a fixed assignment of the base, summed over the bits**: at most the
trace rate per assignment of the bits, when every trace count is at most `M`. -/
theorem sum_hiddenTraceMass_updateOn_le (M : ℕ)
    (hM : ∀ pk o, traceCount π pk o ≤ M) (baseBits : (s : bitsOf base) → ZMod 2) :
    ∑ bits : BitSlot → ZMod 2,
        hiddenTraceMass π seed A (toCoins (updateOn (bitsOf base) bits baseBits)) ≤
      traceRate M * Fintype.card (BitSlot → ZMod 2) := by
  have h := sum_finalMass_adaptive_le_tuple (Slot := BitSlot) (Value := fun _ ↦ ZMod 2)
    (purifiedHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits) ())
    .instruments (fun s ↦ coinBitsAt (baseParameter seed baseBits) s.2.1)
    (outcomeGameAt π seed A baseBits) (fun _ ↦ purifiedInit)
    (fun _ ↦ posSemidef_init_purified)
    (finalLazilySampled_purified_outcomeBitsAt _ π seed A baseBits _)
    (fun bits p ↦ hiddenTraceSet π seed (toCoins (updateOn (bitsOf base) bits baseBits)) p)
    (fun p _ ↦ traceSources π (basePublicKey π seed baseBits) p.2.2)
    (fun p _ S _ ↦ traceTuples π (basePublicKey π seed baseBits) p.2.2 S)
    (fun _ _ _ _ _ ↦ rfl)
    (fun bits p a ha ↦ exists_traceSource π seed baseBits bits p a ha)
    (traceRate M)
    (fun p _ _ ↦ (sum_card_traceTuples_le π _ _).trans
      (mul_le_mul' (by exact_mod_cast hM _ _) le_rfl))
  unfold outcomeGameAt at h
  unfold hiddenTraceMass
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' le_rfl ofReal_trace_init_purified_le_one).trans_eq (mul_one _))

open scoped Classical in
/-- **The masses of `H` summed over the coins**: at most the trace rate per coin assignment,
when every trace count is at most `M`. -/
theorem sum_hiddenTraceMass_le (M : ℕ) (hM : ∀ pk o, traceCount π pk o ≤ M) :
    ∑ coins, hiddenTraceMass π seed A coins ≤ traceRate M * Fintype.card Coins := by
  rw [Fintype.card_congr coinsBitsEquiv, ← Fintype.sum_equiv coinsBitsEquiv.symm
    (fun bits ↦ hiddenTraceMass π seed A (toCoins bits)) _ fun _ ↦ rfl]
  exact sum_le_of_sum_updateOn_le (bitsOf base) _ _ fun baseBits ↦
    sum_hiddenTraceMass_updateOn_le π seed A M hM baseBits

/-- The trace rate at `2^27` is at most `2^-117`. -/
theorem traceRate_two_pow_le : traceRate (2 ^ 27) ≤ ((2 : ℝ≥0∞) ^ 117)⁻¹ := by
  unfold traceRate
  rw [digestBits_eq]
  rw [show (144 : ℕ) = 27 + 117 by norm_num, pow_add, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp),
    one_mul]

open scoped Classical in
/-- **The masses of `H` summed over the coins are at most `2^-117` per coin assignment.** -/
theorem sum_hiddenTraceMass_le_numeric :
    ∑ coins, hiddenTraceMass π seed A coins ≤ ((2 : ℝ≥0∞) ^ 117)⁻¹ * Fintype.card Coins :=
  (sum_hiddenTraceMass_le π seed A (2 ^ 27) (traceCount_lt π)).trans
    (mul_le_mul' traceRate_two_pow_le le_rfl)

end bound

end leanSphincs.Quantum
