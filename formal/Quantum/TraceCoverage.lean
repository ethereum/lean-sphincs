module

public import Quantum.IdealSplit

@[expose] public section

/-!
# The verifier's trace outside `H`: its honest inputs are public

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The win outside `H` is classified at `f`, the coin
table at the honest inputs and the final databases elsewhere; `f` agrees with what the verifier
saw at an honest input whose cells are programmed. This file proves that the verifier's trace
reaches no other honest input outside `H`:

* **an input carries the digest of its head block** (`inputBit_drop`,
  `digestAt_eq_headDigest`): from the byte offset of payload digest `i`, the input's
  `digestBits` bits are those of the head block;
* **the candidate positions** (`firstPayload_mem_payloadPositions`,
  `secondPayload_mem_payloadPositions`, `inputPositions_tweakableHashInput`): the first and
  second payload positions of a domain are among the candidate positions of its inputs;
* **a pool input that is not public on the verifier's trace is in `H`**
  (`hiddenTrace_of_not_publicInput`), at a table of the ideal public cells of a transcript and
  under the non-head condition (`GoodNonHeads`): it carries a position in range that is not
  computable (`not_known_firstPayload_or_secondPayload`, the key message of a trial), whose
  digest slots lie outside the bit label (`disjoint_positionSlots_coinBitsAt`,
  `Quantum/BitSoundness.lean`), at the offset of its payload digest. So outside `H` every cell
  of the ideal records of a pool input of the trace is hardwired
  (`cells_programmed_of_not_hiddenTrace`);
* **the final states of the game are ideal public states**: the final states of a program whose
  calls are within an invariant lie in its postcondition
  (`querySupportedOn_run_branch_of_callsWithin`), and the outcome of the ideal game ends at an
  ideal public state (`callsWithin_purified_hardwiredGameOutcome`), so the mass of a win outside
  `H` is its mass there (`winFreeMass_eq_public`), where every pool input of the verifier's
  trace is programmed (`cells_programmed_of_mem_winFreeSet`).

**Status.** The honest inputs of the trace outside `H`; that the union view then agrees with the
coin table on them, and the classification of `win ∧ ¬H`, are later parts. No security theorem
is proved here.
-/

open Matrix Finset
open leanSphincs.Keccak (padFirst)
open scoped Kronecker ENNReal

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

/-! ## The final states within a postcondition -/

section generic

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {charged : spec.Port → Prop} {Inv : Set R.D}

/-- **The final states of a program whose calls are within an invariant lie in its
postcondition**: run from a state supported on the precondition, the final state at the leaf
`⟨u, y⟩` is supported on the postcondition at `y`. -/
theorem querySupportedOn_run_branch_of_callsWithin {S : Set R.D} {T : ∀ u, W u → Set R.D}
    {A : QReg} {x : QuantumComp L spec W A} (h : CallsWithin R charged Inv S x T)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) S ρ)
    (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × R.D ↦ m.2) (T p.1 p.2) ((R.run I x).branch p ρ) := by
  induction h with
  | pure S y T hT =>
    rw [run_pure]
    by_cases hp : p = ⟨_, y⟩
    · subst hp
      rw [DSubInstrument.branch_ret_self, LinearMap.id_apply]
      exact hρ.mono hT
    · rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
      exact querySupportedOn_zero _ _
  | primBind S o k T _ ih =>
    rw [run_primBind, DSubInstrument.branch_bind_apply]
    exact querySupportedOn_tsum fun b ↦
      ih b (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
  | queryBind S S' port E ℓ k T hS hstep _ ih =>
    rw [run_queryBind, DSubInstrument.branch_bind_apply]
    exact querySupportedOn_tsum fun r ↦
      ih r (querySupportedOn_queryStep_of_step R S S' port hstep E ℓ r hρ)

end generic

/-! ## The digests an input carries -/

/-- Bit `j` of an input from byte `k` is bit `8 k + j` of the input. -/
theorem inputBit_drop (bytes : List UInt8) (k j : ℕ) :
    inputBit (bytes.drop k) j = inputBit bytes (8 * k + j) := by
  unfold inputBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show k + j / 8 = (8 * k + j) / 8 by omega, show j % 8 = (8 * k + j) % 8 by omega]

variable [Params]

/-- **An input carries payload digest `i` of its head block** at the byte offset of the digest,
when the input reaches past it. -/
theorem digestAt_eq_headDigest (t : HashInput) {i : ℕ} (hi : i < 5)
    (hlen : payloadOffset i + hashBytes ≤ t.length) :
    digestAt t (payloadOffset i) = headDigest (headBlock t) i hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk' : k < 8 * hashBytes := hk
  rw [getLsbD_headDigest _ hi k hk, digestAt, getLsbD_ofBits _ k hk]
  dsimp only
  rw [inputBit_drop, headBlock_apply _ _ (by dsimp only; omega)]

/-! ## The candidate positions -/

/-- The first payload position of a domain is one of its payload positions. -/
theorem firstPayload_mem_payloadPositions (domain : HashDomain) :
    firstPayload domain ∈ payloadPositions domain := by
  cases domain with
  | node lay tree level nodeIdx =>
    simp only [firstPayload, payloadPositions]
    split_ifs <;> simp
  | leaf => exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  | forsRoots => exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  | forsNode => simp [firstPayload, payloadPositions]
  | _ => simp [firstPayload, payloadPositions]

/-- The second payload position of a domain is one of its payload positions. -/
theorem secondPayload_mem_payloadPositions (domain : HashDomain) :
    secondPayload domain ∈ payloadPositions domain := by
  cases domain with
  | node lay tree level nodeIdx =>
    simp only [secondPayload, payloadPositions]
    split_ifs <;> simp
  | forsNode => simp [secondPayload, payloadPositions]
  | _ => exact firstPayload_mem_payloadPositions _

open scoped Classical in
/-- The candidate positions of a tweakable hash input of a domain in range are its payload
positions in range. -/
theorem inputPositions_tweakableHashInput (parameter : PublicParameter) {domain : HashDomain}
    (hrange : domain.InRange) (payload : HashInput) :
    inputPositions (tweakableHashInput parameter domain payload) =
      (payloadPositions domain).filter PositionInRange := by
  unfold inputPositions
  rw [slotFields_tweakableHashInput, domainOfFields_hashDomainFields domain hrange]

/-! ## A pool input on the trace that is not public is in `H` -/

section coins

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **A position in range not computable, carried by the input at a payload offset, gives
`H`**, at a table of the ideal public cells under the non-head condition. -/
theorem hiddenTrace_of_carries (hgood : GoodNonHeads π coins)
    (log : SigningLog Message SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {o : OutcomeValue}
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey o)
    {q : ValuePosition} (hq : q ∈ inputPositions t) (hrange : PositionInRange q)
    (hknown : ¬ Known (disclosedLog (coinSeeded 0 coins) log) q) {i : ℕ} (hi : i < 5)
    (hlen : payloadOffset i + hashBytes ≤ t.length)
    (hdigest : headDigest (headBlock t) i hi = (coinSeeded 0 coins).valueAt q) :
    HiddenTrace π seed coins (coinBitsAt (coinSeeded seed coins).parameter W) o := by
  refine ⟨t, ht, q, hq, payloadOffset i, by rw [hashBytes_eq] at hlen; omega, ?_, ?_⟩
  · rw [parameter_coinSeeded_seed coins seed 0]
    exact disjoint_positionSlots_coinBitsAt π coins hgood log hW hrange hknown
  · rw [digestAt_eq_headDigest t hi hlen, hdigest, valueAt_coinSeeded_eq_ofBits seed coins hrange,
      valueAt_coinSeeded_eq_ofBits 0 coins hrange]

open scoped Classical in
/-- **A pool input on the verifier's trace that is not public is in `H`**, at a table of the
ideal public cells of a transcript under the non-head condition: the input carries, at the
offset of its first or second payload digest, the value of a candidate position in range that
is not computable, whose digest slots lie outside the bit label. -/
theorem hiddenTrace_of_not_publicInput (hgood : GoodNonHeads π coins)
    (log : SigningLog Message SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {o : OutcomeValue}
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey o)
    (hin : t ∈ honestPool (coinSeeded 0 coins))
    (hnot : ¬ (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) t) :
    HiddenTrace π seed coins (coinBitsAt (coinSeeded seed coins).parameter W) o := by
  have h18 := hashBytes_eq
  rcases SeededHashes.poolInput_of_mem_honestPool (coinSeeded 0 coins) hin with
    ⟨domain, hs, rfl⟩ | ⟨lay, tree, leaf, counter, htree, hkept, hcounter, rfl⟩
  · have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
      subst h
      exact hs
    have hpayload : ¬ PayloadIn (Known (disclosedLog (coinSeeded 0 coins) log)) (.hash domain) :=
      fun h ↦ hnot (Or.inl ⟨.hash domain, ⟨hs, h⟩, by
        simp only [SeededHashes.honestInput, ite_eq_left hs]⟩)
    have hrange := SeededHashes.inRange_of_inTable hs
    have hlength : (slotInput (coinSeeded 0 coins).parameter (coinSeeded 0 coins).valueAt
        (.hash domain)).length = hashBytes + 22 + payloadLength domain := by
      rw [slotInput, length_tweakableHashInput, length_slotPayloadFrom _ hd]
    have hpositions := inputPositions_tweakableHashInput (coinSeeded 0 coins).parameter hrange
      (slotPayloadFrom (coinSeeded 0 coins).valueAt (.hash domain))
    rcases not_known_firstPayload_or_secondPayload (coinSeeded 0 coins) log hs hpayload with
      hfirst | ⟨hbinary, hsecond⟩
    · refine hiddenTrace_of_carries π seed coins hgood log hW ht ?_ (firstPayload_inRange hs)
        hfirst (i := 0) (by omega) ?_ (headDigest_slotInput_zero _ _ hd)
      · rw [slotInput, hpositions, Finset.mem_filter]
        exact ⟨firstPayload_mem_payloadPositions domain, firstPayload_inRange hs⟩
      · rw [hlength, payloadOffset_eq]
        cases domain <;> simp only [payloadLength] <;>
          first | omega | (have := numChains_pos; nlinarith) |
            (have := Params.forsTrees_pos; nlinarith)
    · refine hiddenTrace_of_carries π seed coins hgood log hW ht ?_ (secondPayload_inRange hs)
        hsecond (i := 1) (by omega) ?_ (headDigest_slotInput_one _ _ hbinary)
      · rw [slotInput, hpositions, Finset.mem_filter]
        exact ⟨secondPayload_mem_payloadPositions domain, secondPayload_inRange hs⟩
      · rw [hlength, payloadOffset_eq]
        cases domain <;> simp only [Binary] at hbinary <;> simp only [payloadLength] <;> omega
  · have hknown : ¬ Known (disclosedLog (coinSeeded 0 coins) log)
        (keyMessagePosition lay tree leaf) := fun hknown ↦ hnot (Or.inr ⟨lay, tree, leaf, htree,
          hkept, mem_disclosedLog_of_known_keyMessagePosition _ log lay tree leaf hknown, counter,
          hcounter, rfl⟩)
    refine hiddenTrace_of_carries π seed coins hgood log hW ht ?_
      (keyMessagePosition_inRange lay tree leaf) hknown (i := 0) (by omega) ?_
      (SeededHashes.headDigest_trialInput _ lay tree leaf counter)
    · rw [SeededHashes.trialInput,
        inputPositions_tweakableHashInput _ (domain := .encoding lay tree leaf) trivial,
        Finset.mem_filter]
      exact ⟨firstPayload_mem_payloadPositions (.encoding lay tree leaf),
        keyMessagePosition_inRange lay tree leaf⟩
    · have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
      rw [SeededHashes.trialInput, length_tweakableHashInput, List.length_append,
        SeededHashes.length_keyMessage, h4, payloadOffset_eq]
      omega

/-- **Outside `H`, every pool input of the verifier's trace is programmed**: at a table of the
ideal public cells of a transcript under the non-head condition, every cell of its ideal
records is hardwired. -/
theorem cells_programmed_of_not_hiddenTrace (hgood : GoodNonHeads π coins)
    (log : SigningLog Message SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {o : OutcomeValue}
    (hH : ¬ HiddenTrace π seed coins (coinBitsAt (coinSeeded seed coins).parameter W) o)
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey o)
    (hin : t ∈ honestPool (coinSeeded 0 coins)) :
    ∀ port ∈ idealPorts π coins t, W.cell port.cell ≠ none := by
  have hpub : (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) t := by
    by_contra hnot
    exact hH (hiddenTrace_of_not_publicInput π seed coins hgood log hW ht hin hnot)
  exact fun port hport ↦ (hW port.cell).2 ⟨t, hin, hpub, port, hport, rfl⟩

/-! ## The final states of the ideal game -/

/-- **The outcome of the ideal game within the ideal public cells**: from the ideal public
cells of the empty transcript, every sponge or read call is made at an ideal public state, and
the outcome ends at one. -/
theorem callsWithin_purified_hardwiredGameOutcome (T : HardwiredCells RateBits CapacityBits)
    (A : SchemeAdversary) :
    CallsWithin (purifiedHardwiredRuntime RateBits CapacityBits T ()) spongeOrRead
      (idealPublicStates π seed coins) (idealPublicAt π seed coins [])
      (hardwiredGameOutcome (coinData π seed coins) A)
      (fun _ _ ↦ idealPublicStates π seed coins) := by
  let _ : ShakeTable := shakeTableOfView π
  rw [hardwiredGameOutcome, coinData_inner, coinData_publicKey]
  refine callsWithin_bind₂
    (callsWithin_purified_hardwiredChallenged π seed coins T
      (A (coinSeeded seed coins).publicKey) [] []) fun run ↦ ?_
  refine callsWithin_bind₂ (T := fun _ _ ↦ idealPublicStates π seed coins)
    (callsWithin_purified_spongeOrRead T (idealPublicStates π seed coins)
      (idealPublicStates_cells π seed coins) subset_rfl
      (callsOnly_spongeOrRead_verifyReads π _ _ _)) fun _ ↦ ?_
  exact callsWithin_pure₂ _ _ _ subset_rfl

variable (A : SchemeAdversary)

/-- **The mass of a win outside `H` is its mass at the ideal public states**: the final states
of the outcome of the ideal game at the purified runtime of the empty cells are ideal public
states (`callsWithin_purified_hardwiredGameOutcome`). -/
theorem winFreeMass_eq_public :
    winFreeMass π seed A coins =
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
        (fun p ↦ winFreeSet π seed coins p ∩ {a | a.2 ∈ idealPublicStates π 0 coins}) := by
  unfold winFreeMass finalMass
  rw [coinData_seed coins seed 0 π]
  refine tsum_congr fun p ↦ ?_
  have h := querySupportedOn_run_branch_of_callsWithin _ .instruments
    (callsWithin_purified_hardwiredGameOutcome π 0 coins
      (emptyHardwiredCells RateBits CapacityBits) A)
    (querySupportedOn_init_idealPublicAt π 0 coins (emptyHardwiredCells RateBits CapacityBits)) p
  dsimp only
  exact diagonalMass_inter_of_supportedOn _ h

/-- **At a final state of a win outside `H` at an ideal public state, every pool input of the
verifier's trace is programmed**, under the non-head condition: every cell of its ideal records
is hardwired. -/
theorem cells_programmed_of_mem_winFreeSet (hgood : GoodNonHeads π coins)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winFreeSet π seed coins p ∩ {a | a.2 ∈ idealPublicStates π 0 coins})
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey p.2.2)
    (hin : t ∈ honestPool (coinSeeded 0 coins)) :
    ∀ port ∈ idealPorts π coins t, a.2.2.1.cell port.cell ≠ none := by
  obtain ⟨⟨-, hH⟩, log, hW⟩ := ha
  exact cells_programmed_of_not_hiddenTrace π seed coins hgood log hW hH ht hin

end coins

end leanSphincs.Quantum
