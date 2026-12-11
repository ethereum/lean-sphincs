module

public import Quantum.TableSupport
public import Quantum.FixedKeysEquivalence

@[expose] public section

/-!
# The game as the table runtime at the honest log, averaged over the keys

Slice S7 of `quantum-security/qrpm-design.md` (§3.3, §3.8), part 6: the counting identity that
turns the game of `Quantum/Game.lean` at uniform keys into the hardwired game against the table
runtime at the honest log, at uniform keys.

* **Consistency as a key predicate** (`consistentWith_iff`): a key triple is consistent with a
  table (`ConsistentWith`, `Quantum/HardwiredAverage.lean`) exactly when the keys it encodes are
  consistent with the table's databases (`ConsistentKeys`, `Quantum/UnionView.lean`).
* **The honest log at consistent keys** (`honestLog_tableAt`): keys consistent with the honest
  log of a decomposed table give the same honest rounds and the same honest log, so the keys
  consistent with the honest log form a fibre: every key of the fibre has the same fibre, and
  the table's own keys lie in it (`consistentWith_honestLog_self`).
* **The budget** (`isChargeBound_hardwiredGame_table`): the hardwired game only programs cells of
  the honest log with their values, so it has budget `0` under `tableCharge (honestLog θ)`.
  Its sponge calls, its reads and the verifier's reads cost nothing under that charge, and the
  program calls of a disclosure batch program the three cells of honest rounds
  (`tableCharge_honestLog_batchPorts`).
* **The law at one table** (`tableLaw_eq_average`): the hardwired game against the table runtime
  at the honest log has the law of the uniform mixture, over the keys consistent with the honest
  log, of the game at those keys (`Quantum/TableSupport.lean`,
  `Quantum/FixedKeysEquivalence.lean`).
* **The counting identity** (`honestFibre`, `sum_gameLaw_eq_sum_tableLaw`,
  `sum_gameLaw_eq_sum_tableLaw_all`):
  at a fixed inner permutation and seed, the sum over the keys of the game's law equals the sum
  over the keys of the hardwired game's law against the table runtime at the honest log; the
  fibre of every key is averaged exactly once. Summed over all decomposed tables as well.

No security theorem is proved in this file.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix
open scoped Kronecker ENNReal
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Consistency as a key predicate -/

section generic

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Rate]
  [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]

/-- The three databases of a register, by projection. -/
theorem toSpongeDatabases_capacityKeyIn (register : SpongeDatabaseRegister Rate Capacity) :
    register.toSpongeDatabases.capacityKeyIn = register.1 := rfl

theorem toSpongeDatabases_capacityKeyOut (register : SpongeDatabaseRegister Rate Capacity) :
    register.toSpongeDatabases.capacityKeyOut = register.2.1 := rfl

theorem toSpongeDatabases_rateKey (register : SpongeDatabaseRegister Rate Capacity) :
    register.toSpongeDatabases.rateKey = register.2.2 := rfl

/-- An option's default read returns the default exactly when every held value is it. -/
theorem getD_eq_iff_forall {α : Type} (option : Option α) (default : α) :
    option.getD default = default ↔ ∀ value, option = some value → value = default := by
  cases option with
  | none => simp
  | some value =>
    simp only [Option.getD_some, Option.some.injEq]
    exact ⟨fun h value' hvalue ↦ hvalue ▸ h, fun h ↦ h value rfl⟩

/-- **A key triple is consistent with a table exactly when its keys are consistent with the
table's databases.** -/
theorem consistentWith_iff (table : HardwiredCells Rate Capacity)
    (triple : KeyTriple Rate Capacity) :
    ConsistentWith table triple ↔
      ConsistentKeys (SpongeKeys.equivProd.symm triple) table.toSpongeDatabases := by
  unfold ConsistentWith overwriteKeys ConsistentKeys
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only [funext_iff, getD_eq_iff_forall]
  exact Iff.rfl

open Classical in
/-- The keys are consistent with the cells of any set of rounds under them. -/
theorem consistentKeys_cellsOf (keys : SpongeKeys Rate Capacity)
    (π : Equiv.Perm (Rate × Capacity)) (rounds : Set (Rate × Capacity)) :
    ConsistentKeys keys (cellsOf keys π rounds).toSpongeDatabases := by
  refine ⟨fun block keyIn h ↦ ?_, fun rateMid keyOut h ↦ ?_, fun capacity keyRate h ↦ ?_⟩
  · change (if ∃ round ∈ rounds, round.1 = block then some (keys.capacityKeyIn block)
      else none) = some keyIn at h
    split_ifs at h with hc
    exact (Option.some.inj h).symm
  · change (if ∃ round ∈ rounds, (roundPair keys π round.1 round.2).1 = rateMid then
      some (keys.capacityKeyOut rateMid) else none) = some keyOut at h
    split_ifs at h with hc
    exact (Option.some.inj h).symm
  · change (if ∃ round ∈ rounds, roundCapacityOut keys π round = capacity then
      some (keys.rateKey capacity) else none) = some keyRate at h
    split_ifs at h with hc
    exact (Option.some.inj h).symm

end generic

namespace SufCma

open leanSphincs.Model

variable [Params]

/-! ## The honest log at consistent keys -/

/-- The rounds of a query agree for permutations agreeing along them. -/
theorem roundsOf_eq_of_agree (φ φ' : Equiv.Perm SpongeState) (t : SchemeHashSpec.Domain)
    (h : ∀ x ∈ roundsOf φ t, φ' x = φ x) : roundsOf φ' t = roundsOf φ t := by
  cases t with
  | inl input => exact (absorbInputs_eq_of_agree φ φ' 0 (blocks padFirst input) h).1
  | inr call =>
    obtain ⟨input, read⟩ := call
    exact (absorbInputs_eq_of_agree φ φ' 0 _ h).1

/-- The absorbing rounds of `Quantum/HardwiredRounds.lean` are those of
`Quantum/ComputationFraction.lean`. -/
theorem absorbRoundsFrom_eq_absorbInputs (φ : Equiv.Perm SpongeState) :
    ∀ (state : SpongeState) (blocks : List RateBits),
      absorbRoundsFrom φ state blocks = absorbInputs φ state blocks
  | _, [] => rfl
  | state, block :: rest => by
    show (state.1 + block, state.2) :: absorbRoundsFrom φ _ rest =
      (state.1 + block, state.2) :: absorbInputs φ _ rest
    rw [absorbRoundsFrom_eq_absorbInputs φ _ rest]

variable (θ : DecomposedTable) (keys' : SpongeKeys RateBits CapacityBits)

/-- **Keys consistent with the honest log give the honest rounds.** -/
theorem honestRoundSet_tableAt (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) :
    honestRoundSet (decomposedTable (tableAt θ keys')) = honestRoundSet (decomposedTable θ) := by
  ext round
  show (∃ t ∈ queries (decomposedTable (tableAt θ keys')).hashes (honestCallsOf θ.2.2),
      round ∈ roundsOf (spongePerm keys' θ.2.1) t) ↔
    ∃ t ∈ queries (decomposedTable θ).hashes (honestCallsOf θ.2.2),
      round ∈ roundsOf (spongePerm θ.1 θ.2.1) t
  rw [queries_honestCallsOf_eq_of_consistent θ keys' hcons]
  constructor
  · rintro ⟨t, ht, hround⟩
    refine ⟨t, ht, ?_⟩
    rwa [roundsOf_eq_of_agree (spongePerm θ.1 θ.2.1) (spongePerm keys' θ.2.1) t
      fun x hx ↦ spongePerm_eq_of_consistent θ keys' hcons ⟨t, ht, hx⟩] at hround
  · rintro ⟨t, ht, hround⟩
    refine ⟨t, ht, ?_⟩
    rwa [roundsOf_eq_of_agree (spongePerm θ.1 θ.2.1) (spongePerm keys' θ.2.1) t
      fun x hx ↦ spongePerm_eq_of_consistent θ keys' hcons ⟨t, ht, hx⟩]

/-- Keys consistent with the honest log agree with the table's keys at the three cells of every
honest round, and give the same round pair and capacity reached. -/
theorem keys_agree_of_consistent (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases)
    {round : SpongeState} (hround : round ∈ honestRoundSet (decomposedTable θ)) :
    keys'.capacityKeyIn round.1 = θ.1.capacityKeyIn round.1 ∧
      roundPair keys' θ.2.1 round.1 round.2 = roundPair θ.1 θ.2.1 round.1 round.2 ∧
      keys'.capacityKeyOut (roundPair θ.1 θ.2.1 round.1 round.2).1 =
        θ.1.capacityKeyOut (roundPair θ.1 θ.2.1 round.1 round.2).1 ∧
      roundCapacityOut keys' θ.2.1 round = roundCapacityOut θ.1 θ.2.1 round ∧
      keys'.rateKey (roundCapacityOut θ.1 θ.2.1 round) =
        θ.1.rateKey (roundCapacityOut θ.1 θ.2.1 round) := by
  obtain ⟨⟨hIn, hOut⟩, hRate⟩ := holdsFullRound_cellsOf (keys := θ.1) (π := θ.2.1) hround
  have h₁ : keys'.capacityKeyIn round.1 = θ.1.capacityKeyIn round.1 := (hcons.1 _ _ hIn).symm
  have h₂ : keys'.capacityKeyOut (roundPair θ.1 θ.2.1 round.1 round.2).1 =
      θ.1.capacityKeyOut (roundPair θ.1 θ.2.1 round.1 round.2).1 := (hcons.2.1 _ _ hOut).symm
  have h₃ : keys'.rateKey (roundCapacityOut θ.1 θ.2.1 round) =
      θ.1.rateKey (roundCapacityOut θ.1 θ.2.1 round) := (hcons.2.2 _ _ hRate).symm
  have hpair : roundPair keys' θ.2.1 round.1 round.2 = roundPair θ.1 θ.2.1 round.1 round.2 := by
    unfold roundPair
    rw [h₁]
  refine ⟨h₁, hpair, h₂, ?_, h₃⟩
  unfold roundCapacityOut
  rw [hpair, h₂]

open Classical in
/-- **The cells of the honest rounds under consistent keys are the honest log.** -/
theorem cellsOf_eq_of_consistent (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) :
    cellsOf keys' θ.2.1 (honestRoundSet (decomposedTable θ)) =
      cellsOf θ.1 θ.2.1 (honestRoundSet (decomposedTable θ)) := by
  unfold cellsOf
  refine Prod.ext (funext fun rate ↦ ?_) (Prod.ext (funext fun rateMid ↦ ?_)
    (funext fun capacity ↦ ?_))
  · dsimp only
    split_ifs with h₁
    · obtain ⟨round, hround, rfl⟩ := h₁
      rw [(keys_agree_of_consistent θ keys' hcons hround).1]
    · rfl
  · dsimp only
    split_ifs <;> rename_i h₁ h₂
    · obtain ⟨round, hround, rfl⟩ := h₁
      rw [(keys_agree_of_consistent θ keys' hcons hround).2.1,
        (keys_agree_of_consistent θ keys' hcons hround).2.2.1]
    · obtain ⟨round, hround, hrate⟩ := h₁
      rw [(keys_agree_of_consistent θ keys' hcons hround).2.1] at hrate
      exact absurd ⟨round, hround, hrate⟩ h₂
    · obtain ⟨round, hround, hrate⟩ := h₂
      rw [← (keys_agree_of_consistent θ keys' hcons hround).2.1] at hrate
      exact absurd ⟨round, hround, hrate⟩ h₁
    · rfl
  · dsimp only
    split_ifs <;> rename_i h₁ h₂
    · obtain ⟨round, hround, rfl⟩ := h₁
      rw [(keys_agree_of_consistent θ keys' hcons hround).2.2.2.1,
        (keys_agree_of_consistent θ keys' hcons hround).2.2.2.2]
    · obtain ⟨round, hround, hcap⟩ := h₁
      rw [(keys_agree_of_consistent θ keys' hcons hround).2.2.2.1] at hcap
      exact absurd ⟨round, hround, hcap⟩ h₂
    · obtain ⟨round, hround, hcap⟩ := h₂
      rw [← (keys_agree_of_consistent θ keys' hcons hround).2.2.2.1] at hcap
      exact absurd ⟨round, hround, hcap⟩ h₁
    · rfl

/-- **Keys consistent with the honest log have the same honest log.** -/
theorem honestLog_tableAt (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) :
    honestLog (tableAt θ keys') = honestLog θ := by
  unfold honestLog
  rw [honestRoundSet_tableAt θ keys' hcons]
  simp only [tableAt]
  exact cellsOf_eq_of_consistent θ keys' hcons

/-- The table's keys are consistent with its honest log. -/
theorem consistentKeys_honestLog : ConsistentKeys θ.1 (honestLog θ).toSpongeDatabases :=
  consistentKeys_cellsOf θ.1 θ.2.1 _

/-- The table's key triple is consistent with its honest log. -/
theorem consistentWith_honestLog_self :
    ConsistentWith (honestLog θ) (SpongeKeys.equivProd θ.1) := by
  rw [consistentWith_iff, Equiv.symm_apply_apply]
  exact consistentKeys_honestLog θ

/-- **The fibre of a consistent triple is the fibre**: the triples consistent with the honest
log at consistent keys are the triples consistent with the honest log. -/
theorem filter_consistentWith_tableAt {triple : KeyTriple RateBits CapacityBits}
    (hcons : ConsistentWith (honestLog θ) triple) :
    Finset.univ.filter
        (ConsistentWith (honestLog (tableAt θ (SpongeKeys.equivProd.symm triple)))) =
      Finset.univ.filter (ConsistentWith (honestLog θ)) := by
  rw [honestLog_tableAt θ _ ((consistentWith_iff _ _).mp hcons)]

/-! ## The budget of the hardwired game under the honest log's charge -/

/-- The rounds of a batch input are honest rounds. -/
theorem mem_honestRoundSet_of_mem_batchInputs (L : HonestTable) {D D' : Set ValuePosition}
    {input : HashInput} (hin : input ∈ (honestSeeded L).batchInputs D D') {round : SpongeState}
    (hround : round ∈ absorbRounds L.view (blocks padFirst input)) :
    round ∈ honestRoundSet L := by
  have hpool : input ∈ honestPool (honestSeeded L) := batchInputs_subset_honestPool _ D D' hin
  rw [honestPool_honestSeeded, honestPool, List.mem_filterMap] at hpool
  obtain ⟨t, ht, hinput⟩ := hpool
  refine ⟨t, ht, ?_⟩
  cases t with
  | inl input' =>
    obtain rfl : input' = input := Option.some.inj hinput
    rw [roundsOf_inl]
    rwa [absorbRounds, absorbRoundsFrom_eq_absorbInputs] at hround
  | inr call => exact absurd hinput (by simp [keccakInputOf])

/-- **The program calls of a disclosure batch program cells of the honest log with their
values**: they cost nothing under `tableCharge (honestLog θ)`. -/
theorem tableCharge_honestLog_batchPorts (log : SigningLog Message SigningAnswer)
    (message : Message) (answer : SigningAnswer) :
    ∀ port ∈ batchPorts θ log message answer,
      tableCharge (honestLog θ) (Memory := Unit) (.inr port) = 0 := by
  intro port hport
  rw [batchPorts, batchPortsOf, List.mem_flatMap] at hport
  obtain ⟨input, hin, hport⟩ := hport
  rw [inputPorts, List.mem_flatMap] at hport
  obtain ⟨round, hround, hport⟩ := hport
  have hmem : round ∈ honestRoundSet (decomposedTable θ) :=
    mem_honestRoundSet_of_mem_batchInputs (decomposedTable θ) hin hround
  obtain ⟨⟨hIn, hOut⟩, hRate⟩ := holdsFullRound_cellsOf (keys := θ.1) (π := θ.2.1) hmem
  rw [toSpongeDatabases_capacityKeyIn] at hIn
  rw [toSpongeDatabases_capacityKeyOut] at hOut
  rw [toSpongeDatabases_rateKey] at hRate
  simp only [roundPorts, List.mem_cons, List.not_mem_nil, or_false] at hport
  rcases hport with rfl | rfl | rfl
  · simp only [tableCharge]
    rw [honestLog, hIn, ite_eq_left rfl]
  · simp only [tableCharge]
    rw [honestLog, hOut, ite_eq_left rfl]
  · simp only [tableCharge]
    unfold roundCapacityOut
    rw [honestLog, hRate, ite_eq_left rfl]

/-- Program calls of ports charged nothing are within the budget `0`. -/
theorem isChargeBound_programCalls_zero {B : QReg} (charge : HardwiredSpec.Port → ℕ) :
    ∀ ports : List (ProgramPort RateBits CapacityBits),
      (∀ port ∈ ports, charge (.inr port) = 0) →
        IFreeM.IsChargeBound (programCalls (B := B) ports) (portCharge charge) 0
  | [], _ => IFreeM.isChargeBound_pure _ _
  | port :: rest, h => by
    rw [programCalls]
    exact FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
      ((isChargeBound_programCall charge port).mono (h port List.mem_cons_self).le)
      fun _ ↦ isChargeBound_programCalls_zero charge rest
        fun port' hport' ↦ h port' (List.mem_cons_of_mem _ hport')

/-- The honest log's charge is at most the classical charge. -/
theorem portCharge_tableCharge_le (table : ReadLog) (A : QReg)
    (c : QuantumComp.Cmd LocalSig.instruments HardwiredSpec A) :
    portCharge (tableCharge table (Memory := Unit)) A c ≤ portCharge classicalCharge A c := by
  rcases c with o | ⟨(port | port) | port, E, ℓ⟩
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases port <;> simp [portCharge, tableCharge, classicalCharge, hardwiredIsClassical] <;>
      split_ifs <;> omega

/-- **The signer's reads cost nothing under the honest log's charge.** -/
theorem isChargeBound_digestReads_table {B : QReg} (message : Message) :
    IFreeM.IsChargeBound (digestReads (B := B) (tableData θ) message)
      (portCharge (tableCharge (honestLog θ) (Memory := Unit))) 0 :=
  isChargeBound_map _ _
    (isChargeBound_readEval_zero θ.2.1 (tableCharge (honestLog θ)) (fun _ ↦ rfl) true _ _)

/-- **A signing answer costs nothing under the honest log's charge**: the signer reads, and the
batch programs cells of the honest log with their values. -/
theorem isChargeBound_hardwiredSigningAnswer_table (lr : LoggedRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    IFreeM.IsChargeBound (hardwiredSigningAnswer (tableData θ) lr E ℓ)
      (portCharge (tableCharge (honestLog θ) (Memory := Unit))) 0 := by
  rw [hardwiredSigningAnswer, QComp.act_bind]
  refine (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (isChargeBound_digestReads_table θ lr.2)
    fun digest ↦ ?_
  exact FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    (isChargeBound_programCalls_zero _ _ (tableCharge_honestLog_batchPorts θ lr.1 lr.2 _))
    fun _ ↦ IFreeM.isChargeBound_pure _ _

/-- **The challenged adversary costs nothing under the honest log's charge.** -/
theorem isChargeBound_hardwiredChallenged_table {A B : QReg} {α : Type}
    (x : QComp LoggedSpec A B α) :
    IFreeM.IsChargeBound (hardwiredChallenged (tableData θ) x)
      (portCharge (tableCharge (honestLog θ) (Memory := Unit))) 0 := by
  refine IFreeM.IsChargeBound.substitute (hardwiredChallenge (tableData θ)) (c := fun _ _ ↦ 0)
    (fun A c ↦ ?_) (isChargeBound_of_charge_eq_zero (fun _ _ ↦ rfl) x)
  rcases c with o | ⟨p | lr, E, ℓ⟩
  · exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  · exact isChargeBound_of_le (portCharge_tableCharge_le (honestLog θ))
      (isChargeBound_hardwiredPermutationCall_classical θ.2.1 p E ℓ)
  · exact IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_hardwiredSigningAnswer_table θ lr E ℓ) fun _ _ ↦
        IFreeM.isChargeBound_pure _ _

/-- **The hardwired game costs nothing under the honest log's charge**: it only programs cells
of the honest log with their values. -/
theorem isChargeBound_hardwiredGame_table (A : SchemeAdversary) :
    IFreeM.IsChargeBound (hardwiredGame (tableData θ) A)
      (portCharge (tableCharge (honestLog θ) (Memory := Unit))) 0 := by
  let _ : ShakeTable := (decomposedTable θ).shakeTable
  rw [hardwiredGame]
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    (isChargeBound_hardwiredChallenged_table θ _) fun run ↦ ?_
  exact FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    (isChargeBound_readEval_zero θ.2.1 (tableCharge (honestLog θ)) (fun _ ↦ rfl) true _ _)
    fun _ ↦ IFreeM.isChargeBound_pure _ _

/-! ## The laws -/

/-- **The law of the game at a decomposed table**: the game of `Quantum/Game.lean` at the
table's seed against the permutation runtime of the table's permutation, the verdict observed.
-/
noncomputable def gameLaw (θ : DecomposedTable) (A : SchemeAdversary) :
    MeasureTheory.Measure Bool :=
  (permutationRuntime (spongePerm θ.1 θ.2.1)).evalDistMap .instruments
    (game (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv θ.2.2 A)
    (SubState.basis ()) (fun p ↦ p.2.2)

/-- **The law of the hardwired game at a decomposed table** against the table runtime at the
honest log, the verdict observed. -/
noncomputable def tableLaw (θ : DecomposedTable) (A : SchemeAdversary) :
    MeasureTheory.Measure Bool :=
  (tableRuntime RateBits CapacityBits (honestLog θ) ()).evalDistMap .instruments
    (hardwiredGame (tableData θ) A) (SubState.basis ()) (fun p ↦ p.2.2)

/-- **The fibre of a decomposed table**: the key triples consistent with its honest log. The
definition is irreducible: unfolding membership in it would enumerate the key triples. -/
@[irreducible] noncomputable def honestFibre (θ : DecomposedTable) :
    Finset (KeyTriple RateBits CapacityBits) :=
  Finset.univ.filter (ConsistentWith (honestLog θ))

theorem honestFibre_eq (θ : DecomposedTable) :
    honestFibre θ = Finset.univ.filter (ConsistentWith (honestLog θ)) := by
  unfold honestFibre
  rfl

/-- Membership in the fibre is consistency with the honest log. -/
theorem mem_honestFibre (θ : DecomposedTable) (triple : KeyTriple RateBits CapacityBits) :
    triple ∈ honestFibre θ ↔ ConsistentWith (honestLog θ) triple := by
  rw [honestFibre_eq, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp, h⟩⟩

/-- **The hardwired game against the table runtime at the honest log is the uniform mixture of
the game over the keys consistent with the honest log.** -/
theorem tableLaw_eq_average (A : SchemeAdversary) :
    tableLaw θ A = ∑ triple ∈ Finset.univ.filter (ConsistentWith (honestLog θ)),
      ((Finset.univ.filter (ConsistentWith (honestLog θ))).card : ℝ≥0∞)⁻¹ •
        gameLaw (tableAt θ (SpongeKeys.equivProd.symm triple)) A := by
  rw [tableLaw, evalDistMap_tableRuntime_eq_average_consistent (honestLog θ) () .instruments
    (isChargeBound_hardwiredGame_table θ A)]
  rw [← honestFibre_eq]
  refine Finset.sum_congr rfl fun triple htriple ↦ ?_
  rw [evalDistMap_hardwiredGame_eq_game θ _
    ((consistentWith_iff _ _).mp ((mem_honestFibre θ triple).mp htriple)) A]
  rfl

/-! ## The counting identity -/

/-- **The fibre at consistent keys is the fibre.** -/
theorem honestFibre_tableAt (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) :
    honestFibre (tableAt θ keys') = honestFibre θ := by
  rw [honestFibre_eq, honestFibre_eq, honestLog_tableAt θ keys' hcons]

/-- **The law of the hardwired game at the honest log, over the fibre.** -/
theorem tableLaw_eq_average_honestFibre (A : SchemeAdversary) :
    tableLaw θ A = ∑ triple ∈ honestFibre θ, ((honestFibre θ).card : ℝ≥0∞)⁻¹ •
      gameLaw (tableAt θ (SpongeKeys.equivProd.symm triple)) A := by
  rw [honestFibre_eq]
  exact tableLaw_eq_average θ A

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-- A triple lies in the fibre of its table. -/
theorem mem_honestFibre_self (triple : KeyTriple RateBits CapacityBits) :
    triple ∈ honestFibre (SpongeKeys.equivProd.symm triple, π, seed) := by
  rw [mem_honestFibre]
  have h := consistentWith_honestLog_self (SpongeKeys.equivProd.symm triple, π, seed)
  rwa [Equiv.apply_symm_apply] at h

/-- **The fibre of a member is the fibre.** -/
theorem honestFibre_eq_of_mem {triple triple' : KeyTriple RateBits CapacityBits}
    (h : triple' ∈ honestFibre (SpongeKeys.equivProd.symm triple, π, seed)) :
    honestFibre (SpongeKeys.equivProd.symm triple', π, seed) =
      honestFibre (SpongeKeys.equivProd.symm triple, π, seed) :=
  honestFibre_tableAt (SpongeKeys.equivProd.symm triple, π, seed) _
    ((consistentWith_iff _ _).mp ((mem_honestFibre _ _).mp h))

/-- Membership in fibres is symmetric. -/
theorem mem_honestFibre_comm (triple triple' : KeyTriple RateBits CapacityBits) :
    triple' ∈ honestFibre (SpongeKeys.equivProd.symm triple, π, seed) ↔
      triple ∈ honestFibre (SpongeKeys.equivProd.symm triple', π, seed) :=
  ⟨fun h ↦ (honestFibre_eq_of_mem π seed h).symm ▸ mem_honestFibre_self π seed triple,
    fun h ↦ (honestFibre_eq_of_mem π seed h).symm ▸ mem_honestFibre_self π seed triple'⟩

/-- **The counting identity at a fixed inner permutation and seed**: summed over the keys, the
game's law equals the hardwired game's law against the table runtime at the honest log. Every
key's fibre (the keys consistent with its honest log) is the fibre of each of its members, so
the uniform averages over the fibres sum to the sum over the keys. -/
theorem sum_gameLaw_eq_sum_tableLaw (A : SchemeAdversary) :
    ∑ triple : KeyTriple RateBits CapacityBits,
        gameLaw (SpongeKeys.equivProd.symm triple, π, seed) A =
      ∑ triple : KeyTriple RateBits CapacityBits,
        tableLaw (SpongeKeys.equivProd.symm triple, π, seed) A := by
  symm
  calc ∑ triple : KeyTriple RateBits CapacityBits,
        tableLaw (SpongeKeys.equivProd.symm triple, π, seed) A
      = ∑ triple : KeyTriple RateBits CapacityBits,
          ∑ triple' ∈ honestFibre (SpongeKeys.equivProd.symm triple, π, seed),
            ((honestFibre (SpongeKeys.equivProd.symm triple, π, seed)).card : ℝ≥0∞)⁻¹ •
              gameLaw (SpongeKeys.equivProd.symm triple', π, seed) A :=
        Fintype.sum_congr _ _ fun triple ↦ tableLaw_eq_average_honestFibre _ A
    _ = ∑ triple' : KeyTriple RateBits CapacityBits,
          ∑ triple ∈ honestFibre (SpongeKeys.equivProd.symm triple', π, seed),
            ((honestFibre (SpongeKeys.equivProd.symm triple, π, seed)).card : ℝ≥0∞)⁻¹ •
              gameLaw (SpongeKeys.equivProd.symm triple', π, seed) A :=
        Finset.sum_comm' fun triple triple' ↦ by
          simp only [Finset.mem_univ, true_and, and_true]
          exact mem_honestFibre_comm π seed triple triple'
    _ = ∑ triple' : KeyTriple RateBits CapacityBits,
          ∑ _triple ∈ honestFibre (SpongeKeys.equivProd.symm triple', π, seed),
            ((honestFibre (SpongeKeys.equivProd.symm triple', π, seed)).card : ℝ≥0∞)⁻¹ •
              gameLaw (SpongeKeys.equivProd.symm triple', π, seed) A :=
        Fintype.sum_congr _ _ fun triple' ↦ Finset.sum_congr rfl fun triple htriple ↦ by
          rw [honestFibre_eq_of_mem π seed htriple]
    _ = ∑ triple' : KeyTriple RateBits CapacityBits,
          gameLaw (SpongeKeys.equivProd.symm triple', π, seed) A :=
        Fintype.sum_congr _ _ fun triple' ↦ by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr
              (Finset.card_pos.mpr ⟨triple', mem_honestFibre_self π seed triple'⟩).ne')
              (ENNReal.natCast_ne_top _), one_smul]

/-- **The counting identity over all decomposed tables.** -/
theorem sum_gameLaw_eq_sum_tableLaw_all (A : SchemeAdversary) :
    ∑ θ : DecomposedTable, gameLaw θ A = ∑ θ : DecomposedTable, tableLaw θ A := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun tail ↦ ?_
  obtain ⟨π, seed⟩ := tail
  rw [Fintype.sum_equiv SpongeKeys.equivProd _
    (fun triple ↦ gameLaw (SpongeKeys.equivProd.symm triple, π, seed) A)
    (fun keys ↦ by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_equiv SpongeKeys.equivProd _
    (fun triple ↦ tableLaw (SpongeKeys.equivProd.symm triple, π, seed) A)
    (fun keys ↦ by rw [Equiv.symm_apply_apply])]
  exact sum_gameLaw_eq_sum_tableLaw π seed A

end SufCma

end leanSphincs.Quantum
