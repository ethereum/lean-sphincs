module

public import Proof.V2.Front.RowHitOnly

@[expose] public section

/-!
# The encoding row

An encoding query (`classifyHash v s y = .encoding ℓ x`) is a WOTS+C encoding input of key `ℓ` whose payload is not
one of the key's honest trials: either a payload other than the key's message with a counter, or a counter past the
first one whose answer decodes. The sample answers it from the outside table (`Sample.answerFn_encodingInput`), and
nothing the posterior conditions on reads that cell: the prepared counter searches and the signer's encodings stop
at their first success (`SearchFree`), the history's hash queries are elsewhere and the signer's scans digest
elsewhere (`OutsideUnseen`). So the answer is uniform under the posterior (`post_map_le_of_unseen`), and the row's
rates are the counts of the decoding digests of the bad and marking words (P1A L3.5, L3.5′):

- `δ = (x − w)^+ = 0` forces `w = x` (two codewords are an antichain): one digest, `ν`;
- a unit `δ = e_i` makes `w` a unit neighbour of `x` at `i` (`unitDeficit` is `UnitNeighborAt` on codewords):
  `unitCount x i` digests, and at `D_ℓ = e_i` the bad words number at most `1 + (v − 1) = 36`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Completeness

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## First successes read up to the success -/

/-- A first-success search reads its trials only up to its first success: two trial functions that agree on every
trial whose predecessors all fail under the first give the same result. -/
theorem firstSome_congr_of_reads {β : Type} (g g' : ℕ → Option β) :
    ∀ (n t : ℕ), (∀ k, t ≤ k → k < t + n → (∀ j, t ≤ j → j < k → g j = none) → g k = g' k) →
      firstSome g n t = firstSome g' n t
  | 0, _, _ => rfl
  | n + 1, t, h => by
      have h0 := h t le_rfl (by omega) fun j h1 h2 => absurd h2 (by omega)
      cases hg : g t with
      | some b => simp only [firstSome, ← h0, hg]
      | none =>
          simp only [firstSome, ← h0, hg]
          refine firstSome_congr_of_reads g g' n (t + 1) fun k h1 h2 hj => h k (by omega) (by omega)
            fun j hj1 hj2 => ?_
          rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
          · exact hg
          · exact hj j hlt hj2

/-- The success of a first-success search is a trial in range that succeeds. -/
theorem firstSome_some {β : Type} (g : ℕ → Option β) :
    ∀ (n t r : ℕ) (b : β), firstSome g n t = some (r, b) → t ≤ r ∧ r < t + n ∧ g r = some b
  | 0, _, _, _, h => by cases h
  | n + 1, t, r, b, h => by
      cases hg : g t with
      | some b' =>
          simp only [firstSome, hg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨le_rfl, by omega, hg⟩
      | none =>
          simp only [firstSome, hg] at h
          obtain ⟨h1, h2, h3⟩ := firstSome_some g n (t + 1) r b h
          exact ⟨by omega, by omega, h3⟩

/-- The honest counter search is the first-success search of its decoded trials. -/
theorem firstEncoding_eq_firstSome (f : HashInput → HashOutput) (P : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (msg : HashInput) : ∀ n t,
    Prefix.firstEncoding f P lay tree leaf msg n t =
      (firstSome (fun c => TargetSum.decodeOutput (f (encodeInput P lay tree leaf msg c))) n t).map
        fun r => (BitVec.ofNat counterBits r.1, r.2)
  | 0, _ => rfl
  | n + 1, t => by
      have hev : evalWithAnswerFn f (Concrete.encode P lay tree leaf msg (BitVec.ofNat counterBits t) :
          OracleComp HashSpec (Option Encoding)) = TargetSum.decodeOutput (f (encodeInput P lay tree leaf msg t)) :=
        rfl
      cases hd : TargetSum.decodeOutput (f (encodeInput P lay tree leaf msg t)) with
      | some w => simp only [Prefix.firstEncoding, firstSome, hev, hd, Option.map_some]
      | none =>
          simp only [Prefix.firstEncoding, firstSome, hev, hd]
          exact firstEncoding_eq_firstSome f P lay tree leaf msg n (t + 1)

/-! ## The cells the counter searches read -/

/-- The decoded answer of trial `n` of key `key`'s counter search at the sample. -/
noncomputable def Sample.trial (ω : Sample) (key : Concrete.OtsKey) (n : ℕ) : Option Encoding :=
  TargetSum.decodeOutput (ω.answerFn (encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) n))

/-- `y` is none of the encoding inputs that the sample's counter searches read: at every key, the trials up to and
including the first one whose answer decodes. -/
def SearchFree (ω : Sample) (y : HashInput) : Prop :=
  ∀ (key : Concrete.OtsKey) (n : ℕ), n < encodingAttemptLimit → (∀ j < n, ω.trial key j = none) →
    encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) n ≠ y

/-- **The outside cell at `y` is unseen** by the history and by the sample's counter searches. -/
def OutsideUnseen (ω : Sample) (hist : List Entry) (y : HashInput) : Prop :=
  SearchFree ω y ∧ ∀ e ∈ hist, EntryAvoids ω y e

theorem searchFree_of_encFree {ω : Sample} {y : HashInput} (h : EncFree ω y) : SearchFree ω y :=
  fun key n _ _ => h key n

/-! ## The swap of an unseen cell -/

section Invariance

variable (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample)

/-- A swap at a cell no search reads keeps the answers of the trials the searches read. -/
theorem answerFn_swapOutside_of_read (hS : SearchFree ω y.1) (key : Concrete.OtsKey) (n : ℕ)
    (hn : n < encodingAttemptLimit) (hj : ∀ j < n, ω.trial key j = none) :
    (ω.swapOutside y u u').answerFn (encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) n) =
      ω.answerFn (encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) n) :=
  Sample.answerFn_swapOutside y u u' ω _ (hS key n hn hj)

theorem searchFree_swapOutside (hS : SearchFree ω y.1) : SearchFree (ω.swapOutside y u u') y.1 := by
  intro key n hn hj' heq
  have hall : ∀ k ≤ n, ∀ j < k, ω.trial key j = none := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        have ih' := ih (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact ih' j hj
        · have h := hj' j (by omega)
          unfold Sample.trial at h ⊢
          simp only [Sample.swapOutside_parameter, Sample.swapOutside_data] at h
          rwa [answerFn_swapOutside_of_read y u u' ω hS key j (by omega) ih'] at h
  exact hS key n hn (hall n le_rfl) heq

theorem searchFree_swapOutside_iff : SearchFree (ω.swapOutside y u u') y.1 ↔ SearchFree ω y.1 := by
  refine ⟨fun h => ?_, searchFree_swapOutside y u u' ω⟩
  have h' := searchFree_swapOutside y u u' _ h
  rwa [Sample.swapOutside_involutive y u u' ω] at h'

theorem outsideUnseen_swapOutside_iff (hist : List Entry) :
    OutsideUnseen (ω.swapOutside y u u') hist y.1 ↔ OutsideUnseen ω hist y.1 :=
  and_congr (searchFree_swapOutside_iff y u u' ω) Iff.rfl

/-- A swap at a cell no search reads keeps every key's counter search. -/
theorem search_swapOutside (hS : SearchFree ω y.1) (key : Concrete.OtsKey) :
    firstSome (ω.trial key) encodingAttemptLimit 0 =
      firstSome (fun c => TargetSum.decodeOutput ((ω.swapOutside y u u').answerFn
        (encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) c))) encodingAttemptLimit 0 :=
  firstSome_congr_of_reads _ _ _ _ fun k _ hk hj => by
    unfold Sample.trial
    rw [answerFn_swapOutside_of_read y u u' ω hS key k (by omega) fun j hj' => hj j (Nat.zero_le j) hj']

theorem Sample.prepared_swapOutside_of_searchFree (hS : SearchFree ω y.1) :
    (ω.swapOutside y u u').prepared = ω.prepared := by
  funext key
  unfold Sample.prepared
  simp only [Sample.swapOutside_parameter, Sample.swapOutside_data]
  exact congrArg _ (search_swapOutside y u u' ω hS key).symm

theorem Sample.virt_swapOutside_of_searchFree (hS : SearchFree ω y.1) : (ω.swapOutside y u u').virt = ω.virt := by
  unfold Sample.virt
  rw [Sample.prepared_swapOutside_of_searchFree y u u' ω hS]
  rfl

/-- A swap at a cell no search reads keeps the signer's counter searches. -/
theorem firstEncoding_swapOutside (hS : SearchFree ω y.1) (key : Concrete.OtsKey) :
    Prefix.firstEncoding ω.answerFn ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key)
        encodingAttemptLimit 0 =
      Prefix.firstEncoding (ω.swapOutside y u u').answerFn ω.parameter key.1 key.2.1 key.2.2
        (keyMessages ω.data key) encodingAttemptLimit 0 := by
  rw [firstEncoding_eq_firstSome, firstEncoding_eq_firstSome]
  exact congrArg _ (search_swapOutside y u u' ω hS key)

end Invariance

/-! ## The signer reads its searches and its scan -/

/-- The assembled signature reads the oracle only through the counter searches and at its digest input. -/
theorem assembled_congr_of_searches (f g : HashInput → HashOutput) (P : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message) (R : Randomness)
    (hE : ∀ key : Concrete.OtsKey, Prefix.firstEncoding f P key.1 key.2.1 key.2.2 (keyMessages data key)
      encodingAttemptLimit 0 = Prefix.firstEncoding g P key.1 key.2.1 key.2.2 (keyMessages data key)
      encodingAttemptLimit 0)
    (hD : f (messageDigestInput P data.root m R) = g (messageDigestInput P data.root m R)) :
    GraphView.assembled f P data table m R = GraphView.assembled g P data table m R := by
  have hdig : evalWithAnswerFn f (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest) =
      evalWithAnswerFn g (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest) := by
    simp only [Concrete.messageDigest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_sequenceFin]
    exact congrArg _ (funext fun _ => hD)
  have henc : ∀ index, GraphView.assembledEncodings f P data index = GraphView.assembledEncodings g P data index :=
    fun index => by
      unfold GraphView.assembledEncodings
      refine congrArg _ (funext fun lay => ?_)
      exact hE (lay, _, _)
  unfold GraphView.assembled
  simp only [hdig, henc]

/-- The signer reads only its scan and its counter searches. -/
theorem signLoopOut_congr_of_searches (f g : HashInput → HashOutput) (P : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message)
    (hE : ∀ key : Concrete.OtsKey, Prefix.firstEncoding f P key.1 key.2.1 key.2.2 (keyMessages data key)
      encodingAttemptLimit 0 = Prefix.firstEncoding g P key.1 key.2.1 key.2.2 (keyMessages data key)
      encodingAttemptLimit 0) :
    ∀ (n : ℕ) (R0 : Randomness), (∀ R, Visited (landsAt f P data m) n R0 R →
      f (messageDigestInput P data.root m R) = g (messageDigestInput P data.root m R)) →
    signLoopOut f P data table m n R0 = signLoopOut g P data table m n R0
  | 0, _, _ => rfl
  | n + 1, R0, hV => by
      have h0 := hV R0 (Or.inl rfl)
      unfold signLoopOut
      rw [h0]
      split_ifs with hl
      · exact assembled_congr_of_searches f g P data table m R0 hE h0
      · refine signLoopOut_congr_of_searches f g P data table m hE n (R0 + 1) fun R hR => hV R (Or.inr ⟨?_, hR⟩)
        unfold landsAt; rw [h0]; exact hl

/-- Two oracles with the same counter searches that agree on the scan up to the randomizer of `sig` give the
signature `sig` together. -/
theorem signLoopOut_eq_iff_of_searches (f g : HashInput → HashOutput) (P : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message) (R0 : Randomness)
    (sig : Option Signature)
    (hE : ∀ key : Concrete.OtsKey, Prefix.firstEncoding f P key.1 key.2.1 key.2.2 (keyMessages data key)
      encodingAttemptLimit 0 = Prefix.firstEncoding g P key.1 key.2.1 key.2.2 (keyMessages data key)
      encodingAttemptLimit 0)
    (hD : ∀ R, InScan R0 (sig.map Signature.randomness) R →
      f (messageDigestInput P data.root m R) = g (messageDigestInput P data.root m R)) :
    sig = signLoopOut f P data table m digestAttemptLimit R0 ↔
      sig = signLoopOut g P data table m digestAttemptLimit R0 := by
  constructor
  · intro h
    rw [h]
    refine signLoopOut_congr_of_searches f g P data table m hE digestAttemptLimit R0 fun R hR => hD R ?_
    rw [inScan_iff_scanIn, h]
    exact visited_scanIn f P data table m digestAttemptLimit R0 R hR
  · intro h
    rw [h]
    refine signLoopOut_congr_of_searches g f P data table m (fun key => (hE key).symm) digestAttemptLimit R0
      fun R hR => (hD R ?_).symm
    rw [inScan_iff_scanIn, h]
    exact visited_scanIn g P data table m digestAttemptLimit R0 R hR

/-! ## The posterior weight is blind to an unseen cell -/

section Weight

variable (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample)

/-- A swap at a cell that no search and no digest of the scan reads keeps the signer's answer law. -/
theorem Sample.signAns_swapOutside_of_searchFree (hS : SearchFree ω y.1) (m : Message) (R0 : Randomness)
    (sig : Option Signature)
    (hD : ∀ R, InScan R0 (sig.map Signature.randomness) R →
      messageDigestInput ω.parameter ω.data.root m R ≠ y.1) :
    (ω.swapOutside y u u').signAns m (R0, sig) = ω.signAns m (R0, sig) := by
  rw [Sample.signAns_apply, Sample.signAns_apply]
  change (unif Randomness R0 * (if sig = signLoopOut (ω.swapOutside y u u').answerFn ω.parameter ω.data ω.table m
    digestAttemptLimit R0 then 1 else 0)) = _
  have hagree : ∀ R, InScan R0 (sig.map Signature.randomness) R →
      ω.answerFn (messageDigestInput ω.parameter ω.data.root m R) =
        (ω.swapOutside y u u').answerFn (messageDigestInput ω.parameter ω.data.root m R) := fun R hR =>
    (Sample.answerFn_swapOutside y u u' ω _ (hD R hR)).symm
  have hiff := signLoopOut_eq_iff_of_searches ω.answerFn (ω.swapOutside y u u').answerFn ω.parameter ω.data
    ω.table m R0 sig (firstEncoding_swapOutside y u u' ω hS) hagree
  by_cases ha : sig = signLoopOut ω.answerFn ω.parameter ω.data ω.table m digestAttemptLimit R0
  · rw [ite_eq_left (hiff.1 ha), ite_eq_left ha]
  · rw [ite_eq_right (fun hb => ha (hiff.2 hb)), ite_eq_right ha]

/-- A swap at a cell that an entry does not read keeps the entry's answer probability. -/
theorem ansAt_swapOutside_of_searchFree (hS : SearchFree ω y.1) (s : World) (e : Entry)
    (hA : EntryAvoids ω y.1 e) : s.ansAt (ω.swapOutside y u u') e.1 e.2 = s.ansAt ω e.1 e.2 := by
  obtain ⟨a, ans⟩ := e
  cases a with
  | keygen =>
      change PMF.pure (ω.swapOutside y u u').virt ans = PMF.pure ω.virt ans
      rw [Sample.virt_swapOutside_of_searchFree y u u' ω hS]
  | draw n => rfl
  | hash z =>
      change PMF.pure ((ω.swapOutside y u u').answerFn z) ans = PMF.pure (ω.answerFn z) ans
      rw [Sample.answerFn_swapOutside y u u' ω z hA]
  | sign m =>
      dsimp only [World.ansAt]
      split
      · rfl
      · exact Sample.signAns_swapOutside_of_searchFree y u u' ω hS m ans.1 ans.2 hA
  | halt b => rfl

/-- A swap at a cell that an entry does not read keeps the ghost after the entry. -/
theorem ghostNext_swapOutside_of_searchFree (hS : SearchFree ω y.1) (s : World) (e : Entry)
    (hA : EntryAvoids ω y.1 e) (hne : s.ansAt ω e.1 e.2 ≠ 0) :
    ghostNext s e.1 (ω.swapOutside y u u') e.2 = ghostNext s e.1 ω e.2 := by
  obtain ⟨a, ans⟩ := e
  cases a with
  | keygen => rfl
  | draw n => rfl
  | halt b => rfl
  | hash z =>
      unfold ghostNext
      split_ifs
      · rfl
      · dsimp only
        split
        · exact ghostHash_congr _ _ _ _ _ _ rfl rfl rfl rfl rfl
            (Sample.prepared_swapOutside_of_searchFree y u u' ω hS)
        · rfl
  | sign m =>
      unfold ghostNext
      split_ifs with htriv
      · rfl
      · dsimp only
        cases hp : prevSign m s.hist with
        | some r => exact absurd (classifyCore_sign_of_prevSign s m r hp) htriv
        | none =>
            obtain ⟨R0, sig⟩ := ans
            have hne' : ω.signAns m (R0, sig) ≠ 0 := by
              have h' : s.ansAt ω (.sign m) (R0, sig) = ω.signAns m (R0, sig) := by
                simp only [World.ansAt, hp]
                rfl
              rwa [h'] at hne
            rw [Sample.signAns_apply] at hne'
            have hsig : sig = signLoopOut ω.answerFn ω.parameter ω.data ω.table m digestAttemptLimit R0 := by
              by_contra h
              rw [ite_eq_right h, mul_zero] at hne'
              exact hne' rfl
            refine ghostSign_congr s m ω _ R0 rfl rfl fun R hR => Sample.answerFn_swapOutside y u u' ω _ (hA R ?_)
            rw [inScan_iff_scanIn, hsig]
            exact visited_scanIn _ _ _ _ _ _ _ _ hR

/-- A swap at a cell that a history does not read keeps the replay and the likelihood of the history. -/
theorem runFrom_swapOutside_of_searchFree (hS : SearchFree ω y.1) :
    ∀ (s0 : World) (l : List Entry), (∀ e ∈ l, EntryAvoids ω y.1 e) →
    (runFrom (ω.swapOutside y u u') s0 l).2 = (runFrom ω s0 l).2 ∧
      ((runFrom ω s0 l).2 ≠ 0 → (runFrom (ω.swapOutside y u u') s0 l).1 = (runFrom ω s0 l).1)
  | _, [], _ => ⟨rfl, fun _ => rfl⟩
  | s0, e :: rest, h => by
      have hA := h e List.mem_cons_self
      have hrest : ∀ e' ∈ rest, EntryAvoids ω y.1 e' := fun e' he' => h e' (List.mem_cons_of_mem _ he')
      have hans := ansAt_swapOutside_of_searchFree y u u' ω hS s0 e hA
      simp only [runFrom, hans]
      by_cases hz : (if s0.Live e.1 then s0.ansAt ω e.1 e.2 else 0) = 0
      · rw [hz, zero_mul, zero_mul]
        exact ⟨rfl, fun h0 => absurd rfl h0⟩
      · have hne : s0.ansAt ω e.1 e.2 ≠ 0 := by
          intro h0
          apply hz
          split_ifs <;> simp [h0]
        have hext : s0.extend e.1 (ω.swapOutside y u u') e.2 = s0.extend e.1 ω e.2 := by
          simp only [World.extend, ghostNext_swapOutside_of_searchFree y u u' ω hS s0 e hA hne]
        rw [hext]
        obtain ⟨ih1, ih2⟩ := runFrom_swapOutside_of_searchFree hS (s0.extend e.1 ω e.2) rest hrest
        refine ⟨by rw [ih1], fun h0 => ih2 fun h1 => h0 ?_⟩
        rw [h1, mul_zero]

/-- **The posterior weight is invariant** under a swap of an unseen outside cell. -/
theorem weight_swapOutside_of_unseen (s : World) (h : OutsideUnseen ω s.hist y.1) :
    weight s (ω.swapOutside y u u') = weight s ω := by
  unfold weight replay lik
  obtain ⟨h1, h2⟩ := runFrom_swapOutside_of_searchFree y u u' ω h.1 World.init s.hist h.2
  rw [prior_swapOutside, h1]
  by_cases hz : (runFrom ω World.init s.hist).2 = 0
  · simp only [hz, mul_zero, ite_self]
  · rw [h2 hz]

end Weight

/-! ## The law of an unseen outside cell -/

/-- **An unseen outside cell is uniform under the posterior**: the posterior weight of the unseen samples whose cell
at `y` truncates into a set of at most `k` digests (a set the swaps of that cell leave alone) is at most `k ν` times
the state's mass. -/
theorem tsum_outsideUnseen_truncate_mem_le (s : World) (y : Eager.ShortIn) (T : Sample → Finset Digest)
    (hT : ∀ u u' ω, OutsideUnseen ω s.hist y.1 → T (ω.swapOutside y u u') = T ω) (k : ℕ)
    (hk : ∀ ω, (T ω).card ≤ k) :
    ∑' ω, (if OutsideUnseen ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω then weight s ω else 0) ≤
      k * nuE * mass s := by
  let w : Sample → ℝ≥0∞ := fun ω => if OutsideUnseen ω s.hist y.1 then weight s ω else 0
  let S : Sample → Finset HashOutput := fun ω =>
    if OutsideUnseen ω s.hist y.1 then Finset.univ.filter fun h => truncateHash h ∈ T ω else ∅
  let τ : HashOutput → HashOutput → Sample ≃ Sample := fun u u' =>
    (Sample.swapOutside_involutive y u u').toPerm _
  have hw : ∀ u u' ω, w (τ u u' ω) = w ω := by
    intro u u' ω
    simp only [w, τ, Function.Involutive.coe_toPerm, outsideUnseen_swapOutside_iff]
    split_ifs with h
    · exact weight_swapOutside_of_unseen y u u' ω s h
    · rfl
  have hc : ∀ u u' ω,
      (fun ω : Sample => ω.outside y) (τ u u' ω) = u' ↔ (fun ω : Sample => ω.outside y) ω = u :=
    fun u u' ω => Sample.swapOutside_outside_eq_iff y u u' ω
  have hS : ∀ u u' ω, S (τ u u' ω) = S ω := by
    intro u u' ω
    simp only [S, τ, Function.Involutive.coe_toPerm, outsideUnseen_swapOutside_iff]
    split_ifs with h
    · rw [hT u u' ω h]
    · rfl
  have heq := tsum_cell_mem_eq w (fun ω => ω.outside y) S τ hw hc hS
  have hcard : ∀ ω,
      ((S ω).card : ℝ≥0∞) * w ω ≤ (k * 2 ^ (hashOutputBits - digestBits) : ℝ≥0∞) * weight s ω := by
    intro ω
    simp only [S, w]
    split_ifs with h
    · rw [card_filter_truncateHash_mem]
      push_cast
      gcongr
      exact_mod_cast hk ω
    · simp
  calc ∑' ω, (if OutsideUnseen ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω then weight s ω else 0)
      = ∑' ω, (if ω.outside y ∈ S ω then w ω else 0) := by
        refine tsum_congr fun ω => ?_
        simp only [S, w]
        by_cases h : OutsideUnseen ω s.hist y.1
        · simp only [h, true_and, ↓reduceIte, Finset.mem_filter, Finset.mem_univ]
        · simp only [h, false_and, ↓reduceIte, Finset.notMem_empty]
    _ = (∑' ω, ((S ω).card : ℝ≥0∞) * w ω) / Fintype.card HashOutput := heq
    _ ≤ (∑' ω, (k * 2 ^ (hashOutputBits - digestBits) : ℝ≥0∞) * weight s ω) / Fintype.card HashOutput := by
        exact ENNReal.div_le_div_right (tsum_le_tsum hcard) _
    _ = k * nuE * mass s := by
        rw [ENNReal.tsum_mul_left, Fintype.card_bitVec, nuE_eq]
        have hsplit : (2 : ℝ≥0∞) ^ hashOutputBits =
            2 ^ (hashOutputBits - digestBits) * 2 ^ digestBits := by
          rw [← pow_add, Nat.sub_add_cancel digestBits_le_output]
        push_cast
        rw [hsplit, mul_comm (k : ℝ≥0∞), mul_assoc, ENNReal.mul_div_mul_left _ _ (by positivity)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mass, ENNReal.div_eq_inv_mul]
        ring

/-- **A step that reaches `b` only when an unseen outside cell hits a target** of at most `k` digests reaches `b`
with posterior probability at most `k ν`. -/
theorem post_map_le_of_unseen (s : World) (h0 : mass s ≠ 0) (G : Sample → HState) (b : HState)
    (y : Eager.ShortIn) (T : Sample → Finset Digest)
    (hT : ∀ u u' ω, OutsideUnseen ω s.hist y.1 → T (ω.swapOutside y u u') = T ω) (k : ℕ)
    (hk : ∀ ω, (T ω).card ≤ k)
    (himp : ∀ ω, weight s ω ≠ 0 → G ω = b →
      OutsideUnseen ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω) :
    (s.post h0).map G b ≤ k * nuE := by
  rw [PMF.map_apply]
  have hpost : ∀ ω, s.post h0 ω = weight s ω * (mass s)⁻¹ := fun ω => PMF.normalize_apply _ _ ω
  calc ∑' ω, (if b = G ω then s.post h0 ω else 0)
      = (∑' ω, if G ω = b then weight s ω else 0) * (mass s)⁻¹ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun ω => ?_
        rw [hpost]
        by_cases hg : G ω = b
        · rw [ite_eq_left hg.symm, ite_eq_left hg]
        · rw [ite_eq_right (Ne.symm hg), ite_eq_right hg, zero_mul]
    _ ≤ (k * nuE * mass s) * (mass s)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ((tsum_le_tsum fun ω => ?_).trans
          (tsum_outsideUnseen_truncate_mem_le s y T hT k hk)) (by positivity)
        by_cases hw : weight s ω = 0
        · simp [hw]
        · by_cases hg : G ω = b
          · rw [ite_eq_left hg, ite_eq_left (himp ω hw hg)]
          · rw [ite_eq_right hg]
            exact zero_le
    _ = k * nuE := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 (mass_ne_top s), mul_one]

/-! ## The encoding site -/

/-- An encoding input is no hidden row, no pair row and no structural input: the sample answers it from the outside
table. -/
theorem Sample.answerFn_encodingInput (ω : Sample) (P : PublicParameter) (key : Concrete.OtsKey)
    (payload : HashInput) :
    ω.answerFn (tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload) =
      outsideAt ω.outside (tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload) := by
  have hparse : parse ω.parameter candidateActive (tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload)
      = none := by
    cases hp : parse ω.parameter candidateActive (tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload) with
    | none => rfl
    | some query =>
        obtain ⟨heq, -⟩ := (parse_some_iff _ _ _ query).mp hp
        exact (ForsPotential.encoding_not_graph _ _ query.1.position _ _ key.1 key.2.1 key.2.2 heq).elim
  have hpair : pairRow ω.parameter (pairLabel ω.remaining)
      (tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload) = none := by
    unfold pairRow
    rw [dite_eq_right]
    rintro ⟨x, hx⟩
    exact ForsPotential.encoding_not_graph _ _ (pairPosition x.1 x.2.1 x.2.2.1) _ _ key.1 key.2.1 key.2.2 hx.symm
  have hcache : structCache (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
      (splitAnswers ω.highs ω.remaining ω.fixed) (tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload) =
      none :=
    programGraphCache_empty_none _ _ _ _ _ _ fun position _ =>
      ForsPotential.encoding_not_graph _ _ position _ _ key.1 key.2.1 key.2.2
  unfold Sample.answerFn HiddenGraph.answer
  rw [hparse]
  simp only [Option.elim]
  rw [HiddenRows.pairAnswer_of_pair_none _ _ _ hpair]
  simp only [Option.getD_none, outsideFn, Eager.extend]
  rw [hcache, Option.getD_none]
  rfl

/-- Two encoding inputs are equal only at the same key and payload. -/
theorem encodingInput_inj {P P' : PublicParameter} {key key' : Concrete.OtsKey} {payload payload' : HashInput}
    (h : tweakableHashInput P (.encoding key.1 key.2.1 key.2.2) payload =
      tweakableHashInput P' (.encoding key'.1 key'.2.1 key'.2.2) payload') : key = key' ∧ payload = payload' := by
  obtain ⟨hf, -, hp⟩ := tweakableInput_injective h
  have hd := hashFields_injective (by trivial) (by trivial) hf
  simp only [HashDomain.encoding.injEq] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  exact ⟨Prod.ext h1 (Prod.ext h2 h3), hp⟩

theorem encQ_spec {v : Virt} {y : HashInput} {key : Concrete.OtsKey} {payload : HashInput}
    (h : encQ v y = some (key, payload)) :
    tweakableHashInput v.parameter (.encoding key.1 key.2.1 key.2.2) payload = y := by
  unfold encQ at h
  split_ifs at h with hex
  have hs := hex.choose_spec
  rw [Option.some.inj h] at hs
  exact hs

/-- The facts of an encoding site: a short input that digests no message, the key's encoding input at a payload
that is not an honest trial of the key's prepared search. -/
theorem hashCase_encoding_facts {v : Virt} {y : HashInput} {key : Concrete.OtsKey} {x : Encoding}
    (h : hashCase v y = .encoding key x) :
    Short.IsShort y ∧ digestQ v y = none ∧ ∃ payload c,
      tweakableHashInput v.parameter (.encoding key.1 key.2.1 key.2.2) payload = y ∧
        v.prepared key = some (c, x) ∧ ¬ HonestEnc v key c payload := by
  by_cases hs : Short.IsShort y
  swap
  · rw [hashCase, ite_eq_left hs] at h; cases h
  rcases hp : parse v.parameter candidateActive y with _ | ⟨addr, d⟩
  · rcases hq : pairOf v y with _ | ⟨I, κ, nd, a, b⟩
    · rcases hd : digestQ v y with _ | ⟨m, R⟩
      · rcases he : encQ v y with _ | ⟨key', payload⟩
        · have h' : hashCase v y =
              if TargetAssignment.parseFields v.parameter y = none then .free else .structural := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
          rw [h'] at h
          split_ifs at h
        · have h' : hashCase v y = match v.prepared key' with
              | some (c, x) => if HonestEnc v key' c payload then .free else .encoding key' x
              | none => .free := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
            rfl
          rcases hpr : v.prepared key' with _ | ⟨c, x'⟩
          · rw [h', hpr] at h; cases h
          · rw [h', hpr] at h
            change (if HonestEnc v key' c payload then HashCase.free else HashCase.encoding key' x') = _ at h
            by_cases hh : HonestEnc v key' c payload
            · rw [ite_eq_left hh] at h; cases h
            · rw [ite_eq_right hh] at h
              cases h
              exact ⟨hs, rfl, payload, c, encQ_spec he, hpr, hh⟩
      · have h' : hashCase v y = .digest m R := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd]
        rw [h'] at h; cases h
    · have h' : hashCase v y = match instOpt I with
          | some inst => .pair I nd (inst, κ, pairLeft nd) a b
          | none => .free := by
        rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq]
        rfl
      rcases hi : instOpt I with _ | inst
      · rw [h', hi] at h; cases h
      · rw [h', hi] at h; cases h
  · cases addr with
    | chain lay tree leaf i j =>
        have h' : hashCase v y = match v.word (lay, tree, leaf) with
            | some x => .chain (lay, tree, leaf) i j d x
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rcases hw : v.word (lay, tree, leaf) with _ | x'
        · rw [h', hw] at h; cases h
        · rw [h', hw] at h; cases h
    | fleaf I κ t =>
        have h' : hashCase v y = match instOpt I with
            | some inst => .leaf I (inst, κ, t) d
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rcases hi : instOpt I with _ | inst
        · rw [h', hi] at h; cases h
        · rw [h', hi] at h; cases h

/-- An encoding class comes from an encoding site. -/
theorem hashCase_of_classifyHash_encoding {v : Virt} {s : World} {y : HashInput} {ℓ : Key} {x : Encoding}
    (h : classifyHash v s y = .encoding ℓ x) : hashCase v y = .encoding ℓ x := by
  cases hh : hashCase v y with
  | free => rw [classifyHash, hh] at h; cases h
  | chain key i j d x' =>
      rw [classifyHash, hh] at h
      dsimp only at h
      split_ifs at h
  | leaf I t d =>
      rw [classifyHash, hh] at h
      dsimp only at h
      split_ifs at h
  | pair I nd t a b => rw [classifyHash, hh] at h; cases h
  | digest m R =>
      rw [classifyHash, hh] at h
      dsimp only at h
      split_ifs at h
  | encoding key x' => rw [classifyHash, hh] at h; cases h; rfl
  | structural => rw [classifyHash, hh] at h; cases h

/-- An encoding step is a live, unasked hash query whose class is `.encoding`. -/
theorem classify_eq_encoding {s : World} {a : Act} {ℓ : Key} {x : Encoding} (hc : classify s a = .encoding ℓ x) :
    mass s ≠ 0 ∧ ∃ (y : HashInput) (v : Virt), a = .hash y ∧ s.Live (.hash y) ∧ virtOf s.hist = some v ∧
      ¬ s.Asked y ∧ classifyHash v s y = .encoding ℓ x := by
  unfold classify at hc
  by_cases h : mass s = 0 ∨ ¬ s.Live a
  · rw [ite_eq_left h] at hc
    cases a <;> exact absurd hc (by simp [byCost])
  rw [ite_eq_right h] at hc
  push Not at h
  obtain ⟨h0, hL⟩ := h
  cases a with
  | hash y =>
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ s.Asked y
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc
            push Not at hbad
            refine ⟨h0, y, v, rfl, hL, rfl, hbad.2, ?_⟩
            cases hk : classifyHash v s y <;> simp only [hk, HashClass.toStep] at hc <;>
              first | (cases hc; rfl) | cases hc
  | sign m =>
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ m ∈ s.ghost.signed ∨ (prevSign m s.hist).isSome
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc; cases hc
  | keygen => cases hc
  | draw n => cases hc
  | halt b => cases hc

/-! ## The hazard successor of an encoding query -/

/-- The hazard state after an encoding query of key `ℓ` (codeword `x`) answered `ans`. -/
noncomputable def encodingStep (σ : HState) (ℓ : Key) (x : Encoding) (ans : HashOutput) : HState :=
  match TargetSum.decodeOutput ans with
  | some w => encodingNext σ ℓ x w
  | none => σ

theorem ghostHash_of_encoding {v : Virt} {s : World} {y : HashInput} {ℓ : Key} {x : Encoding}
    (h : hashCase v y = .encoding ℓ x) (ω : Sample) (ans : HashOutput) :
    ghostHash v s y ω ans = encodingStep s.ghost ℓ x ans := by
  rw [ghostHash, h]
  rfl

/-- A chain with a unit deficit is the only one. -/
theorem unitDeficit_unique {x w : Encoding} {i i' : ChainIndex} (h : unitDeficit x w i) (h' : unitDeficit x w i') :
    i = i' := by
  have a := h i
  have b := h' i
  rw [ite_eq_left rfl] at a
  by_contra hne
  rw [ite_eq_right hne] at b
  omega

/-- **`unitDeficit` on codewords is `UnitNeighborAt`** (P1A L3.5's `N_x(e_i)`): a decoded word with deficit `e_i` is a
unit neighbour of `x` at `i`. -/
theorem mem_unitNeighbors_of_unitDeficit {x w : Encoding} {i : ChainIndex} (hx : TargetSum.Valid x)
    (hw : TargetSum.Valid w) (h : unitDeficit x w i) : w ∈ EncodingCode.unitNeighbors x i := by
  rw [EncodingCode.mem_unitNeighbors]
  refine ⟨hx, hw, ?_, fun j hj => ?_⟩
  · have a := h i
    rw [ite_eq_left rfl] at a
    omega
  · have a := h j
    rw [ite_eq_right hj] at a
    omega

theorem unitDeficit_of_mem_unitNeighbors {x w : Encoding} {i : ChainIndex}
    (h : w ∈ EncodingCode.unitNeighbors x i) : unitDeficit x w i := by
  rw [EncodingCode.mem_unitNeighbors] at h
  obtain ⟨-, -, hi, hj⟩ := h
  intro j
  split_ifs with hji
  · subst hji; omega
  · have := hj j hji; omega

/-- The successors of an encoding query: no change, bad on a word above the codeword, or the unit-deficit move. -/
theorem encodingStep_cases (σ : HState) (ℓ : Key) (x : Encoding) (ans : HashOutput) :
    encodingStep σ ℓ x ans = σ ∨
    (∃ w, TargetSum.decodeOutput ans = some w ∧ (∀ j, (x j).val ≤ (w j).val) ∧
      encodingStep σ ℓ x ans = σ.setBad) ∨
    (∃ w i, TargetSum.decodeOutput ans = some w ∧ unitDeficit x w i ∧
      encodingStep σ ℓ x ans = match σ.depth ℓ with
        | none => σ.addMark ℓ i
        | some i' => if i' = i then σ.setBad else σ) := by
  unfold encodingStep
  cases hd : TargetSum.decodeOutput ans with
  | none => exact Or.inl rfl
  | some w =>
      dsimp only
      unfold encodingNext
      by_cases hle : ∀ j, (x j).val ≤ (w j).val
      · rw [ite_eq_left hle]
        exact Or.inr (Or.inl ⟨w, rfl, hle, rfl⟩)
      · rw [ite_eq_right hle]
        by_cases hu : ∃ i, unitDeficit x w i
        · rw [dite_eq_left hu]
          exact Or.inr (Or.inr ⟨w, hu.choose, rfl, hu.choose_spec, rfl⟩)
        · rw [dite_eq_right hu]
          exact Or.inl rfl

/-! ## Unseen encoding cells -/

/-- The prepared search's counter is a trial in range whose answer decodes to the codeword, after trials that fail. -/
theorem Sample.prepared_some {ω : Sample} {key : Concrete.OtsKey} {c : Counter} {x : Encoding}
    (h : ω.prepared key = some (c, x)) :
    c.toNat < encodingAttemptLimit ∧ ω.trial key c.toNat = some x := by
  unfold Sample.prepared at h
  obtain ⟨⟨r, b⟩, hr, hrc⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hrc
  obtain ⟨rfl, rfl⟩ := hrc
  obtain ⟨-, hlt, hg⟩ := firstSome_some _ _ _ _ _ hr
  have hlt' : r < 2 ^ counterBits := by rw [zero_add] at hlt; exact hlt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
  exact ⟨by omega, hg⟩

/-- **The cell of an encoding query is unseen** at every sample of positive weight: the searches stop at their
first success, which the query's counter is past (or its payload is not a trial of the key), and the history and the
signer's scans read elsewhere. -/
theorem outsideUnseen_of_encoding (s : World) (y : HashInput) (v : Virt) (hv : virtOf s.hist = some v)
    (hask : ¬ s.Asked y) (ℓ : Key) (x : Encoding) (hcase : hashCase v y = .encoding ℓ x) (ω : Sample)
    (hw : weight s ω ≠ 0) : OutsideUnseen ω s.hist y := by
  obtain ⟨-, hdig, payload, c, hpay, hprep, hhon⟩ := hashCase_encoding_facts hcase
  have hvirt := virt_eq_of_weight_ne_zero hv hw
  have hP : ω.parameter = v.parameter := by rw [← hvirt]; rfl
  have hD : ω.data = v.data := by rw [← hvirt]; rfl
  have hpr : ω.prepared ℓ = some (c, x) := by rw [← hprep, ← hvirt]; rfl
  refine ⟨fun key n hn hj heq => ?_, fun e he => ?_⟩
  · rw [← hpay] at heq
    obtain ⟨rfl, hpl⟩ := encodingInput_inj heq
    obtain ⟨hc, htrial⟩ := Sample.prepared_some hpr
    by_cases hnc : n ≤ c.toNat
    · rcases Nat.eq_or_lt_of_le hnc with rfl | hlt
      · exact hhon ⟨c.toNat, le_rfl, by rw [← hpl, hD]⟩
      · exact hhon ⟨n, hnc, by rw [← hpl, hD]⟩
    · rw [hj c.toNat (by omega)] at htrial
      cases htrial
  · obtain ⟨a, r⟩ := e
    cases a with
    | hash z =>
        intro hz
        exact hask ⟨_, he, by rw [hz]⟩
    | sign m =>
        obtain ⟨R0, sig⟩ := r
        intro R _ heq
        have hex : ∃ q : Message × Randomness, messageDigestInput v.parameter v.data.root q.1 q.2 = y :=
          ⟨(m, R), by rw [← hP, ← hD]; exact heq⟩
        unfold digestQ at hdig
        rw [dite_eq_left hex] at hdig
        cases hdig
    | _ => trivial

/-! ## The encoding row -/

/-- **Encoding row** (P1A L3.5, L3.5′): at a non-bad state, an encoding query of key `ℓ` (codeword `x`) goes bad
with probability at most `ν` and marks the unit deficit `e_i` with probability at most `|N_x(e_i)| ν` at `D_ℓ = 0`,
and goes bad with probability at most `(1 + |N_x(e_i)|) ν ≤ 36 ν` at `D_ℓ = e_i`. -/
theorem kernelRow_encoding_of (s : World) (a : Act) (ℓ : Key) (x : Encoding) (hb : ¬ s.ghost.IsBad)
    (hc : classify s a = .encoding ℓ x) :
    KernelRow s.ghost (.encoding ℓ x) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hask, hcls⟩ := classify_eq_encoding hc
  have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
    rw [classifyCore_hash_of_classify h0 hL hc]
    simp [StepClass.Trivial]
  have hcase := hashCase_of_classifyHash_encoding hcls
  obtain ⟨hs, -, payload, c, hpay, hprep, -⟩ := hashCase_encoding_facts hcase
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt, ghostHash_of_encoding hcase]
  set σ := s.ghost with hσ
  have hbad : σ.bad = false := by
    cases hσb : σ.bad
    · rfl
    · exact absurd (Or.inl hσb) hb
  have hsetBad_ne : σ.setBad ≠ σ := fun h => by
    have := congrArg HState.bad h
    simp only [HState.setBad, hbad] at this
    cases this
  have hmark_ne : ∀ i, σ.addMark ℓ i ≠ σ.setBad := fun i h => by
    have := congrArg HState.bad h
    simp only [HState.setBad, HState.addMark, hbad] at this
    cases this
  have hans : ∀ ω : Sample, ω.answerFn y = ω.outside ⟨y, hs⟩ := fun ω => by
    have h := ω.answerFn_encodingInput v.parameter ℓ payload
    rw [hpay] at h
    rw [h]
    unfold outsideAt
    rw [dite_eq_left hs]
  have hunseen := outsideUnseen_of_encoding s y v hv hask ℓ x hcase
  have hvalid : TargetSum.Valid x := by
    obtain ⟨ω, hw⟩ : ∃ ω, weight s ω ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (by simp [mass, hall])
    have hpr : ω.prepared ℓ = some (c, x) := by
      rw [← hprep, ← virt_eq_of_weight_ne_zero hv hw]
      rfl
    exact EncodingCode.decode_valid (Sample.prepared_some hpr).2
  /- A successor `b` reached only through decoded words in a set `W` has mass at most `|W| ν`. -/
  have hbound : ∀ (b : HState) (W : Finset Encoding), (∀ ans w, TargetSum.decodeOutput ans = some w →
      encodingStep σ ℓ x ans = b → w ∈ W) → (∀ ans, TargetSum.decodeOutput ans = none → σ ≠ b) →
      (s.post h0).map (fun ω => encodingStep σ ℓ x (ω.answerFn y)) b ≤ W.card * nuE := by
    intro b W hW hnone
    have h := post_map_le_of_unseen s h0 (fun ω => encodingStep σ ℓ x (ω.answerFn y)) b ⟨y, hs⟩
      (fun _ => EncodingCode.decodingDigests W) (fun _ _ _ _ => rfl) W.card
      (fun _ => EncodingCode.decodingDigests_card_le W) fun ω hw hg => ⟨hunseen ω hw, ?_⟩
    · exact h
    · rw [← hans]
      cases hd : TargetSum.decodeOutput (ω.answerFn y) with
      | none =>
          exact absurd (by simpa only [encodingStep, hd] using hg) (hnone _ hd)
      | some w => exact EncodingCode.mem_decodingDigests_of_decode (hW _ w hd hg) hd
  have hdecode_bad : ∀ ans w, TargetSum.decodeOutput ans = some w → (∀ j, (x j).val ≤ (w j).val) → w = x :=
    fun ans w hd hle => (Completeness.encoding_antichain hvalid (EncodingCode.decode_valid hd) hle).symm
  change TargetSum.Valid x ∧ _
  refine ⟨hvalid, ?_⟩
  rcases hdep : σ.depth ℓ with _ | i0
  · dsimp only
    refine ⟨fun b hb' => ?_, ?_, fun i hi => ?_⟩
    · rw [PMF.support_map] at hb'
      obtain ⟨ω, -, rfl⟩ := hb'
      show encodingStep σ ℓ x (ω.answerFn y) ∈ _
      rcases encodingStep_cases σ ℓ x (ω.answerFn y) with h | ⟨w, -, -, h⟩ | ⟨w, i, -, -, h⟩
      · rw [h]; exact Or.inl (Or.inr rfl)
      · rw [h]; exact Or.inl (Or.inl rfl)
      · rw [h, hdep]; exact Or.inr ⟨i, rfl⟩
    · have h := hbound σ.setBad {x} (fun ans w hd hg => by
        rcases encodingStep_cases σ ℓ x ans with h | ⟨w', hd', hle, h⟩ | ⟨w', i, hd', -, h⟩
        · exact absurd (h.symm.trans hg) hsetBad_ne.symm
        · rw [hd] at hd'
          cases hd'
          rw [hdecode_bad ans w hd hle]
          exact Finset.mem_singleton_self x
        · rw [hdep] at h
          exact absurd (h.symm.trans hg) (hmark_ne i))
        (fun _ _ h => hsetBad_ne h.symm)
      rwa [Finset.card_singleton, Nat.cast_one, one_mul] at h
    · have hmark : ∀ i', σ.addMark ℓ i' = σ.addMark ℓ i → i' = i := fun i' h => by
        have h1 := congrFun (congrArg HState.mark h) ℓ
        simp only [HState.addMark, Function.update_self] at h1
        have h2 : i ∈ insert i' (σ.mark ℓ) := by rw [h1]; exact Finset.mem_insert_self i _
        rcases Finset.mem_insert.1 h2 with h3 | h3
        · exact h3.symm
        · exact absurd h3 hi
      have hσmark : σ ≠ σ.addMark ℓ i := fun h => by
        have h1 := congrFun (congrArg HState.mark h) ℓ
        simp only [HState.addMark, Function.update_self] at h1
        exact hi (h1 ▸ Finset.mem_insert_self i _)
      have h := hbound (σ.addMark ℓ i) (EncodingCode.unitNeighbors x i) (fun ans w hd hg => by
        rcases encodingStep_cases σ ℓ x ans with h | ⟨w', -, -, h⟩ | ⟨w', i', hd', hu, h⟩
        · exact absurd (h.symm.trans hg) hσmark
        · exact absurd (h.symm.trans hg) (hmark_ne i).symm
        · rw [hd] at hd'
          cases hd'
          rw [hdep] at h
          have hii := hmark i' (h.symm.trans hg)
          subst hii
          exact mem_unitNeighbors_of_unitDeficit hvalid (EncodingCode.decode_valid hd) hu)
        (fun _ _ h => hσmark h)
      exact h
  · dsimp only
    refine ⟨fun b hb' => ?_, ?_⟩
    · rw [PMF.support_map] at hb'
      obtain ⟨ω, -, rfl⟩ := hb'
      show encodingStep σ ℓ x (ω.answerFn y) ∈ _
      rcases encodingStep_cases σ ℓ x (ω.answerFn y) with h | ⟨w, -, -, h⟩ | ⟨w, i, -, -, h⟩
      · rw [h]; exact Or.inr rfl
      · rw [h]; exact Or.inl rfl
      · rw [h, hdep]
        dsimp only
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have h := hbound σ.setBad (insert x (EncodingCode.unitNeighbors x i0)) (fun ans w hd hg => by
        rcases encodingStep_cases σ ℓ x ans with h | ⟨w', hd', hle, h⟩ | ⟨w', i, hd', hu, h⟩
        · exact absurd (h.symm.trans hg) hsetBad_ne.symm
        · rw [hd] at hd'
          cases hd'
          rw [hdecode_bad ans w hd hle]
          exact Finset.mem_insert_self x _
        · rw [hd] at hd'
          cases hd'
          rw [hdep] at h
          dsimp only at h
          by_cases hi : i0 = i
          · subst hi
            exact Finset.mem_insert_of_mem
              (mem_unitNeighbors_of_unitDeficit hvalid (EncodingCode.decode_valid hd) hu)
          · rw [ite_eq_right hi] at h
            exact absurd (h.symm.trans hg) hsetBad_ne.symm)
        (fun _ _ h => hsetBad_ne h.symm)
      refine h.trans ?_
      have hcard : (insert x (EncodingCode.unitNeighbors x i0)).card ≤ 36 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := EncodingCode.unitNeighbors_card_le x i0
        rw [EncodingCode.unitNeighborBound, numChains_eq] at this
        omega
      gcongr
      exact_mod_cast hcard

end leanSphincs.V2
