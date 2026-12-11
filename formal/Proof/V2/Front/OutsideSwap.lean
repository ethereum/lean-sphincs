module

public import Proof.V2.Front.World
public import Proof.V2.Front.Bad0
public import Proof.V2.Front.Swap
public import Proof.V2.Front.Interface
public import Proof.Reduction.SeedElimination

@[expose] public section

/-!
# Swapping an unread outside cell

The eager world's sample answers a short input off the hidden graph from its outside table `ω.outside`. This file
swaps two values `u`, `u'` of that table at one short input `y` (`Sample.swapOutside y u u'`, an involution) and shows
that the posterior of the front-end game does not see the swap as long as the history and the sample's key leave the
cell unread.

- `prior_swapOutside`: the prior is invariant (the outside table is uniform and independent of the rest).
- `weight_swapOutside`: the posterior weight `weight s` is invariant at every sample with `OutsideUnread ω s.hist y`.
  `OutsideUnread` asks that `y` is no honest encoding input of the sample's keys (`EncFree`: the prepared counter
  searches and the signer's encodings read only these), that no hash query of the history asked `y`, and that no
  signature of the history digests at `y` on its scan up to its randomizer (`EntryAvoids`). A signature reads the
  outside table at message-digest inputs, so a digest input of a signed scan is never an unread cell.
- `tsum_outsideUnread_truncate_mem_le`: the posterior mass of the unread samples whose cell truncates into a set of
  at most `k` digests (itself invariant under the swap) is at most `k ν` of the total mass.
- `post_map_le_of_outside`: the same bound for a posterior pushforward whose bad value forces such a hit.

The signer's scan on a fixed oracle is `signLoopOut`; `signLoopOut_eq_iff_of_inScan` is the statement that it reads
only the honest encodings and its scan (`Visited`, `InScan`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

/-! ## Uniform cells -/

section Generic

variable {Ω V : Type} [Fintype V] [DecidableEq V]

/-- A cell that every swap of two values moves between them, under a weight the swaps preserve, has the same
mass at every value: the total over the number of values. -/
theorem cellMass_eq_div_card_univ (w : Ω → ℝ≥0∞) (cell : Ω → V) (τ : V → V → Ω ≃ Ω)
    (hw : ∀ u u' ω, w (τ u u' ω) = w ω) (hc : ∀ u u' ω, cell (τ u u' ω) = u' ↔ cell ω = u) (u : V) :
    cellMass w cell u = (∑' ω, w ω) / Fintype.card V := by
  have h := cellMass_eq_div_card w cell Finset.univ ⟨u, Finset.mem_univ u⟩
    (fun v _ v' _ => tsum_ite_eq_of_swap w cell v v' (τ v v') (hw v v') (hc v v'))
    (fun v hv => absurd (Finset.mem_univ v) hv) (Finset.mem_univ u)
  rwa [Finset.card_univ] at h

/-- The weight of the samples whose cell lies in a swap-invariant set `S ω` is the weight times `|S ω|`, over the
number of values. -/
theorem tsum_cell_mem_eq (w : Ω → ℝ≥0∞) (cell : Ω → V) (S : Ω → Finset V) (τ : V → V → Ω ≃ Ω)
    (hw : ∀ u u' ω, w (τ u u' ω) = w ω) (hc : ∀ u u' ω, cell (τ u u' ω) = u' ↔ cell ω = u)
    (hS : ∀ u u' ω, S (τ u u' ω) = S ω) :
    ∑' ω, (if cell ω ∈ S ω then w ω else 0) = (∑' ω, (S ω).card * w ω) / Fintype.card V := by
  let wu : V → Ω → ℝ≥0∞ := fun u ω => if u ∈ S ω then w ω else 0
  have hwu : ∀ v u u' ω, wu v (τ u u' ω) = wu v ω := fun v u u' ω => by simp only [wu, hS, hw]
  have h1 : ∀ ω, (if cell ω ∈ S ω then w ω else 0) = ∑ u, if cell ω = u then wu u ω else 0 := fun ω => by
    rw [Finset.sum_ite_eq Finset.univ (cell ω) (fun u => wu u ω), ite_eq_left (Finset.mem_univ _)]
  have h2 : ∀ ω, ((S ω).card : ℝ≥0∞) * w ω = ∑ u, wu u ω := fun ω => by
    simp only [wu]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1, h2]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ENNReal.div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := cellMass_eq_div_card_univ (wu u) cell τ (hwu u) hc u
  unfold cellMass at h
  rw [h, ENNReal.div_eq_inv_mul]

end Generic

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## The swap -/

/-- The outside table with the values `u` and `u'` swapped at the short input `y`. -/
noncomputable def outsideSwapT (y : Eager.ShortIn) (u u' : HashOutput) (T : Eager.Table) : Eager.Table :=
  Function.update T y (Equiv.swap u u' (T y))

theorem outsideSwapT_involutive (y : Eager.ShortIn) (u u' : HashOutput) :
    Function.Involutive (outsideSwapT y u u') := fun T => by
  simp [outsideSwapT]

/-- The sample with the values `u` and `u'` of its outside table swapped at the short input `y`. -/
noncomputable def Sample.swapOutside (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample) : Sample :=
  { ω with outside := outsideSwapT y u u' ω.outside }

theorem Sample.swapOutside_involutive (y : Eager.ShortIn) (u u' : HashOutput) :
    Function.Involutive (Sample.swapOutside y u u') := fun ω => by
  cases ω
  simp only [Sample.swapOutside, outsideSwapT_involutive y u u' _]

/-- The uniform law is invariant under a permutation. -/
theorem unif_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) : (unif α).map e = unif α := by
  ext a
  rw [PMF.map_apply]
  have : ∀ b, (a = e b) ↔ (b = e.symm a) := fun b => by rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  rw [tsum_ite_eq]
  rfl

/-- **The prior is invariant** under a swap of an outside cell. -/
theorem prior_map_swapOutside (y : Eager.ShortIn) (u u' : HashOutput) :
    prior.map (Sample.swapOutside y u u') = prior := by
  let σ : Eager.Table ≃ Eager.Table := (outsideSwapT_involutive y u u').toPerm _
  unfold prior
  rw [PMF.map_bind]; refine congrArg _ (funext fun k => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun fx => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun h => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun r => ?_)
  rw [PMF.map_bind]
  conv_rhs => rw [← unif_map_equiv σ, PMF.bind_map]
  refine congrArg _ (funext fun o => ?_)
  rw [PMF.map_comp]
  rfl

theorem prior_swapOutside (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample) :
    prior (Sample.swapOutside y u u' ω) = prior ω := by
  conv_lhs => rw [← prior_map_swapOutside y u u']
  rw [PMF.map_apply]
  have hinj := (Sample.swapOutside_involutive y u u').injective
  simp only [hinj.eq_iff]
  exact (tsum_eq_single ω (fun b hb => ite_eq_right (Ne.symm hb))).trans (ite_eq_left rfl)

section SwapFields

variable (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample)

@[simp] theorem Sample.swapOutside_keyOutput : (ω.swapOutside y u u').keyOutput = ω.keyOutput := rfl
@[simp] theorem Sample.swapOutside_fixed : (ω.swapOutside y u u').fixed = ω.fixed := rfl
@[simp] theorem Sample.swapOutside_highs : (ω.swapOutside y u u').highs = ω.highs := rfl
@[simp] theorem Sample.swapOutside_remaining : (ω.swapOutside y u u').remaining = ω.remaining := rfl
@[simp] theorem Sample.swapOutside_table : (ω.swapOutside y u u').table = ω.table := rfl
@[simp] theorem Sample.swapOutside_parameter : (ω.swapOutside y u u').parameter = ω.parameter := rfl
@[simp] theorem Sample.swapOutside_data : (ω.swapOutside y u u').data = ω.data := rfl

theorem Sample.swapOutside_outside_self :
    (ω.swapOutside y u u').outside y = Equiv.swap u u' (ω.outside y) := Function.update_self _ _ _

theorem Sample.swapOutside_outside_ne {z : Eager.ShortIn} (hz : z ≠ y) :
    (ω.swapOutside y u u').outside z = ω.outside z := Function.update_of_ne hz _ _

theorem Sample.swapOutside_outside_eq_iff :
    (ω.swapOutside y u u').outside y = u' ↔ ω.outside y = u := by
  rw [Sample.swapOutside_outside_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

end SwapFields

/-! ## Answers off the cell -/

/-- The hidden graph's answer at `z` reads the outside oracle only at `z`. -/
theorem answer_congr_at (P : PublicParameter) (active : Address → Prop) (table : HiddenGraph.Table)
    (high : Address → Prefix.High) (label : Index → FTree → PairIndex → HashOutput)
    (F F' : HashInput → HashOutput) (z : HashInput) (h : F z = F' z) :
    HiddenGraph.answer P active table high label F z = HiddenGraph.answer P active table high label F' z := by
  unfold HiddenGraph.answer
  rw [h]

/-- A swap at `y` changes no answer off `y`. -/
theorem Sample.answerFn_swapOutside (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample) (z : HashInput)
    (hz : z ≠ y.1) : (ω.swapOutside y u u').answerFn z = ω.answerFn z := by
  unfold Sample.answerFn
  refine answer_congr_at _ _ _ _ _ _ _ z ?_
  simp only [outsideFn, Eager.extend, Sample.swapOutside_keyOutput, Sample.swapOutside_highs,
    Sample.swapOutside_remaining, Sample.swapOutside_fixed]
  by_cases hs : Short.IsShort z
  · simp only [hs, ↓reduceDIte]
    rw [Sample.swapOutside_outside_ne y u u' ω (fun h => hz (congrArg Subtype.val h))]
  · simp only [hs, ↓reduceDIte]

/-! ## The signer on a fixed oracle -/

/-- The signer's scan on a fixed oracle. -/
noncomputable def signLoopOut (f : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData)
    (table : HiddenGraph.Table) (m : Message) : ℕ → Randomness → Option Signature
  | 0, _ => none
  | n + 1, R =>
      if Landed (Concrete.blockIndex (f (messageDigestInput P data.root m R))) then
        GraphView.assembled f P data table m R
      else signLoopOut f P data table m n (R + 1)

/-- The signer's scan run on a fixed oracle is deterministic, with output `signLoopOut`. -/
theorem run_fixedCostSource_signLoop (f : HashInput → HashOutput) (P : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message) :
    ∀ (n : ℕ) (R : Randomness), ∃ c,
      (simulateQ (GraphView.fixedCostSource f table) (GraphView.signCostSourceLoop P data m n R)).run =
        PMF.pure (signLoopOut f P data table m n R, c)
  | 0, R => ⟨_, rfl⟩
  | n + 1, R => by
      simp only [GraphView.signCostSourceLoop, simulateQ_bind, GraphView.fixedCostSource_lift_hash,
        GraphView.fixedWorldCost_lift_hash, WriterT.run_bind, WriterT.run_mk]
      rw [← PMF.monad_pure_eq_pure, pure_bind]
      have hev : evalWithAnswerFn f (Concrete.messageDigestCall P data.root m R : OracleComp HashSpec HashOutput) =
          f (messageDigestInput P data.root m R) := rfl
      simp only [hev, signLoopOut]
      split_ifs with hl
      · rw [GraphView.fixed_finishCostSource, WriterT.run_mk]
        exact ⟨Multiplicative.ofAdd (Prefix.hashCalls f (Concrete.messageDigestCall P data.root m R)) *
          Multiplicative.ofAdd (GraphView.finishHashCost f P data m R), by
            rw [← PMF.monad_pure_eq_pure, map_pure]; rfl⟩
      · obtain ⟨c, hc⟩ := run_fixedCostSource_signLoop f P data table m n (R + 1)
        rw [hc]
        exact ⟨Multiplicative.ofAdd (Prefix.hashCalls f (Concrete.messageDigestCall P data.root m R)) * c, by
          rw [← PMF.monad_pure_eq_pure, map_pure]; rfl⟩

/-- The sample's signer is the point law of its scan on the sample's oracle. -/
theorem Sample.signAt_eq (ω : Sample) (m : Message) (R0 : Randomness) :
    ω.signAt m R0 = PMF.pure (signLoopOut ω.answerFn ω.parameter ω.data ω.table m digestAttemptLimit R0) := by
  unfold Sample.signAt
  rw [← QueryImpl.fst_map_run_simulateQ_withAddCost (Stop.fixedCostPMF _ _) HiddenCost.sourceCost]
  obtain ⟨c, hc⟩ := run_fixedCostSource_signLoop ω.answerFn ω.parameter ω.data ω.table m digestAttemptLimit R0
  change Prod.fst <$> (simulateQ (GraphView.fixedCostSource _ _) _).run = _
  rw [hc, ← PMF.monad_pure_eq_pure, map_pure]
  rfl

/-- The counter search reads the oracle only at its encoding inputs. -/
theorem firstEncoding_congr (f g : HashInput → HashOutput) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (msg : HashInput)
    (h : ∀ c, f (Completeness.encodeInput P lay tree leaf msg c) =
      g (Completeness.encodeInput P lay tree leaf msg c)) :
    ∀ n c, Prefix.firstEncoding f P lay tree leaf msg n c = Prefix.firstEncoding g P lay tree leaf msg n c
  | 0, _ => rfl
  | n + 1, c => by
      have hev : ∀ f' : HashInput → HashOutput, evalWithAnswerFn f' (Concrete.encode P lay tree leaf msg
          (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) =
            TargetSum.decodeOutput (f' (Completeness.encodeInput P lay tree leaf msg c)) := fun _ => rfl
      simp only [Prefix.firstEncoding, hev, h c, firstEncoding_congr f g P lay tree leaf msg h n (c + 1)]

/-- The assembled signature reads the oracle only at the honest encodings and at its digest input. -/
theorem assembled_congr (f g : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData)
    (table : HiddenGraph.Table) (m : Message) (R : Randomness)
    (hE : ∀ (key : Concrete.OtsKey) c, f (Completeness.encodeInput P key.1 key.2.1 key.2.2
      (keyMessages data key) c) = g (Completeness.encodeInput P key.1 key.2.1 key.2.2 (keyMessages data key) c))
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
      exact firstEncoding_congr f g P lay _ _ _ (fun c => hE (lay, _, _) c) _ _
  unfold GraphView.assembled
  simp only [hdig, henc]

theorem assembled_randomness {f : HashInput → HashOutput} {P : PublicParameter} {data : GraphView.PublicData}
    {table : HiddenGraph.Table} {m : Message} {R : Randomness} {s : Signature}
    (h : GraphView.assembled f P data table m R = some s) : s.randomness = R := by
  unfold GraphView.assembled at h
  obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-! ## Scans -/

/-- The randomizers that a scan from `R0` reads within `n` attempts: up to and including the first that lands. -/
def Visited (lands : Randomness → Prop) : ℕ → Randomness → Randomness → Prop
  | 0, _, _ => False
  | n + 1, R0, R => R = R0 ∨ (¬ lands R0 ∧ Visited lands n (R0 + 1) R)

/-- `R` is visited by a scan of at most `n` attempts from `R0` that stops at `stop` (`InScan` at any length). -/
def ScanIn (n : ℕ) (R0 : Randomness) (stop : Option Randomness) (R : Randomness) : Prop :=
  ∃ i < n, (succRand^[i]) R0 = R ∧ ∀ j < i, some ((succRand^[j]) R0) ≠ stop

theorem inScan_iff_scanIn (R0 : Randomness) (stop : Option Randomness) (R : Randomness) :
    InScan R0 stop R ↔ ScanIn digestAttemptLimit R0 stop R := Iff.rfl

theorem succRand_apply (R : Randomness) : succRand R = R + 1 := rfl

section Loop

variable (f : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData)
  (table : HiddenGraph.Table) (m : Message)

/-- The landing predicate of the scan on `m`. -/
def landsAt (R : Randomness) : Prop := Landed (Concrete.blockIndex (f (messageDigestInput P data.root m R)))

theorem signLoopOut_some_lands : ∀ (n : ℕ) (R0 : Randomness) (s : Signature),
    signLoopOut f P data table m n R0 = some s → landsAt f P data m s.randomness
  | 0, _, _, h => by cases h
  | n + 1, R0, s, h => by
      unfold signLoopOut at h
      split_ifs at h with hl
      · rw [assembled_randomness h]; exact hl
      · exact signLoopOut_some_lands n (R0 + 1) s h

theorem signLoopOut_of_not_lands (n : ℕ) (R0 : Randomness) (hl : ¬ landsAt f P data m R0) :
    signLoopOut f P data table m (n + 1) R0 = signLoopOut f P data table m n (R0 + 1) := by
  unfold landsAt at hl
  rw [signLoopOut, ite_eq_right hl]

/-- What the scan reads is within the scan up to its signature's randomizer. -/
theorem visited_scanIn : ∀ (n : ℕ) (R0 R : Randomness), Visited (landsAt f P data m) n R0 R →
    ScanIn n R0 ((signLoopOut f P data table m n R0).map Signature.randomness) R
  | 0, _, _, h => h.elim
  | n + 1, R0, R, h => by
      rcases h with rfl | ⟨hl, hv⟩
      · exact ⟨0, Nat.succ_pos _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · obtain ⟨i, hi, hiR, hjs⟩ := visited_scanIn n (R0 + 1) R hv
        rw [signLoopOut_of_not_lands f P data table m n R0 hl]
        refine ⟨i + 1, by omega, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, succRand_apply]; exact hiR
        · intro j hj
          cases j with
          | zero =>
              intro heq
              obtain ⟨s, hs, hsR⟩ := Option.map_eq_some_iff.1 heq.symm
              have hls := signLoopOut_some_lands f P data table m n (R0 + 1) s hs
              rw [hsR] at hls
              exact hl hls
          | succ j =>
              rw [Function.iterate_succ_apply, succRand_apply]
              exact hjs j (by omega)

end Loop

/-- **The signer reads only its scan and the honest encodings**: two oracles that agree there give the same
signature. -/
theorem signLoopOut_congr (f g : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData)
    (table : HiddenGraph.Table) (m : Message)
    (hE : ∀ (key : Concrete.OtsKey) c, f (Completeness.encodeInput P key.1 key.2.1 key.2.2
      (keyMessages data key) c) = g (Completeness.encodeInput P key.1 key.2.1 key.2.2 (keyMessages data key) c)) :
    ∀ (n : ℕ) (R0 : Randomness), (∀ R, Visited (landsAt f P data m) n R0 R →
      f (messageDigestInput P data.root m R) = g (messageDigestInput P data.root m R)) →
    signLoopOut f P data table m n R0 = signLoopOut g P data table m n R0
  | 0, _, _ => rfl
  | n + 1, R0, hV => by
      have h0 := hV R0 (Or.inl rfl)
      unfold signLoopOut
      rw [h0]
      split_ifs with hl
      · exact assembled_congr f g P data table m R0 hE h0
      · refine signLoopOut_congr f g P data table m hE n (R0 + 1) fun R hR => hV R (Or.inr ⟨?_, hR⟩)
        unfold landsAt; rw [h0]; exact hl

/-- The first landing of a scan is visited by it. -/
theorem scanFirst_visited (lands : Randomness → Prop) [DecidablePred lands] :
    ∀ (n : ℕ) (R0 R : Randomness), scanFirst lands n R0 = some R → Visited lands n R0 R
  | 0, _, _, h => by cases h
  | n + 1, R0, R, h => by
      unfold scanFirst at h
      split_ifs at h with hl
      · exact Or.inl (Option.some.inj h).symm
      · exact Or.inr ⟨hl, scanFirst_visited lands n (succRand R0) R h⟩

/-- Two landing predicates that agree on what a scan visits give the same first landing. -/
theorem scanFirst_congr (lands lands' : Randomness → Prop) [DecidablePred lands] [DecidablePred lands'] :
    ∀ (n : ℕ) (R0 : Randomness), (∀ R, Visited lands n R0 R → (lands R ↔ lands' R)) →
      scanFirst lands n R0 = scanFirst lands' n R0
  | 0, _, _ => rfl
  | n + 1, R0, h => by
      have h0 := h R0 (Or.inl rfl)
      unfold scanFirst
      by_cases hl : lands R0
      · rw [ite_eq_left hl, ite_eq_left (h0.1 hl)]
      · rw [ite_eq_right hl, ite_eq_right (fun h' => hl (h0.2 h'))]
        exact scanFirst_congr lands lands' n (succRand R0) fun R hR => h R (Or.inr ⟨hl, hR⟩)

/-- The ghost of a signature reads the sample's oracle only on the scan. -/
theorem ghostSign_congr (s : World) (m : Message) (ω ω' : Sample) (R0 : Randomness)
    (hP : ω'.parameter = ω.parameter) (hD : ω'.data = ω.data)
    (hA : ∀ R, Visited (landsAt ω.answerFn ω.parameter ω.data m) digestAttemptLimit R0 R →
      ω'.answerFn (messageDigestInput ω.parameter ω.data.root m R) =
        ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) :
    ghostSign s m ω' R0 = ghostSign s m ω R0 := by
  unfold ghostSign
  simp only [hP, hD]
  have hscan := scanFirst_congr (fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)))
    (fun R => LandsOut (ω'.answerFn (messageDigestInput ω.parameter ω.data.root m R))) digestAttemptLimit R0
    (fun R hR => by unfold LandsOut; rw [hA R hR])
  rw [← hscan]
  cases hs : scanFirst (fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)))
    digestAttemptLimit R0 with
  | none => rfl
  | some R =>
      have hR := hA R (scanFirst_visited _ digestAttemptLimit R0 R hs)
      simp only [hR]

/-- Two oracles that agree on the honest encodings and on the scan up to the randomizer of `sig` give the signature
`sig` together. -/
theorem signLoopOut_eq_iff_of_inScan (f g : HashInput → HashOutput) (P : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message) (R0 : Randomness)
    (sig : Option Signature)
    (hE : ∀ (key : Concrete.OtsKey) c, f (Completeness.encodeInput P key.1 key.2.1 key.2.2
      (keyMessages data key) c) = g (Completeness.encodeInput P key.1 key.2.1 key.2.2 (keyMessages data key) c))
    (hD : ∀ R, InScan R0 (sig.map Signature.randomness) R →
      f (messageDigestInput P data.root m R) = g (messageDigestInput P data.root m R)) :
    sig = signLoopOut f P data table m digestAttemptLimit R0 ↔
      sig = signLoopOut g P data table m digestAttemptLimit R0 := by
  constructor
  · intro h
    rw [h]
    refine signLoopOut_congr f g P data table m hE digestAttemptLimit R0 fun R hR => hD R ?_
    rw [inScan_iff_scanIn, h]
    exact visited_scanIn f P data table m digestAttemptLimit R0 R hR
  · intro h
    rw [h]
    refine signLoopOut_congr g f P data table m (fun key c => (hE key c).symm) digestAttemptLimit R0
      fun R hR => (hD R ?_).symm
    rw [inScan_iff_scanIn, h]
    exact visited_scanIn g P data table m digestAttemptLimit R0 R hR

/-! ## What the history reads -/

/-- `y` is none of the honest encoding inputs of the sample's keys (the prepared counter searches and the signer's
encodings read only these). -/
def EncFree (ω : Sample) (y : HashInput) : Prop :=
  ∀ (key : Concrete.OtsKey) (c : ℕ),
    Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) c ≠ y

/-- An entry of a history does not read the outside cell at `y`: a hash query elsewhere, a signature whose scan
(up to its randomizer) does not digest at `y`. -/
def EntryAvoids (ω : Sample) (y : HashInput) : Entry → Prop
  | ⟨.hash z, _⟩ => z ≠ y
  | ⟨.sign m, r⟩ => ∀ R, InScan r.1 (r.2.map Signature.randomness) R →
      messageDigestInput ω.parameter ω.data.root m R ≠ y
  | _ => True

/-- **The outside cell at `y` is unread** by the history and the sample's key. -/
def OutsideUnread (ω : Sample) (hist : List Entry) (y : HashInput) : Prop :=
  EncFree ω y ∧ ∀ e ∈ hist, EntryAvoids ω y e

section Invariance

variable (y : Eager.ShortIn) (u u' : HashOutput) (ω : Sample)

theorem outsideUnread_swapOutside (hist : List Entry) :
    OutsideUnread (ω.swapOutside y u u') hist y.1 ↔ OutsideUnread ω hist y.1 := Iff.rfl

/-- The prepared counter searches read only the honest encoding inputs, so a swap off them keeps them. -/
theorem Sample.prepared_swapOutside (hE : EncFree ω y.1) : (ω.swapOutside y u u').prepared = ω.prepared := by
  funext key
  have h : ∀ c, (ω.swapOutside y u u').answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2
      (keyMessages ω.data key) c) = ω.answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2
      (keyMessages ω.data key) c) := fun c => Sample.answerFn_swapOutside y u u' ω _ (hE key c)
  unfold Sample.prepared
  simp only [Sample.swapOutside_parameter, Sample.swapOutside_data, h]

theorem Sample.virt_swapOutside (hE : EncFree ω y.1) : (ω.swapOutside y u u').virt = ω.virt := by
  unfold Sample.virt
  rw [Sample.prepared_swapOutside y u u' ω hE]
  rfl

/-- The signer's answer law: the uniform start, then the scan's signature. -/
theorem Sample.signAns_apply (m : Message) (R0 : Randomness) (sig : Option Signature) :
    ω.signAns m (R0, sig) = unif Randomness R0 *
      (if sig = signLoopOut ω.answerFn ω.parameter ω.data ω.table m digestAttemptLimit R0 then 1 else 0) := by
  unfold Sample.signAns
  rw [PMF.bind_apply, tsum_eq_single R0]
  · simp only [Sample.signAt_eq, PMF.pure_map, PMF.pure_apply, Prod.mk.injEq, true_and]
  · intro R hR
    simp only [Sample.signAt_eq, PMF.pure_map, PMF.pure_apply, Prod.mk.injEq]
    rw [ite_eq_right fun h => hR h.1.symm, mul_zero]

/-- A swap at a cell that no honest encoding and no digest of the scan reads keeps the signer's answer law. -/
theorem Sample.signAns_swapOutside (hE : EncFree ω y.1) (m : Message) (R0 : Randomness)
    (sig : Option Signature)
    (hS : ∀ R, InScan R0 (sig.map Signature.randomness) R →
      messageDigestInput ω.parameter ω.data.root m R ≠ y.1) :
    (ω.swapOutside y u u').signAns m (R0, sig) = ω.signAns m (R0, sig) := by
  rw [Sample.signAns_apply, Sample.signAns_apply]
  change (unif Randomness R0 * (if sig = signLoopOut (ω.swapOutside y u u').answerFn ω.parameter ω.data ω.table m
    digestAttemptLimit R0 then 1 else 0)) = _
  have hEnc : ∀ (key : Concrete.OtsKey) c,
      ω.answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) c) =
        (ω.swapOutside y u u').answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2
          (keyMessages ω.data key) c) := fun key c =>
    (Sample.answerFn_swapOutside y u u' ω _ (hE key c)).symm
  have hagree : ∀ R, InScan R0 (sig.map Signature.randomness) R →
      ω.answerFn (messageDigestInput ω.parameter ω.data.root m R) =
        (ω.swapOutside y u u').answerFn (messageDigestInput ω.parameter ω.data.root m R) := fun R hR =>
    (Sample.answerFn_swapOutside y u u' ω _ (hS R hR)).symm
  have hiff := signLoopOut_eq_iff_of_inScan ω.answerFn (ω.swapOutside y u u').answerFn ω.parameter ω.data
    ω.table m R0 sig hEnc hagree
  by_cases ha : sig = signLoopOut ω.answerFn ω.parameter ω.data ω.table m digestAttemptLimit R0
  · rw [ite_eq_left (hiff.1 ha), ite_eq_left ha]
  · rw [ite_eq_right (fun hb => ha (hiff.2 hb)), ite_eq_right ha]

/-- The hazard successor of a hash query reads the sample off the outside table only (and the prepared searches). -/
theorem ghostHash_congr (v : Virt) (s : World) (z : HashInput) (ω ω' : Sample) (ans : HashOutput)
    (hk : ω'.keyOutput = ω.keyOutput) (hf : ω'.fixed = ω.fixed) (hh : ω'.highs = ω.highs)
    (hr : ω'.remaining = ω.remaining) (ht : ω'.table = ω.table) (hp : ω'.prepared = ω.prepared) :
    ghostHash v s z ω' ans = ghostHash v s z ω ans := by
  unfold ghostHash
  rw [hk, hf, hh, hr, ht, hp]

/-- A message signed before in the history is a repeat. -/
theorem classifyCore_sign_of_prevSign (s : World) (m : Message) (r : Randomness × Option Signature)
    (h : prevSign m s.hist = some r) : (classifyCore s (.sign m)).Trivial := by
  unfold StepClass.Trivial
  simp only [classifyCore]
  split
  · exact Or.inr (Or.inr rfl)
  · rw [ite_eq_left (Or.inr (Or.inr (by rw [h]; rfl)))]
    exact Or.inr (Or.inr rfl)

/-- A swap at a cell that an entry does not read keeps the entry's answer probability. -/
theorem ansAt_swapOutside (hE : EncFree ω y.1) (s : World) (e : Entry) (hA : EntryAvoids ω y.1 e) :
    s.ansAt (ω.swapOutside y u u') e.1 e.2 = s.ansAt ω e.1 e.2 := by
  obtain ⟨a, ans⟩ := e
  cases a with
  | keygen =>
      change PMF.pure (ω.swapOutside y u u').virt ans = PMF.pure ω.virt ans
      rw [Sample.virt_swapOutside y u u' ω hE]
  | draw n => rfl
  | hash z =>
      change PMF.pure ((ω.swapOutside y u u').answerFn z) ans = PMF.pure (ω.answerFn z) ans
      rw [Sample.answerFn_swapOutside y u u' ω z hA]
  | sign m =>
      dsimp only [World.ansAt]
      split
      · rfl
      · exact Sample.signAns_swapOutside y u u' ω hE m ans.1 ans.2 hA
  | halt b => rfl

/-- A swap at a cell that an entry does not read keeps the ghost after the entry. -/
theorem ghostNext_swapOutside (hE : EncFree ω y.1) (s : World) (e : Entry) (hA : EntryAvoids ω y.1 e)
    (hne : s.ansAt ω e.1 e.2 ≠ 0) : ghostNext s e.1 (ω.swapOutside y u u') e.2 = ghostNext s e.1 ω e.2 := by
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
        · exact ghostHash_congr _ _ _ _ _ _ rfl rfl rfl rfl rfl (Sample.prepared_swapOutside y u u' ω hE)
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
theorem runFrom_swapOutside (hE : EncFree ω y.1) :
    ∀ (s0 : World) (l : List Entry), (∀ e ∈ l, EntryAvoids ω y.1 e) →
    (runFrom (ω.swapOutside y u u') s0 l).2 = (runFrom ω s0 l).2 ∧
      ((runFrom ω s0 l).2 ≠ 0 → (runFrom (ω.swapOutside y u u') s0 l).1 = (runFrom ω s0 l).1)
  | _, [], _ => ⟨rfl, fun _ => rfl⟩
  | s0, e :: rest, h => by
      have hA := h e List.mem_cons_self
      have hrest : ∀ e' ∈ rest, EntryAvoids ω y.1 e' := fun e' he' => h e' (List.mem_cons_of_mem _ he')
      have hans := ansAt_swapOutside y u u' ω hE s0 e hA
      simp only [runFrom, hans]
      by_cases hz : (if s0.Live e.1 then s0.ansAt ω e.1 e.2 else 0) = 0
      · rw [hz, zero_mul, zero_mul]
        exact ⟨rfl, fun h0 => absurd rfl h0⟩
      · have hne : s0.ansAt ω e.1 e.2 ≠ 0 := by
          intro h0
          apply hz
          split_ifs <;> simp [h0]
        have hext : s0.extend e.1 (ω.swapOutside y u u') e.2 = s0.extend e.1 ω e.2 := by
          simp only [World.extend, ghostNext_swapOutside y u u' ω hE s0 e hA hne]
        rw [hext]
        obtain ⟨ih1, ih2⟩ := runFrom_swapOutside hE (s0.extend e.1 ω e.2) rest hrest
        refine ⟨by rw [ih1], fun h0 => ih2 fun h1 => h0 ?_⟩
        rw [h1, mul_zero]

/-- **The posterior weight is invariant** under a swap of an unread outside cell. -/
theorem weight_swapOutside (s : World) (h : OutsideUnread ω s.hist y.1) :
    weight s (ω.swapOutside y u u') = weight s ω := by
  unfold weight replay lik
  obtain ⟨h1, h2⟩ := runFrom_swapOutside y u u' ω h.1 World.init s.hist h.2
  rw [prior_swapOutside, h1]
  by_cases hz : (runFrom ω World.init s.hist).2 = 0
  · simp only [hz, mul_zero, ite_self]
  · rw [h2 hz]

end Invariance

/-! ## The law of an unread outside cell -/

/-- The hash outputs that truncate into `T` number `|T| 2^(256 − 144)`. -/
theorem card_filter_truncateHash_mem (T : Finset Digest) :
    (Finset.univ.filter fun h : HashOutput => truncateHash h ∈ T).card =
      T.card * 2 ^ (hashOutputBits - digestBits) := by
  let e := splitHashOutputEquiv digestBits digestBits_le_output
  have hset : (Finset.univ.filter fun h : HashOutput => truncateHash h ∈ T) =
      (T ×ˢ (Finset.univ : Finset (BitVec (hashOutputBits - digestBits)))).map e.symm.toEmbedding := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Equiv.symm_symm,
      Finset.mem_product, and_true]
    rfl
  rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_bitVec]

theorem nuE_eq : nuE = ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
  unfold nuE nu Security.HiddenDebt.spaceReal
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **An unread outside cell is uniform under the posterior**: the posterior weight of the samples whose cell at `y`
truncates into a target set of at most `k` digests (a set the swaps of that cell leave alone) is at most `k ν` times
the state's mass. -/
theorem tsum_outsideUnread_truncate_mem_le (s : World) (y : Eager.ShortIn) (T : Sample → Finset Digest)
    (hT : ∀ u u' ω, OutsideUnread ω s.hist y.1 → T (ω.swapOutside y u u') = T ω) (k : ℕ)
    (hk : ∀ ω, (T ω).card ≤ k) :
    ∑' ω, (if OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω then weight s ω else 0) ≤
      k * nuE * mass s := by
  let w : Sample → ℝ≥0∞ := fun ω => if OutsideUnread ω s.hist y.1 then weight s ω else 0
  let S : Sample → Finset HashOutput := fun ω =>
    if OutsideUnread ω s.hist y.1 then Finset.univ.filter fun h => truncateHash h ∈ T ω else ∅
  let τ : HashOutput → HashOutput → Sample ≃ Sample := fun u u' =>
    (Sample.swapOutside_involutive y u u').toPerm _
  have hw : ∀ u u' ω, w (τ u u' ω) = w ω := by
    intro u u' ω
    simp only [w, τ, Function.Involutive.coe_toPerm, outsideUnread_swapOutside]
    split_ifs with h
    · exact weight_swapOutside y u u' ω s h
    · rfl
  have hc : ∀ u u' ω,
      (fun ω : Sample => ω.outside y) (τ u u' ω) = u' ↔ (fun ω : Sample => ω.outside y) ω = u :=
    fun u u' ω => Sample.swapOutside_outside_eq_iff y u u' ω
  have hS : ∀ u u' ω, S (τ u u' ω) = S ω := by
    intro u u' ω
    simp only [S, τ, Function.Involutive.coe_toPerm, outsideUnread_swapOutside]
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
  calc ∑' ω, (if OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω then weight s ω else 0)
      = ∑' ω, (if ω.outside y ∈ S ω then w ω else 0) := by
        refine tsum_congr fun ω => ?_
        simp only [S, w]
        by_cases h : OutsideUnread ω s.hist y.1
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

/-! ## The posterior's key -/

/-- The bookkeeping part of a history is its key generation's answer. -/
theorem virtOf_mem : ∀ {l : List Entry} {v : Virt}, virtOf l = some v → (⟨.keygen, v⟩ : Entry) ∈ l
  | [], _, h => by cases h
  | ⟨a, x⟩ :: rest, v, h => by
      cases a with
      | keygen =>
          simp only [virtOf] at h
          obtain rfl : x = v := Option.some.inj h
          exact List.mem_cons_self
      | _ => exact List.mem_cons_of_mem _ (virtOf_mem h)

/-- A replay of positive likelihood answers key generation with the sample's bookkeeping part. -/
theorem runFrom_keygen (ω : Sample) : ∀ (s0 : World) (l : List Entry), (runFrom ω s0 l).2 ≠ 0 →
    ∀ v, (⟨.keygen, v⟩ : Entry) ∈ l → v = ω.virt
  | _, [], _, _, hv => absurd hv List.not_mem_nil
  | s0, e :: rest, h, v, hv => by
      simp only [runFrom] at h
      rcases List.mem_cons.1 hv with rfl | hv'
      · have h1 := left_ne_zero_of_mul h
        split_ifs at h1
        · exact (PMF.mem_support_pure_iff ω.virt v).1 h1
        · exact absurd rfl h1
      · exact runFrom_keygen ω _ rest (right_ne_zero_of_mul h) v hv'

/-- A sample of positive posterior weight answered key generation with its own bookkeeping part. -/
theorem virt_eq_of_weight_ne_zero {s : World} {ω : Sample} {v : Virt} (hv : virtOf s.hist = some v)
    (hw : weight s ω ≠ 0) : ω.virt = v := by
  unfold weight at hw
  split_ifs at hw
  · exact (runFrom_keygen ω World.init s.hist (right_ne_zero_of_mul hw) v (virtOf_mem hv)).symm
  · exact absurd rfl hw

/-- The outside cell at `y` is unread when `y` was not asked, is no honest encoding input of the key and digests no
randomizer of a signed scan. -/
theorem outsideUnread_of (s : World) (ω : Sample) (y : HashInput) (hask : ¬ s.Asked y)
    (hD : ∀ m R, messageDigestInput ω.parameter ω.data.root m R = y → ¬ s.InSignedScan m R)
    (hE : ∀ (key : Concrete.OtsKey) payload,
      tweakableHashInput ω.parameter (.encoding key.1 key.2.1 key.2.2) payload ≠ y) :
    OutsideUnread ω s.hist y := by
  refine ⟨fun key c => hE key _, fun e he => ?_⟩
  obtain ⟨a, x⟩ := e
  cases a with
  | hash z =>
      intro hz
      exact hask ⟨_, he, by rw [hz]⟩
  | sign m =>
      obtain ⟨R0, sig⟩ := x
      intro R hR heq
      exact hD m R heq ⟨R0, sig, he, hR⟩
  | _ => trivial

/-! ## Bad mass at an unread cell -/

/-- **A probe that is bad only when an unread outside cell hits a target** of at most `k` digests has bad mass at
most `k ν` under the posterior. -/
theorem post_map_le_of_outside (s : World) (h0 : mass s ≠ 0) (G : Sample → HState) (b : HState)
    (y : Eager.ShortIn) (T : Sample → Finset Digest)
    (hT : ∀ u u' ω, OutsideUnread ω s.hist y.1 → T (ω.swapOutside y u u') = T ω) (k : ℕ)
    (hk : ∀ ω, (T ω).card ≤ k)
    (himp : ∀ ω, weight s ω ≠ 0 → G ω = b →
      OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω) :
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
          (tsum_outsideUnread_truncate_mem_le s y T hT k hk)) (by positivity)
        by_cases hw : weight s ω = 0
        · simp [hw]
        · by_cases hg : G ω = b
          · rw [ite_eq_left hg, ite_eq_left (himp ω hw hg)]
          · rw [ite_eq_right hg]
            exact zero_le
    _ = k * nuE := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 (mass_ne_top s), mul_one]

end leanSphincs.V2
