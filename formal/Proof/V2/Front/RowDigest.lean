module

public import Proof.V2.Front.RowHitOnly
public import Proof.Scheme.DigestView

@[expose] public section

/-!
# The fresh digest row (P1A §3.7)

A hash query at a fresh message digest `(m, R)` reads the outside cell `digestShort` of the sample: at every
message-digest input the sample's answer is its outside table (`Sample.answerFn_digestInput`). Under the posterior
of the front end's game that cell is unread (P1A L3.2(b)): no earlier query asked it (the step is unasked), no earlier
signature's scan digested there (`(m, R)` is not in a signed scan, `DigestPathInv`), and no honest encoding reads a
digest input. So the cell is uniform under the posterior (`post_map_outside`), its kept view lands with probability
`λ` and is then uniform (`unif_map_viewOf`), and the ghost's successor has exactly the law `digestLaw`
(`kernelRow_digest_of`).

The file also carries the path invariant `DigestPathInv` of the ghost's digest cache and signed set along a replayed
history, and the weighted form `tsum_mul_outside` of the uniformity of an unread cell, which the sign row reuses.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

/-! ## Uniform laws -/

theorem unif_apply' {α : Type} [Fintype α] [Nonempty α] (a : α) : unif α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ _

/-- The image of a uniform law under an equivalence is uniform. -/
theorem unif_map_of_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (unif α).map e = unif β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => by
    rw [ite_eq_right fun h => ha (by rw [h, Equiv.symm_apply_apply])]]
  rw [ite_eq_left (Equiv.apply_symm_apply e b).symm, unif_apply', unif_apply', Fintype.card_congr e]

/-- The first marginal of a uniform pair is uniform. -/
theorem unif_map_fst {β γ : Type} [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] :
    (unif (β × γ)).map Prod.fst = unif β := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [unif_apply', Fintype.card_prod]
  rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Ne.symm hb']) (by simp)]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  rw [ENNReal.mul_inv (Or.inl hb) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm (Fintype.card β : ℝ≥0∞)⁻¹,
    ← mul_assoc, ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]

/-- Two laws on `Option α` that agree on every `some a` are equal. -/
theorem PMF.ext_option {α : Type} {p q : PMF (Option α)} (h : ∀ a, p (some a) = q (some a)) : p = q := by
  have hs : ∀ r : PMF (Option α), r none + ∑' o, (if o = none then 0 else r o) = 1 := fun r => by
    have h := tsum_eq_add_tsum_ite (f := fun o => r o) none
    rw [r.tsum_coe] at h
    convert h.symm
  have hrest : ∑' o, (if o = none then 0 else p o) = ∑' o, (if o = none then 0 else q o) :=
    tsum_congr fun o => by cases o <;> simp [h]
  have hfin : ∑' o, (if o = none then 0 else q o) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top ((le_add_self).trans (hs q).le)
  have hn : p none = q none := by
    have h1 := hs p
    rw [hrest, ← hs q] at h1
    exact (ENNReal.add_left_inj hfin).1 h1
  ext o
  cases o with
  | none => exact hn
  | some a => exact h a

/-- The image of a law under `some`, at `some a`. -/
theorem PMF.map_some_apply {α : Type} (μ : PMF α) (a : α) : (μ.map some) (some a) = μ a := by
  rw [PMF.map_apply, tsum_eq_single a fun b hb => by rw [ite_eq_right fun h => hb (Option.some.inj h).symm]]
  rw [ite_eq_left rfl]

/-- The law of the bind of a Bernoulli law. -/
theorem bern_bind_apply {β : Type} (p : ℝ≥0∞) (hp : p ≤ 1) (k : Bool → PMF β) (b : β) :
    ((bern p hp).bind k) b = p * k true b + (1 - p) * k false b := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bern, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false]

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## The kept view of a uniform digest output (P1A §3.7) -/

/-- The digest of a uniform digest output is uniform. -/
theorem unif_map_digestOfOutput : (unif HashOutput).map digestOfOutput = unif MessageDigest := by
  have hle : messageDigestBits ≤ hashOutputBits := by
    have h := messageDigestBits_le
    rwa [digestCalls_eq_one, mul_one] at h
  have h : digestOfOutput = Prod.fst ∘ splitHashOutputEquiv messageDigestBits hle := by
    funext h
    simp only [Function.comp, splitHashOutputEquiv, Equiv.ofBijective_apply, splitHashOutput, digestOfOutput,
      BitVec.extractLsb', Nat.shiftRight_zero]
  rw [h, ← PMF.map_comp, unif_map_of_equiv, unif_map_fst]

/-- The full view (index and leaves) of a uniform digest is uniform (`Concrete.digestSplit_bijective`). -/
theorem unif_map_fullDigestView :
    (unif MessageDigest).map Concrete.fullDigestView = unif (Index × (FTree → FLeaf)) := by
  have h : Concrete.fullDigestView =
      Prod.fst ∘ Equiv.ofBijective Concrete.digestSplit Concrete.digestSplit_bijective := rfl
  rw [h, ← PMF.map_comp, unif_map_of_equiv, unif_map_fst]

/-- A full view, kept when its index lands. -/
noncomputable def keepView (x : Index × (FTree → FLeaf)) : Option View := (instOpt x.1).map fun I => (I, x.2)

theorem viewOf_eq_keepView (h : HashOutput) :
    viewOf h = keepView (Concrete.fullDigestView (digestOfOutput h)) := rfl

/-- A kept instance as an index. -/
def Inst.toIndex (I : Inst) : Index :=
  ⟨I.val, lt_of_lt_of_le I.isLt (Nat.pow_le_pow_right (by norm_num) Params.subtreeHeight_le)⟩

theorem instOpt_eq_some_iff (i : Index) (I : Inst) : instOpt i = some I ↔ i = I.toIndex := by
  unfold instOpt
  split_ifs with h
  · rw [Option.some.injEq, Fin.ext_iff, Fin.ext_iff]
    rfl
  · refine ⟨fun h' => (by cases h'), fun hv => absurd ?_ h⟩
    show i.val / 2 ^ subtreeHeight = 0
    rw [hv]
    exact Nat.div_eq_of_lt I.isLt

theorem keepView_eq_some_iff (x : Index × (FTree → FLeaf)) (I : Inst) (l : FTree → FLeaf) :
    keepView x = some (I, l) ↔ x = (I.toIndex, l) := by
  obtain ⟨i, l'⟩ := x
  unfold keepView
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨J, hJ, hJl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hJl
    rw [(instOpt_eq_some_iff i J).1 hJ]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨I, (instOpt_eq_some_iff _ I).2 rfl, rfl⟩

/-- `λ` is the share of the kept instances among the indices. -/
theorem card_index_inv :
    (Fintype.card Index : ℝ≥0∞)⁻¹ = landE * (Fintype.card Inst : ℝ≥0∞)⁻¹ := by
  have hsplit : (2 : ℝ≥0∞) ^ totalHeight = 2 ^ (totalHeight - subtreeHeight) * 2 ^ subtreeHeight := by
    rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  have hland : landE = ((2 : ℝ≥0∞) ^ (totalHeight - subtreeHeight))⁻¹ := by
    unfold landE landNN
    rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [Fintype.card_fin, Fintype.card_fin, hland, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hsplit,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]

/-- The kept view of a uniform full view: it lands with probability `λ`, with a uniform kept view. -/
theorem unif_map_keepView : (unif (Index × (FTree → FLeaf))).map keepView =
    (bern landE landE_le_one).bind fun b => if b then (unif View).map some else PMF.pure none := by
  refine PMF.ext_option fun ⟨I, l⟩ => ?_
  rw [PMF.map_apply, tsum_eq_single (I.toIndex, l) fun x hx => by
    rw [ite_eq_right fun h => hx ((keepView_eq_some_iff x I l).1 h.symm)]]
  rw [ite_eq_left ((keepView_eq_some_iff _ I l).2 rfl).symm, bern_bind_apply]
  simp only [ite_true, Bool.false_eq_true, ite_false, PMF.map_some_apply, PMF.pure_apply, reduceCtorEq,
    mul_zero, add_zero, unif_apply', Fintype.card_prod]
  push_cast
  have hL : (Fintype.card (FTree → FLeaf) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hL),
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hL), card_index_inv, mul_assoc]

/-- **The kept view of a uniform digest output** (P1A §3.7; `Scheme.evalDist_fullDigestView_uniform`): it lands
with probability `λ`, and then its view is uniform. -/
theorem unif_map_viewOf : (unif HashOutput).map viewOf =
    (bern landE landE_le_one).bind fun b => if b then (unif View).map some else PMF.pure none := by
  have h : viewOf = keepView ∘ Concrete.fullDigestView ∘ digestOfOutput := rfl
  rw [h, ← PMF.map_comp, ← PMF.map_comp, unif_map_digestOfOutput, unif_map_fullDigestView, unif_map_keepView]

/-! ## Message-digest inputs -/

theorem digestInput_isShort (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    Short.IsShort (messageDigestInput P root m R) := by
  have hb := Short.bound_ge
  unfold Short.IsShort
  rw [messageDigestInput_length', hashBytes_eq]
  omega

/-- A message-digest input as a short input. -/
def digestShort (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) : Eager.ShortIn :=
  ⟨messageDigestInput P root m R, digestInput_isShort P root m R⟩

theorem pairInput_ne_digestInput (P P' : PublicParameter) (I : Index) (κ : FTree) (nd : PairIndex) (a b : Digest)
    (root : Digest) (m : Message) (R : Randomness) : pairInput P I κ nd a b ≠ messageDigestInput P' root m R := by
  intro h
  unfold pairInput at h
  have ha : (bytesLE hashBytes a).length = hashBytes := bytesLE_length hashBytes a
  have hb : (bytesLE hashBytes b).length = hashBytes := bytesLE_length hashBytes b
  exact messageDigestInput_ne_tweakable _ _ _ _ _ _ _ (by rw [List.length_append, ha, hb]; omega) h.symm

theorem encodeInput_ne_digestInput (P P' : PublicParameter) (key : Concrete.OtsKey) (data : GraphView.PublicData)
    (c : ℕ) (root : Digest) (m : Message) (R : Randomness) :
    Completeness.encodeInput P key.1 key.2.1 key.2.2 (keyMessages data key) c ≠ messageDigestInput P' root m R := by
  intro h
  unfold Completeness.encodeInput at h
  have hc : (bytesBE 4 (BitVec.ofNat counterBits c)).length = 4 := bytesBE_length 4 _
  exact messageDigestInput_ne_tweakable _ _ _ _ _ _ _
    (by rw [List.length_append, keyMessages_length, hc, hashBytes_eq]; omega) h.symm

/-- A message-digest input is no row, no pair and no structural input: the sample answers it from its outside
table. -/
theorem Sample.answerFn_digestInput (ω : Sample) (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) : ω.answerFn (messageDigestInput P root m R) = ω.outside (digestShort P root m R) := by
  have hpair : pairRow ω.parameter (pairLabel ω.remaining) (messageDigestInput P root m R) = none := by
    unfold pairRow
    rw [dite_eq_right]
    rintro ⟨x, hx⟩
    exact pairInput_ne_digestInput _ _ _ _ _ _ _ _ _ _ hx
  have hcache : structCache (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
      (splitAnswers ω.highs ω.remaining ω.fixed) (messageDigestInput P root m R) = none :=
    programGraphCache_empty_none _ _ _ _ _ _ fun position _ =>
      messageDigestInput_ne_tweakable _ _ _ _ _ _ _ (Graph.canonicalPayload_ne _ _ _ _)
  unfold Sample.answerFn HiddenGraph.answer
  rw [parse_digest_none]
  simp only [Option.elim]
  rw [HiddenRows.pairAnswer_of_pair_none _ _ _ hpair]
  simp only [Option.getD_none, outsideFn, Eager.extend]
  rw [hcache, Option.getD_none]
  simp only [digestInput_isShort, ↓reduceDIte]
  rfl

theorem pairOf_digestInput (v : Virt) (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    pairOf v (messageDigestInput P root m R) = none := by
  unfold pairOf
  rw [dite_eq_right]
  rintro ⟨x, hx⟩
  exact pairInput_ne_digestInput _ _ _ _ _ _ _ _ _ _ hx

theorem digestQ_digestInput (v : Virt) (m : Message) (R : Randomness) :
    digestQ v (messageDigestInput v.parameter v.data.root m R) = some (m, R) := by
  have hex : ∃ x : Message × Randomness, messageDigestInput v.parameter v.data.root x.1 x.2 =
      messageDigestInput v.parameter v.data.root m R := ⟨(m, R), rfl⟩
  unfold digestQ
  rw [dite_eq_left hex]
  obtain ⟨-, -, h1, h2⟩ := messageDigestInput_injective hex.choose_spec
  exact congrArg some (Prod.ext h1 h2)

/-- The site of a message-digest input under the key's parameter and root is its digest. -/
theorem hashCase_digestInput (v : Virt) (m : Message) (R : Randomness) :
    hashCase v (messageDigestInput v.parameter v.data.root m R) = .digest m R := by
  rw [hashCase, ite_eq_right (not_not.2 (digestInput_isShort _ _ _ _)), parse_digest_none, pairOf_digestInput,
    digestQ_digestInput]

/-- A digest site is a message-digest input under the key's parameter and root. -/
theorem eq_digestInput_of_hashCase {v : Virt} {y : HashInput} {m : Message} {R : Randomness}
    (h : hashCase v y = .digest m R) : y = messageDigestInput v.parameter v.data.root m R := by
  by_cases hs : Short.IsShort y
  swap
  · rw [hashCase, ite_eq_left hs] at h; cases h
  rcases hp : parse v.parameter candidateActive y with _ | ⟨addr, d⟩
  · rcases hq : pairOf v y with _ | ⟨I, κ, nd, a, b⟩
    · rcases hd : digestQ v y with _ | ⟨m', R'⟩
      · rcases he : encQ v y with _ | ⟨key, payload⟩
        · have h' : hashCase v y =
              if TargetAssignment.parseFields v.parameter y = none then .free else .structural := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
          rw [h'] at h
          split_ifs at h
        · have h' : hashCase v y = match v.prepared key with
              | some (c, x) => if HonestEnc v key c payload then .free else .encoding key x
              | none => .free := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
            rfl
          rw [h'] at h
          rcases hpr : v.prepared key with _ | ⟨c, x⟩
          · rw [hpr] at h; cases h
          · rw [hpr] at h
            dsimp only at h
            split_ifs at h
      · have h' : hashCase v y = .digest m' R' := by rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd]
        rw [h'] at h
        cases h
        unfold digestQ at hd
        split_ifs at hd with hex
        have hc := hex.choose_spec
        rw [Option.some.inj hd] at hc
        exact hc.symm
    · have h' : hashCase v y = match instOpt I with
          | some inst => .pair I nd (inst, κ, pairLeft nd) a b
          | none => .free := by
        rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq]
        rfl
      rw [h'] at h
      rcases hi : instOpt I with _ | inst <;> rw [hi] at h <;> cases h
  · cases addr with
    | chain lay tree leaf i j =>
        have h' : hashCase v y = match v.word (lay, tree, leaf) with
            | some x => .chain (lay, tree, leaf) i j d x
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rw [h'] at h
        rcases hw : v.word (lay, tree, leaf) with _ | x <;> rw [hw] at h <;> cases h
    | fleaf I κ t =>
        have h' : hashCase v y = match instOpt I with
            | some inst => .leaf I (inst, κ, t) d
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rw [h'] at h
        rcases hi : instOpt I with _ | inst <;> rw [hi] at h <;> cases h

/-! ## What the hazard successors do to the digest cache and the signed messages -/

/-- Off the digest sites, a hash query's hazard successor keeps the digest cache and the signed messages. -/
theorem ghostHash_cache_signed (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (h : ∀ m R, hashCase v y ≠ .digest m R) :
    (ghostHash v s y ω ans).cache = s.ghost.cache ∧ (ghostHash v s y ω ans).signed = s.ghost.signed := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t, d, -, -, hcase⟩ |
      ⟨I, nd, t, a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩
  · rw [ghostHash, hcase]
    exact ⟨rfl, rfl⟩
  · rw [ghostHash, hcase]
    dsimp only
    split <;> split_ifs <;> exact ⟨rfl, rfl⟩
  · rw [ghostHash, hcase]
    dsimp only
    split <;> split_ifs <;> exact ⟨rfl, rfl⟩
  · rw [ghostHash, hcase]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  · exact absurd hcase (h m R)
  · rw [ghostHash, hcase]
    dsimp only
    split
    · unfold encodingNext
      split_ifs
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · rw [ghostHash, hcase]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩

/-- A signature keeps the digest cache and signs its message. -/
theorem ghostSign_cache_signed (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).cache = s.ghost.cache ∧ (ghostSign s m ω R0).signed = insert m s.ghost.signed := by
  unfold ghostSign
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

theorem ghostNext_eq_of_trivial {s : World} {a : Act} (h : (classifyCore s a).Trivial) (ω : Sample) (ans : a.Ans) :
    ghostNext s a ω ans = s.ghost := by
  unfold ghostNext
  rw [ite_eq_left h]

/-- The answer of the first signing query on `m` is an entry of the history. -/
theorem mem_of_prevSign {m : Message} : ∀ {l : List Entry} {r : Randomness × Option Signature},
    prevSign m l = some r → (⟨.sign m, r⟩ : Entry) ∈ l
  | [], _, h => by cases h
  | ⟨.sign m', r'⟩ :: rest, r, h => by
      simp only [prevSign] at h
      split_ifs at h with hm
      · subst hm
        cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_prevSign h)
  | ⟨.keygen, _⟩ :: _, _, h => List.mem_cons_of_mem _ (mem_of_prevSign h)
  | ⟨.draw _, _⟩ :: _, _, h => List.mem_cons_of_mem _ (mem_of_prevSign h)
  | ⟨.hash _, _⟩ :: _, _, h => List.mem_cons_of_mem _ (mem_of_prevSign h)
  | ⟨.halt _, _⟩ :: _, _, h => List.mem_cons_of_mem _ (mem_of_prevSign h)

/-! ## The digest facts of a path -/

/-- The cache status that a digest output gives. -/
noncomputable def statusOf (h : HashOutput) : CacheStatus :=
  match viewOf h with
  | some w => .hit w
  | none => .miss

/-- The digest output of `(m, R)` at the sample, under its key. -/
noncomputable def Sample.digestAt (ω : Sample) (m : Message) (R : Randomness) : HashOutput :=
  ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)

/-- The digest facts of a path of the eager world (P1A §3.7): a signed message is in the ghost's signed set, a
cached digest has the sample's status, and an asked digest input of an unsigned message is cached. -/
structure DigestPathInv (ω : Sample) (S : World) : Prop where
  signed : ∀ m r, (⟨.sign m, r⟩ : Entry) ∈ S.hist → m ∈ S.ghost.signed
  cache : ∀ m R, S.ghost.cache m R = .fresh ∨ S.ghost.cache m R = statusOf (ω.digestAt m R)
  asked : ∀ m R, S.Asked (messageDigestInput ω.parameter ω.data.root m R) →
    m ∈ S.ghost.signed ∨ S.ghost.cache m R ≠ .fresh

theorem digestPathInv_init (ω : Sample) : DigestPathInv ω World.init where
  signed _ _ h := by simp [World.init] at h
  cache _ _ := Or.inl rfl
  asked _ _ h := by obtain ⟨_, h, _⟩ := h; simp [World.init] at h

theorem statusOf_ne_fresh (h : HashOutput) : statusOf h ≠ .fresh := by
  unfold statusOf
  split <;> exact fun h => by cases h

theorem asked_extend_iff (S : World) (a : Act) (ω : Sample) (ans : a.Ans) (y : HashInput) :
    (S.extend a ω ans).Asked y ↔ S.Asked y ∨ a = .hash y := by
  unfold World.Asked
  simp only [World.extend, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨e, he | rfl, hy⟩
    · exact Or.inl ⟨e, he, hy⟩
    · exact Or.inr hy
  · rintro (⟨e, he, hy⟩ | hy)
    · exact ⟨e, Or.inl he, hy⟩
    · exact ⟨_, Or.inr rfl, hy⟩

/-- The digest facts survive one more step of a path. -/
theorem DigestPathInv.extend {ω : Sample} (hω : ¬ ω.virt.Bad₀) {S : World} (hI : DigestPathInv ω S)
    (hV : ∀ v, virtOf S.hist = some v → v = ω.virt) (a : Act) (ans : a.Ans) (hL : S.Live a)
    (hans : S.ansAt ω a ans ≠ 0) : DigestPathInv ω (S.extend a ω ans) := by
  have hmem : ∀ e, e ∈ (S.extend a ω ans).hist ↔ e ∈ S.hist ∨ e = ⟨a, ans⟩ := fun e => by
    simp [World.extend]
  have htriv : (classifyCore S a).Trivial → (S.extend a ω ans).ghost = S.ghost := fun ht =>
    ghostNext_eq_of_trivial ht ω ans
  -- the steps whose class is trivial and that are no signature nor hash query
  have hkeep : (classifyCore S a).Trivial → (∀ m, ¬ a = .sign m) → (∀ y, ¬ a = .hash y) →
      DigestPathInv ω (S.extend a ω ans) := by
    intro ht hns hnh
    have hg := htriv ht
    refine ⟨fun m r h => ?_, fun m R => ?_, fun m R h => ?_⟩
    · rw [hg]
      rcases (hmem _).1 h with h | h
      · exact hI.signed m r h
      · exact absurd (congrArg Sigma.fst h).symm (hns m)
    · rw [hg]; exact hI.cache m R
    · rw [hg]
      rcases (asked_extend_iff S a ω ans _).1 h with h | h
      · exact hI.asked m R h
      · exact absurd h (hnh _)
  cases a with
  | keygen => exact hkeep (Or.inl rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  | draw n => exact hkeep (Or.inl rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  | halt b => exact hkeep (Or.inl rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  | hash y =>
      obtain ⟨v, hv⟩ : ∃ v, virtOf S.hist = some v := by
        rcases hL with h | h
        · cases h
        · exact Option.isSome_iff_exists.1 h
      obtain rfl := hV v hv
      have hans' : ans = ω.answerFn y := by
        have h : ans ∈ (S.ansAt ω (.hash y)).support := hans
        exact (PMF.mem_support_pure_iff (ω.answerFn y) ans).1 h
      subst hans'
      have hsig : ∀ m r, (⟨.sign m, r⟩ : Entry) ∈ (S.extend (.hash y) ω (ω.answerFn y)).hist →
          (⟨.sign m, r⟩ : Entry) ∈ S.hist := fun m r h => by
        rcases (hmem _).1 h with h | h
        · exact h
        · cases h
      by_cases ht : (classifyCore S (.hash y)).Trivial
      · have hg := htriv ht
        refine ⟨fun m r h => ?_, fun m R => ?_, fun m R h => ?_⟩
        · rw [hg]; exact hI.signed m r (hsig m r h)
        · rw [hg]; exact hI.cache m R
        · rw [hg]
          rcases (asked_extend_iff S _ ω _ _).1 h with h | h
          · exact hI.asked m R h
          · obtain rfl : y = messageDigestInput ω.parameter ω.data.root m R := Act.hash.inj h
            simp only [StepClass.Trivial, classifyCore, hv] at ht
            by_cases hc : ω.virt.Bad₀ ∨ S.Asked (messageDigestInput ω.parameter ω.data.root m R)
            · rcases hc with hc | hc
              · exact absurd hc hω
              · exact hI.asked m R hc
            · rw [ite_eq_right hc] at ht
              have hcase := hashCase_digestInput ω.virt m R
              rw [Sample.virt_parameter, Sample.virt_data] at hcase
              have hcl : classifyHash ω.virt S (messageDigestInput ω.parameter ω.data.root m R) =
                  if m ∈ S.ghost.signed ∧ S.InSignedScan m R then .free
                  else if S.ghost.cache m R = .fresh then .digest m R else .free := by
                rw [classifyHash, hcase]
              rw [hcl] at ht
              split_ifs at ht with h1 h2
              · exact Or.inl h1.1
              · rcases ht with ht | ht | ht <;> cases ht
              · exact Or.inr h2
      · have hg : (S.extend (.hash y) ω (ω.answerFn y)).ghost = ghostHash ω.virt S y ω (ω.answerFn y) :=
          ghostNext_hash S y ω.virt hv ht ω _
        by_cases hy : ∃ m0 R0, y = messageDigestInput ω.parameter ω.data.root m0 R0
        · obtain ⟨m0, R0, rfl⟩ := hy
          have hcase := hashCase_digestInput ω.virt m0 R0
          rw [Sample.virt_parameter, Sample.virt_data] at hcase
          have hcache : (S.extend (.hash (messageDigestInput ω.parameter ω.data.root m0 R0)) ω
                (ω.answerFn (messageDigestInput ω.parameter ω.data.root m0 R0))).ghost.cache =
                Function.update S.ghost.cache m0 (Function.update (S.ghost.cache m0) R0 (statusOf (ω.digestAt m0 R0)))
              ∧ (S.extend (.hash (messageDigestInput ω.parameter ω.data.root m0 R0)) ω
                (ω.answerFn (messageDigestInput ω.parameter ω.data.root m0 R0))).ghost.signed = S.ghost.signed := by
            rw [hg, ghostHash, hcase]
            dsimp only
            unfold statusOf Sample.digestAt
            split <;> rename_i hw <;> simp only [hw] <;> exact ⟨rfl, rfl⟩
          refine ⟨fun m r h => ?_, fun m R => ?_, fun m R h => ?_⟩
          · rw [hcache.2]; exact hI.signed m r (hsig m r h)
          · rw [hcache.1]
            by_cases hmR : m = m0 ∧ R = R0
            · obtain ⟨rfl, rfl⟩ := hmR
              simp
            · rw [Function.update_apply]
              split_ifs with hm
              · subst hm
                have hR : R ≠ R0 := fun hR => hmR ⟨rfl, hR⟩
                rw [Function.update_of_ne hR]
                exact hI.cache m R
              · exact hI.cache m R
          · rw [hcache.1, hcache.2]
            by_cases hmR : m = m0 ∧ R = R0
            · obtain ⟨rfl, rfl⟩ := hmR
              simp only [Function.update_self]
              exact Or.inr (statusOf_ne_fresh _)
            · rcases (asked_extend_iff S _ ω _ _).1 h with hA | hA
              · rw [Function.update_apply]
                split_ifs with hm
                · subst hm
                  have hR : R ≠ R0 := fun hR => hmR ⟨rfl, hR⟩
                  rw [Function.update_of_ne hR]
                  exact hI.asked m R hA
                · exact hI.asked m R hA
              · obtain ⟨-, -, h1, h2⟩ := messageDigestInput_injective (Act.hash.inj hA)
                exact absurd ⟨h1.symm, h2.symm⟩ hmR
        · have hnd : ∀ m R, hashCase ω.virt y ≠ .digest m R := fun m R hc => by
            have h := eq_digestInput_of_hashCase hc
            rw [Sample.virt_parameter, Sample.virt_data] at h
            exact hy ⟨m, R, h⟩
          have hcs := ghostHash_cache_signed ω.virt S y ω (ω.answerFn y) hnd
          rw [← hg] at hcs
          refine ⟨fun m r h => ?_, fun m R => ?_, fun m R h => ?_⟩
          · rw [hcs.2]; exact hI.signed m r (hsig m r h)
          · rw [hcs.1]; exact hI.cache m R
          · rw [hcs.1, hcs.2]
            rcases (asked_extend_iff S _ ω _ _).1 h with h | h
            · exact hI.asked m R h
            · exact absurd ⟨m, R, Act.hash.inj h⟩ hy
  | sign m =>
      obtain ⟨v, hv⟩ : ∃ v, virtOf S.hist = some v := by
        rcases hL with h | h
        · cases h
        · exact Option.isSome_iff_exists.1 h
      obtain rfl := hV v hv
      have hask : ∀ y, (S.extend (.sign m) ω ans).Asked y → S.Asked y := fun y h => by
        rcases (asked_extend_iff S _ ω _ _).1 h with h | h
        · exact h
        · cases h
      by_cases ht : (classifyCore S (.sign m)).Trivial
      · have hg := htriv ht
        refine ⟨fun m' r h => ?_, fun m' R => ?_, fun m' R h => ?_⟩
        · rw [hg]
          rcases (hmem _).1 h with h | h
          · exact hI.signed m' r h
          · obtain rfl : m' = m := Act.sign.inj (congrArg Sigma.fst h)
            simp only [StepClass.Trivial, classifyCore, hv] at ht
            by_cases hc : ω.virt.Bad₀ ∨ m' ∈ S.ghost.signed ∨ (prevSign m' S.hist).isSome
            · rcases hc with hc | hc | hc
              · exact absurd hc hω
              · exact hc
              · obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hc
                exact hI.signed m' r' (mem_of_prevSign hr')
            · rw [ite_eq_right hc] at ht
              rcases ht with ht | ht | ht <;> cases ht
        · rw [hg]; exact hI.cache m' R
        · rw [hg]; exact hI.asked m' R (hask _ h)
      · have hg : (S.extend (.sign m) ω ans).ghost = ghostSign S m ω ans.1 := by
          change ghostNext S (.sign m) ω ans = _
          unfold ghostNext
          rw [ite_eq_right ht]
        have hcs := ghostSign_cache_signed S m ω ans.1
        rw [← hg] at hcs
        refine ⟨fun m' r h => ?_, fun m' R => ?_, fun m' R h => ?_⟩
        · rw [hcs.2]
          rcases (hmem _).1 h with h | h
          · exact Finset.mem_insert_of_mem (hI.signed m' r h)
          · obtain rfl : m' = m := Act.sign.inj (congrArg Sigma.fst h)
            exact Finset.mem_insert_self _ _
        · rw [hcs.1]; exact hI.cache m' R
        · rw [hcs.1, hcs.2]
          rcases hI.asked m' R (hask _ h) with h | h
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · exact Or.inr h

/-- The digest facts along a path of nonzero likelihood. -/
theorem digestPathInv_runFrom (ω : Sample) (hω : ¬ ω.virt.Bad₀) (l : List Entry)
    (h : (runFrom ω World.init l).2 ≠ 0) : DigestPathInv ω (runFrom ω World.init l).1 := by
  induction l using List.reverseRecOn with
  | nil => exact digestPathInv_init ω
  | append_singleton l e ih =>
      rw [runFrom_append_single] at h ⊢
      dsimp only at h ⊢
      have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      have hL : (runFrom ω World.init l).1.Live e.1 := by
        by_contra hL
        rw [ite_eq_right hL] at h2
        exact h2 rfl
      rw [ite_eq_left hL] at h2
      have hhist : (runFrom ω World.init l).1.hist = l := by simpa [World.init] using runFrom_hist ω World.init l
      refine (ih h1).extend hω (fun v hv => ?_) e.1 e.2 hL h2
      rw [hhist] at hv
      exact runFrom_keygen ω World.init l h1 v (virtOf_mem hv)

/-- **The digest facts of the posterior**: at every sample of positive posterior weight without counter failure.
-/
theorem DigestPathInv.of_weight {s : World} {ω : Sample} (hw : weight s ω ≠ 0) (hω : ¬ ω.virt.Bad₀) :
    DigestPathInv ω s := by
  unfold weight at hw
  split_ifs at hw with hr
  · have h := digestPathInv_runFrom ω hω s.hist (right_ne_zero_of_mul hw)
    unfold replay at hr
    rwa [hr] at h
  · exact absurd rfl hw

/-! ## An unread outside cell under the posterior (P1A L3.2(b)) -/

/-- **An outside cell under a weight its swaps keep is uniform**: the weighted sum of a function of the cell is the
total weight times the function's uniform expectation. -/
theorem tsum_mul_outside (w : Sample → ℝ≥0∞) (y : Eager.ShortIn)
    (hw : ∀ u u' ω, w (ω.swapOutside y u u') = w ω) (φ : HashOutput → ℝ≥0∞) :
    ∑' ω, w ω * φ (ω.outside y) = (∑' ω, w ω) * expect (unif HashOutput) φ := by
  have hcell : ∀ h, cellMass w (fun ω => ω.outside y) h = (∑' ω, w ω) / Fintype.card HashOutput := fun h =>
    cellMass_eq_div_card_univ w (fun ω => ω.outside y)
      (fun u u' => (Sample.swapOutside_involutive y u u').toPerm _) (fun u u' ω => hw u u' ω)
      (fun u u' ω => Sample.swapOutside_outside_eq_iff y u u' ω) h
  have h1 : ∀ ω, w ω * φ (ω.outside y) = ∑ h, (if ω.outside y = h then w ω else 0) * φ h := fun ω => by
    rw [Finset.sum_eq_single (ω.outside y) (fun h _ hh => by rw [ite_eq_right (Ne.symm hh), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  simp_rw [h1]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp_rw [ENNReal.tsum_mul_right]
  unfold expect
  rw [tsum_fintype (f := fun a : HashOutput => unif HashOutput a * φ a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hc := hcell h
  unfold cellMass at hc
  rw [hc, unif_apply', ENNReal.div_eq_inv_mul]
  ring

/-- The posterior's swaps at a cell that every sample of positive weight leaves unread keep the weight. -/
theorem weight_swapOutside_of (s : World) (y : Eager.ShortIn)
    (hU : ∀ ω, weight s ω ≠ 0 → OutsideUnread ω s.hist y.1) (u u' : HashOutput) (ω : Sample) :
    weight s (ω.swapOutside y u u') = weight s ω := by
  by_cases h : OutsideUnread ω s.hist y.1
  · exact weight_swapOutside y u u' ω s h
  · have h1 : weight s ω = 0 := by
      by_contra h'
      exact h (hU ω h')
    have h2 : weight s (ω.swapOutside y u u') = 0 := by
      by_contra h'
      exact h ((outsideUnread_swapOutside y u u' ω s.hist).1 (hU _ h'))
    rw [h1, h2]

/-- A posterior pushforward from its weighted sums. -/
theorem post_map_eq_of_tsum {α : Type} (s : World) (h0 : mass s ≠ 0) (G : Sample → α) (μ : PMF α)
    (h : ∀ b, ∑' ω, (if G ω = b then weight s ω else 0) = mass s * μ b) : (s.post h0).map G = μ := by
  ext b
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
    _ = μ b := by rw [h, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel h0 (mass_ne_top s), one_mul]

/-- **The posterior law of an unread outside cell is uniform** (P1A L3.2(b)). -/
theorem post_map_outside (s : World) (h0 : mass s ≠ 0) (y : Eager.ShortIn)
    (hU : ∀ ω, weight s ω ≠ 0 → OutsideUnread ω s.hist y.1) :
    (s.post h0).map (fun ω => ω.outside y) = unif HashOutput := by
  refine post_map_eq_of_tsum s h0 _ _ fun b => ?_
  have h := tsum_mul_outside (weight s) y (weight_swapOutside_of s y hU) fun h => if h = b then 1 else 0
  have he : expect (unif HashOutput) (fun h => if h = b then 1 else 0) = unif HashOutput b := by
    unfold expect
    rw [tsum_eq_single b fun h hh => by simp only [hh, ite_false, mul_zero]]
    simp only [ite_true, mul_one]
  rw [he] at h
  rw [mass, ← h]
  refine tsum_congr fun ω => ?_
  split_ifs <;> simp

/-! ## The fresh digest row -/

/-- The hazard successor of a fresh digest `(m, R)` from its output's kept view. -/
noncomputable def digestNext (σ : HState) (m : Message) (R : Randomness) : Option View → HState
  | some w => σ.landDigest m R w
  | none => σ.missDigest m R

/-- **The law of a fresh digest's successor at a uniform output** (P1A §3.7): `digestLaw`. -/
theorem unif_map_digestNext (σ : HState) (m : Message) (R : Randomness) :
    (unif HashOutput).map (digestNext σ m R ∘ viewOf) = digestLaw σ m R := by
  rw [← PMF.map_comp, unif_map_viewOf, PMF.map_bind]
  unfold digestLaw
  congr 1
  funext b
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, PMF.pure_map]
    rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, PMF.map_comp]
    rfl

/-- A fresh digest step is a live, unasked hash query whose class is `.digest`, at a key without counter
failure. -/
theorem classify_eq_digest {s : World} {a : Act} {m : Message} {R : Randomness} (hc : classify s a = .digest m R) :
    mass s ≠ 0 ∧ ∃ (y : HashInput) (v : Virt), a = .hash y ∧ s.Live (.hash y) ∧ virtOf s.hist = some v ∧
      ¬ v.Bad₀ ∧ ¬ s.Asked y ∧ classifyHash v s y = .digest m R := by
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
            refine ⟨h0, y, v, rfl, hL, rfl, hbad.1, hbad.2, ?_⟩
            cases hk : classifyHash v s y <;> simp only [hk, HashClass.toStep] at hc <;> cases hc
            rfl
  | sign m' =>
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ m' ∈ s.ghost.signed ∨ (prevSign m' s.hist).isSome
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc; cases hc
  | keygen => cases hc
  | draw n => cases hc
  | halt b => cases hc

/-- The class `.digest m R` of a hash query: its site is the digest `(m, R)`, which is fresh and not in a signed
scan of a signed message. -/
theorem classifyHash_eq_digest {v : Virt} {s : World} {y : HashInput} {m : Message} {R : Randomness}
    (h : classifyHash v s y = .digest m R) :
    hashCase v y = .digest m R ∧ ¬ (m ∈ s.ghost.signed ∧ s.InSignedScan m R) ∧ s.ghost.cache m R = .fresh := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t, d, -, -, hcase⟩ |
      ⟨I, nd, t, a, b, hcase⟩ | ⟨m', R', hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩ <;>
    rw [classifyHash, hcase] at h <;> dsimp only at h
  · cases h
  · split_ifs at h
  · split_ifs at h
  · cases h
  · split_ifs at h with h1 h2
    cases h
    exact ⟨hcase, h1, h2⟩
  · cases h
  · cases h

/-- **Fresh digest row** (P1A §3.7): at a fresh digest `(m, R)` the projected kernel is exactly `digestLaw`. -/
theorem kernelRow_digest_of (s : World) (a : Act) (m : Message) (R : Randomness)
    (hc : classify s a = .digest m R) : KernelRow s.ghost (.digest m R) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hbad, hask, hcls⟩ := classify_eq_digest hc
  obtain ⟨hcase, hscan, hfresh⟩ := classifyHash_eq_digest hcls
  have hy := eq_digestInput_of_hashCase hcase
  have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
    rw [classifyCore_hash_of_classify h0 hL hc]
    simp [StepClass.Trivial]
  refine ⟨hfresh, ?_⟩
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hfun : (fun ω => ghostHash v s y ω (ω.answerFn y)) =
      (digestNext s.ghost m R ∘ viewOf) ∘ fun ω => ω.outside (digestShort v.parameter v.data.root m R) := by
    funext ω
    rw [ghostHash, hcase, hy, Sample.answerFn_digestInput]
    rfl
  rw [hfun, ← PMF.map_comp, post_map_outside s h0 _ fun ω hw => ?_, unif_map_digestNext]
  have hvirt := virt_eq_of_weight_ne_zero hv hw
  have hI := DigestPathInv.of_weight hw (by rw [hvirt]; exact hbad)
  have hP : ω.parameter = v.parameter := by rw [← hvirt]; rfl
  have hD : ω.data = v.data := by rw [← hvirt]; rfl
  refine ⟨fun key c => encodeInput_ne_digestInput _ _ _ _ _ _ _ _, fun e he => ?_⟩
  obtain ⟨a, x⟩ := e
  cases a with
  | hash z =>
      intro hz
      exact hask ⟨_, he, by show Act.hash z = Act.hash y; rw [hz, hy]; rfl⟩
  | sign m' =>
      obtain ⟨R0, sig⟩ := x
      intro R' hR' heq
      rw [hP, hD] at heq
      obtain ⟨-, -, rfl, rfl⟩ := messageDigestInput_injective heq
      exact hscan ⟨hI.signed m' (R0, sig) he, R0, sig, he, hR'⟩
  | _ => trivial

end leanSphincs.V2
