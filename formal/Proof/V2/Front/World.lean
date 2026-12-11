module

public import Proof.V2.Front.Eager
public import Proof.V2.Lib.Bellman

@[expose] public section

/-!
# The front end's game: the posterior of the eager world (P1A §1–§4 with Errata 1–8; PLAN-FRONTEND §2)

The game `game` is an `Mdp` whose states (`World`) are a history of the run (every action with its answer, key
generation's included), the ghosts along it, and a hazard state, the *ghost*. Its kernel is the posterior
predictive of the eager world (`Eager.lean`): at a state, the sample is drawn from its posterior given the history
and the ghost (`World.post`), and the next answer from the sample's answer law; the ghost moves by the bookkeeping
`ghostNext`. A state of posterior mass zero does not move. So the run of a strategy in `game` has the law of its run
in the eager world, the ghost being computed along it (the coupling H4, `badProb_eq_eager`, is a tower property and
needs no lazy-sampling argument), and the hidden cells' laws of P1A L3.2 are properties of the posterior, used by
the kernel rows.

The bookkeeping is P1A's (PLAN-FRONTEND §2.4). A query is classified from the state alone (`classifyCore`): its
site (`hashCase`: a chain or FORS leaf row, a pair row, a digest, an encoding, another tweakable site; long inputs
have none, they are the adversary's private table after internalisation), the key's codeword, the depths, tickets,
openings and held flags of the ghost, and the signer's scans in the history. The ghost's successor (`ghostHash`,
`ghostSign`) reads the sample: whether the input is the canonical one (a contact) and whether the answer is the
site's target (a hit). Steps of a class without a hazard (`StepClass.Trivial`) leave the ghost unchanged. A class
may be more conservative than P1A's (a canonical query at a known input is a hit-only probe that cannot hit), which
keeps every row valid.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-! ## Actions -/

/-- An action of the run: key generation, a private uniform draw, a hash query (the adversary's or the
verifier's), a signing query, and the end of the run with its outcome. -/
inductive Act
  | keygen
  | draw (n : ℕ)
  | hash (y : HashInput)
  | sign (m : Message)
  | halt (win : Bool)

namespace Act

/-- The answer of an action. Key generation answers the bookkeeping's part of the sample; a signing query answers
the signer's start and its signature. -/
def Ans : Act → Type
  | .keygen => Virt
  | .draw n => Fin (n + 1)
  | .hash _ => HashOutput
  | .sign _ => Randomness × Option Signature
  | .halt _ => Unit

/-- Paid steps: one per hash query. -/
def cost : Act → ℕ
  | .hash _ => 1
  | _ => 0

/-- Signatures used: one per signing query. -/
def signs : Act → ℕ
  | .sign _ => 1
  | _ => 0

end Act

/-- One step of a history: an action and its answer. -/
abbrev Entry := Σ a : Act, a.Ans

/-- The answer law of an action at a sample. -/
noncomputable def Sample.ans (ω : Sample) : (a : Act) → PMF a.Ans
  | .keygen => PMF.pure ω.virt
  | .draw n => unif (Fin (n + 1))
  | .hash y => PMF.pure (ω.answerFn y)
  | .sign m => ω.signAns m
  | .halt _ => PMF.pure ()

/-! ## States -/

/-- A state of the game: the history, the ghosts before each of its steps (so that a state determines its whole
path, and the posterior given a state is the posterior given the path), and the current ghost hazard state. -/
structure World where
  hist : List Entry
  trail : List HState
  ghost : HState

/-- The initial state: empty history, the initial hazard state. -/
def World.init : World := ⟨[], [], HState.init⟩

/-- The bookkeeping's part of the sample, as key generation answered it. -/
def virtOf : List Entry → Option Virt
  | [] => none
  | ⟨.keygen, v⟩ :: _ => some v
  | _ :: rest => virtOf rest

namespace World

variable (s : World)

/-- `y` was an earlier hash query of the run (a repeat, Erratum 4: signer queries are not steps). -/
def Asked (y : HashInput) : Prop := ∃ e ∈ s.hist, e.1 = .hash y

/-- `R` was visited by the signer's scan of a signing query on `m` (the scan stops at the signature's
randomizer). -/
def InSignedScan (m : Message) (R : Randomness) : Prop :=
  ∃ R0 sig, (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist ∧ InScan R0 (sig.map Signature.randomness) R

/-- `d` is a ticket value of chain `i` of key `key`: the truncated answer of an earlier query at the chain's
address `x_i − 2` (P1A L3.4). -/
def IsTicket (v : Virt) (key : Concrete.OtsKey) (i : ChainIndex) (x : Encoding) (d : Digest) : Prop :=
  ∃ y ans, (⟨.hash y, ans⟩ : Entry) ∈ s.hist ∧ ∃ (j : ChainStep) (d' : Digest),
    HiddenGraph.parse v.parameter candidateActive y = some (.chain key.1 key.2.1 key.2.2 i j, d') ∧
    j.val + 2 = (x i).val ∧ truncateHash ans = d

end World

/-! ## Sites of a hash query -/

/-- The pair row read by an input: instance, tree, node of height 1, and the two leaf values. -/
noncomputable def pairOf (v : Virt) (y : HashInput) : Option (Index × FTree × PairIndex × Digest × Digest) :=
  if h : ∃ x : Index × FTree × PairIndex × Digest × Digest,
      pairInput v.parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = y then some h.choose else none

/-- The message and randomizer of a message-digest input under the key's parameter and root. -/
noncomputable def digestQ (v : Virt) (y : HashInput) : Option (Message × Randomness) :=
  if h : ∃ x : Message × Randomness, messageDigestInput v.parameter v.data.root x.1 x.2 = y then some h.choose
  else none

/-- The key and payload of an input at a WOTS+C encoding address. -/
noncomputable def encQ (v : Virt) (y : HashInput) : Option (Concrete.OtsKey × HashInput) :=
  if h : ∃ x : Concrete.OtsKey × HashInput,
      tweakableHashInput v.parameter (.encoding x.1.1 x.1.2.1 x.1.2.2) x.2 = y then some h.choose else none

/-- An honest trial of a key's prepared counter search: the key's message and a counter up to the found one. -/
def HonestEnc (v : Virt) (key : Concrete.OtsKey) (c : Counter) (payload : HashInput) : Prop :=
  ∃ n ≤ c.toNat, payload = keyMessages v.data key ++ bytesBE 4 (BitVec.ofNat counterBits n)

/-- The site of a hash query (P1A L3.1; BLUEPRINT §5.4: one target per input). -/
inductive HashCase
  /-- No site the bookkeeping tracks. -/
  | free
  /-- Step `j` of chain `i` of a key whose codeword is `x`, on the input value `d`. -/
  | chain (key : Concrete.OtsKey) (i : ChainIndex) (j : ChainStep) (d : Digest) (x : Encoding)
  /-- The leaf `t` of a kept instance (index `I`), on the secret value `d`. -/
  | leaf (I : Index) (t : LeafAt) (d : Digest)
  /-- The height-1 node `nd` over the leaves `t = 2 nd`, `t ⊕ 1` of a kept instance, on the values `a`, `b`. -/
  | pair (I : Index) (nd : PairIndex) (t : LeafAt) (a b : Digest)
  /-- A message digest `(m, R)`. -/
  | digest (m : Message) (R : Randomness)
  /-- A trial of key `key`'s encoding, not one of the honest search's, the key's codeword being `x`. -/
  | encoding (key : Concrete.OtsKey) (x : Encoding)
  /-- Another tweakable input (hypertree and FORS nodes, WOTS+C public keys, FORS roots, surrogates). -/
  | structural

/-- The site of a hash query at the bookkeeping's sample part `v`. -/
noncomputable def hashCase (v : Virt) (y : HashInput) : HashCase :=
  if ¬ Short.IsShort y then .free else
  match HiddenGraph.parse v.parameter candidateActive y with
  | some (.chain lay tree leaf i j, d) =>
      match v.word (lay, tree, leaf) with
      | some x => .chain (lay, tree, leaf) i j d x
      | none => .free
  | some (.fleaf I κ t, d) =>
      match instOpt I with
      | some inst => .leaf I (inst, κ, t) d
      | none => .free
  | none =>
      match pairOf v y with
      | some (I, κ, nd, a, b) =>
          match instOpt I with
          | some inst => .pair I nd (inst, κ, pairLeft nd) a b
          | none => .free
      | none =>
          match digestQ v y with
          | some (m, R) => .digest m R
          | none =>
              match encQ v y with
              | some (key, payload) =>
                  match v.prepared key with
                  | some (c, x) => if HonestEnc v key c payload then .free else .encoding key x
                  | none => .free
              | none => if TargetAssignment.parseFields v.parameter y = none then .free else .structural

/-! ## Classes -/

/-- The class of a hash query: the paid classes of `StepClass`. -/
inductive HashClass
  | free
  | hitOnly
  | chainFrontier (ℓ : Key) (i : ChainIndex)
  | chainTicket (ℓ : Key) (i : ChainIndex)
  | chainDeep (ℓ : Key) (i : ChainIndex) (atXm2 : Bool)
  | chainContact (ℓ : Key)
  | encoding (ℓ : Key) (x : Encoding)
  | leafProbe (t : LeafAt)
  | pairProbe (t : LeafAt)
  | digest (m : Message) (R : Randomness)

/-- The step class of a hash query's class. -/
def HashClass.toStep : HashClass → StepClass
  | .free => .free
  | .hitOnly => .hitOnly
  | .chainFrontier ℓ i => .chainFrontier ℓ i
  | .chainTicket ℓ i => .chainTicket ℓ i
  | .chainDeep ℓ i b => .chainDeep ℓ i b
  | .chainContact ℓ => .chainContact ℓ
  | .encoding ℓ x => .encoding ℓ x
  | .leafProbe t => .leafProbe t
  | .pairProbe t => .pairProbe t
  | .digest m R => .digest m R

theorem HashClass.toStep_cost (c : HashClass) : c.toStep.cost = 1 := by cases c <;> rfl

theorem HashClass.toStep_signs (c : HashClass) : c.toStep.signs = 0 := by cases c <;> rfl

/-- The class of a hash query at a live state (PLAN-FRONTEND §2.4, rules 3–11). -/
noncomputable def classifyHash (v : Virt) (s : World) (y : HashInput) : HashClass :=
  match hashCase v y with
  | .free => .free
  | .chain key i j _ x =>
      if (x i).val ≤ j.val then .hitOnly
      else if (s.ghost.depth key).isSome then .chainContact key
      else if j.val + 1 = (x i).val then
        if (∃ d, hashCase v y = .chain key i j d x ∧ s.IsTicket v key i x d) ∧ (key, i) ∈ s.ghost.tickets then
          .chainTicket key i
        else .chainFrontier key i
      else .chainDeep key i (decide (j.val + 2 = (x i).val))
  | .leaf _ t _ =>
      if t.2.2 ∈ HState.openedIn s.ghost.views t.1 t.2.1 ∨ t ∈ s.ghost.skH then .hitOnly else .leafProbe t
  | .pair _ _ t _ _ => .pairProbe t
  | .digest m R =>
      if m ∈ s.ghost.signed ∧ s.InSignedScan m R then .free
      else if s.ghost.cache m R = .fresh then .digest m R else .free
  | .encoding key x => .encoding key x
  | .structural => .hitOnly

/-- The class of an action, from the state alone. Before key generation, after a counter failure (`Bad₀`, paid by
`ε_ctr` outside the game), and on repeats, a step changes nothing. -/
noncomputable def classifyCore (s : World) : Act → StepClass
  | .hash y =>
      match virtOf s.hist with
      | none => .free
      | some v => if v.Bad₀ ∨ s.Asked y then .free else (classifyHash v s y).toStep
  | .sign m =>
      match virtOf s.hist with
      | none => .signRepeat
      | some v => if v.Bad₀ ∨ m ∈ s.ghost.signed then .signRepeat else .sign m
  | _ => .noop

/-- Classes whose row leaves the hazard state unchanged. -/
def StepClass.Trivial (c : StepClass) : Prop := c = .noop ∨ c = .free ∨ c = .signRepeat

/-! ## The bookkeeping -/

/-- `(x − w)^+ = e_i`: the codeword exceeds the word on exactly the chain `i`, by one. -/
def unitDeficit (x w : Encoding) (i : ChainIndex) : Prop :=
  ∀ j, (x j).val - (w j).val = if j = i then 1 else 0

/-- The hazard state after an encoding query whose answer decodes to `w`, at a key with codeword `x` (P1A L3.5′):
`δ = (x − w)^+ = 0` is bad; a unit `δ = e_i` is a stored marker at `D_ℓ = 0` and bad at `D_ℓ = e_i`. -/
noncomputable def encodingNext (σ : HState) (key : Key) (x w : Encoding) : HState :=
  if ∀ j, (x j).val ≤ (w j).val then σ.setBad
  else if h : ∃ i, unitDeficit x w i then
    match σ.depth key with
    | none => σ.addMark key h.choose
    | some i => if i = h.choose then σ.setBad else σ
  else σ

/-- The hazard state after a hash query on a site (P1A Theorem 4.1's successors). `ans` is the answer; contacts
compare the input with the sample's hidden cell, hits compare the answer with the site's target. -/
noncomputable def ghostHash (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) : HState :=
  let σ := s.ghost
  let σp := σ.withProbe
  match hashCase v y with
  | .free => σ
  | .chain key i j d x =>
      let contact := d = ω.table (.chain key.1 key.2.1 key.2.2 i ⟨j.val, by have := j.isLt; omega⟩)
      let hit := truncateHash ans = ω.table (.chain key.1 key.2.1 key.2.2 i ⟨j.val + 1, by have := j.isLt; omega⟩)
      match classifyHash v s y with
      | .chainContact _ => if contact ∨ (j.val + 1 = (x i).val ∧ hit) then σp.setBad else σp
      | .chainTicket _ _ => if contact ∨ hit then σp.setBad else σp.useTicket key i
      | .chainFrontier _ _ => if contact then σp.setDepth key i else if hit then σp.setBad else σp
      | .chainDeep _ _ b => if contact then σp.setBad else if b then σp.addTicket key i else σp
      | _ => if ¬ contact ∧ hit then σp.setBad else σp
  | .leaf I t d =>
      let contact := d = ω.table (.fors I t.2.1 t.2.2 0)
      let hit := truncateHash ans = ω.table (.fors I t.2.1 t.2.2 1)
      match classifyHash v s y with
      | .leafProbe _ =>
          if contact then σp.addSkH t
          else if σ.labIn σ.views t.1 t.2.1 t.2.2 then (if hit then σp.setBad else σp)
          else if hit then σp.addPre t else σp
      | _ => if ¬ contact ∧ hit then σp.setBad else σp
  | .pair I nd t a b =>
      let canon := a = ω.table (.fors I t.2.1 (pairLeft nd) 1) ∧ b = ω.table (.fors I t.2.1 (pairRight nd) 1)
      let hit := truncateHash ans = truncateHash (pairLabel ω.remaining I t.2.1 nd)
      let u : LeafAt := (t.1, t.2.1, sib t.2.2)
      let known (w : LeafAt) : Prop := σ.labIn σ.views w.1 w.2.1 w.2.2
      if known t ∧ known u then (if ¬ canon ∧ hit then σp.setBad else σp)
      else if known t ∨ known u then
        let hidden : LeafAt := if known t then u else t
        if canon then σp.addLabH hidden else if hit then σp.setBad else σp
      else if canon ∨ hit then σp.setBad else σp
  | .digest m R =>
      match viewOf ans with
      | some w => σ.landDigest m R w
      | none => σ.missDigest m R
  | .encoding key x =>
      match TargetSum.decodeOutput ans with
      | some w => encodingNext σ key x w
      | none => σ
  | .structural =>
      if truncateHash ans ∈ TargetAssignment.targets v.parameter
          (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y then σp.setBad
      else σp

/-- The hazard state after a signature on a fresh `m` from the start `R0` (P1A §3.7, Erratum 1): the scan's first
landed randomizer `R` discloses its cached view tagged `sel (m, R)` (the pair stays pending), or a fresh view, or
nothing on no landing; `m` is signed. -/
noncomputable def ghostSign (s : World) (m : Message) (ω : Sample) (R0 : Randomness) : HState :=
  let σ := s.ghost
  let out (R : Randomness) : HashOutput := ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)
  match scanFirst (fun R => LandsOut (out R)) digestAttemptLimit R0 with
  | none => σ.markSigned m
  | some R =>
      match σ.cache m R with
      | .hit w => (σ.disclose ⟨w, .sel ⟨.real m R, w⟩⟩).markSigned m
      | _ =>
          match viewOf (out R) with
          | some w => (σ.disclose ⟨w, .uniform⟩).markSigned m
          | none => σ.markSigned m

/-- The ghost after an action with its answer at a sample: unchanged on a trivial class. -/
noncomputable def ghostNext (s : World) (a : Act) (ω : Sample) (ans : a.Ans) : HState :=
  if (classifyCore s a).Trivial then s.ghost
  else
    match a, ans with
    | .hash y, h =>
        match virtOf s.hist with
        | some v => ghostHash v s y ω h
        | none => s.ghost
    | .sign m, r => ghostSign s m ω r.1
    | _, _ => s.ghost

/-- The state after an action with its answer at a sample. -/
noncomputable def World.extend (s : World) (a : Act) (ω : Sample) (ans : a.Ans) : World :=
  ⟨s.hist ++ [⟨a, ans⟩], s.trail ++ [s.ghost], ghostNext s a ω ans⟩

/-! ## The posterior -/

/-- The state that a history reaches at a sample. -/
noncomputable def replay (ω : Sample) (hist : List Entry) : World :=
  hist.foldl (fun s e => s.extend e.1 ω e.2) World.init

/-- The likelihood of a history at a sample: the product of its answers' masses. -/
noncomputable def lik (ω : Sample) (hist : List Entry) : ℝ≥0∞ :=
  (hist.map fun e => ω.ans e.1 e.2).prod

/-- The unnormalized posterior of a state: prior times likelihood, on the samples that reach its ghost. -/
noncomputable def weight (s : World) (ω : Sample) : ℝ≥0∞ :=
  if replay ω s.hist = s then prior ω * lik ω s.hist else 0

/-- The posterior mass of a state: the probability that the eager world produces its history and ghost (for a
strategy that takes the history's actions). -/
noncomputable def mass (s : World) : ℝ≥0∞ := ∑' ω, weight s ω

theorem lik_le_one (ω : Sample) (hist : List Entry) : lik ω hist ≤ 1 := by
  unfold lik
  refine (List.prod_le_pow_length _ 1 fun x hx => ?_).trans_eq (one_pow _)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact PMF.coe_le_one _ _

theorem weight_le_prior (s : World) (ω : Sample) : weight s ω ≤ prior ω := by
  unfold weight
  split_ifs
  · exact mul_le_of_le_one_right' (lik_le_one ω s.hist)
  · exact zero_le

theorem mass_le_one (s : World) : mass s ≤ 1 :=
  (tsum_le_tsum (weight_le_prior s)).trans_eq prior.tsum_coe

theorem mass_ne_top (s : World) : mass s ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (mass_le_one s)

/-- The posterior of the sample at a state of positive mass. -/
noncomputable def World.post (s : World) (h : mass s ≠ 0) : PMF Sample :=
  PMF.normalize (weight s) h (mass_ne_top s)

/-! ## The game -/

/-- The kernel: the posterior predictive of the next answer and the bookkeeping's next ghost; a state of mass zero
does not move. -/
noncomputable def World.step (s : World) (a : Act) : PMF World :=
  if h : mass s = 0 then PMF.pure s else (s.post h).bind fun ω => (ω.ans a).map (s.extend a ω)

/-- **The front end's game.** Paid steps are hash queries, signatures are signing queries, bad states are those
with a bad ghost. -/
noncomputable def game : Mdp where
  St := World
  Act := Act
  step := World.step
  cost := Act.cost
  signs := Act.signs
  bad s := s.ghost.IsBad

/-- The class of a step that changes nothing, by its cost. -/
def byCost : Act → StepClass
  | .hash _ => .free
  | .sign _ => .signRepeat
  | _ => .noop

/-- The class of a step: `classifyCore` at states of positive mass. -/
noncomputable def classify (s : World) (a : Act) : StepClass :=
  if mass s = 0 then byCost a else classifyCore s a

/-! ## Costs and signatures of the classes -/

theorem byCost_cost (a : Act) : (byCost a).cost = a.cost := by cases a <;> rfl

theorem byCost_signs (a : Act) : (byCost a).signs = a.signs := by cases a <;> rfl

theorem classifyCore_cost (s : World) (a : Act) : (classifyCore s a).cost = a.cost := by
  cases a with
  | hash y =>
      simp only [classifyCore]
      split
      · rfl
      · split_ifs
        · rfl
        · exact HashClass.toStep_cost _
  | sign m =>
      simp only [classifyCore]
      split
      · rfl
      · split_ifs <;> rfl
  | _ => rfl

theorem classifyCore_signs (s : World) (a : Act) : (classifyCore s a).signs = a.signs := by
  cases a with
  | hash y =>
      simp only [classifyCore]
      split
      · rfl
      · split_ifs
        · rfl
        · exact HashClass.toStep_signs _
  | sign m =>
      simp only [classifyCore]
      split
      · rfl
      · split_ifs <;> rfl
  | _ => rfl

theorem classify_cost (s : World) (a : Act) : (classify s a).cost = a.cost := by
  unfold classify
  split_ifs
  · exact byCost_cost a
  · exact classifyCore_cost s a

theorem classify_signs (s : World) (a : Act) : (classify s a).signs = a.signs := by
  unfold classify
  split_ifs
  · exact byCost_signs a
  · exact classifyCore_signs s a

/-! ## Steps that change nothing -/

theorem byCost_trivial (a : Act) : (byCost a).Trivial := by
  cases a <;> simp [byCost, StepClass.Trivial]

/-- A step of a trivial class leaves the ghost where it is. -/
theorem step_map_ghost_of_trivial (s : World) (a : Act) (h : (classify s a).Trivial) :
    (s.step a).map World.ghost = PMF.pure s.ghost := by
  unfold World.step
  split_ifs with h0
  · exact PMF.pure_map _ _
  · have hc : (classifyCore s a).Trivial := by
      unfold classify at h
      rwa [ite_eq_right h0] at h
    rw [PMF.map_bind]
    have hext : ∀ ω : Sample, ((ω.ans a).map (s.extend a ω)).map World.ghost = PMF.pure s.ghost := by
      intro ω
      rw [PMF.map_comp]
      have hg : (World.ghost ∘ s.extend a ω) = fun _ => s.ghost := by
        funext ans
        simp only [Function.comp, World.extend, ghostNext, ite_eq_left hc]
      rw [hg]
      exact PMF.map_const (ω.ans a) s.ghost
    simp only [hext, PMF.bind_const]

end leanSphincs.V2
