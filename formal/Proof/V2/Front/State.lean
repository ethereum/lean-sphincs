module

public import Proof.Scheme.Lemmas

@[expose] public section

/-!
# The hazard state (PHASE1A §2, as amended by PHASE1A-errata; PHASE1B-v2 §1.4; SELECTION §2.3)

`HState` is the bookkeeping the core prices. It is PHASE1A §2.1 with:
- Erratum 1: `views` is a multiset of *disclosures* (a kept view with a tag, `uniform` or `sel e`), and `pending`
  a multiset of *pending elements* `e = (id, view)` that is never shrunk. A pending element is shielded from the
  disclosure tagged with it (`viewsFor`).
- the cache of each message's digests (P1A `sel`, the status map of SELECTION §2.1), the set of signed messages,
  and SELECTION §2.3's cap counter `landedLive` (`L`).

WOTS+C data: `depth ℓ` is `D_ℓ ∈ {0} ∪ {e_i}` (`none` or `some i`); a depth of two or more on a key is recorded
through the `bad` flag (P1A §2.3: it is bad at the step it happens). `mark`, `tickets`: P1A §2.1, L3.4.
FORS flags `skH`, `pre`, `labH`: held secret, held non-canonical preimage, held label (P1A §2.1).

`availIn`, `opcIn`, `Covered`, `Near` are PHASE1B-v2 §1.4's per-element availability, one-probe completability,
cover and near-armed; the classes `IsBad`, `InA`, `InC`, `InU` are §1.4's classes of a completed state.

`Addition` and `complete` are the completions of PHASE1B-v2 §1.5 (uniform views, tagged selections, phantoms).
-/

namespace leanSphincs.V2

variable [Params]

/-! ## Indices -/

/-- A kept FORS instance: the top layer keeps `2^b` of its `2^18` leaves, so there are `2^(10+b) = 2^subtreeHeight`
kept instances (P1A §0; REVIEW-DELTA nit on `b`: P1A's `b = 10/18`, `λ = 2^(b−18)`). -/
abbrev Inst := Fin (2 ^ subtreeHeight)

/-- A kept view: an instance and one leaf per FORS tree (P1A §2.1). -/
abbrev View := Inst × (FTree → FLeaf)

/-- A FORS leaf of a kept instance: instance, tree, leaf. -/
abbrev LeafAt := Inst × FTree × FLeaf

/-- A WOTS+C key: layer, tree, leaf. -/
abbrev Key := Concrete.OtsKey

theorem one_lt_two_pow_forsHeight : 1 < 2 ^ forsHeight :=
  Nat.lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) Params.forsHeight_ge : 2 ^ 2 ≤ 2 ^ forsHeight)

/-- The sibling `t ⊕ 1` of a FORS leaf. -/
def sib (t : FLeaf) : FLeaf := ⟨t.val ^^^ 1, Nat.xor_lt_two_pow t.isLt one_lt_two_pow_forsHeight⟩

/-! ## Pending elements, disclosures, cache -/

/-- The label of a pending element: a landed digest `(m, R)`, or a phantom (PHASE1B-v2 §1.5). -/
inductive PendingId
  | real (m : Message) (R : Randomness)
  | phantom
  deriving DecidableEq

/-- A pending element `e = (id, view)` (Erratum 1). -/
structure PendingElt where
  id : PendingId
  view : View
  deriving DecidableEq

/-- The tag of a disclosure: a uniform signature, or the selection of a pending element (Erratum 1). -/
inductive Tag
  | uniform
  | sel (e : PendingElt)
  deriving DecidableEq

/-- A disclosed kept view with its tag (Erratum 1). -/
structure Disclosure where
  view : View
  tag : Tag
  deriving DecidableEq

/-- The status of a randomizer for one message: digest not queried, queried and not landed, or landed with its
view (SELECTION §2.1). -/
inductive CacheStatus
  | fresh
  | miss
  | hit (v : View)

/-! ## The state -/

/-- The hazard state (P1A §2.1 with Errata 1, 4; PHASE1B-v2 §1.4; SELECTION §2.3). -/
structure HState where
  /-- `p`: hazard-bearing probes so far. -/
  probes : ℕ
  /-- Disclosures (tagged kept views). -/
  views : Multiset Disclosure
  /-- Pending elements: every landed fresh digest of the adversary or the verifier that was not Covered at
  insertion (Erratum 1 as amended by REVIEW-DELTA finding 1); never shrunk. -/
  pending : Multiset PendingElt
  /-- The digest cache of each message. -/
  cache : Message → Randomness → CacheStatus
  /-- The messages with a nonempty cache. -/
  cachedMsgs : Finset Message
  /-- The signed messages. -/
  signed : Finset Message
  /-- `D_ℓ`: `none` for `0`, `some i` for `e_i`. -/
  depth : Key → Option ChainIndex
  /-- Stored unit markers `δ = e_i`. -/
  mark : Key → Finset ChainIndex
  /-- Tickets (P1A L3.4): unused answers of address `x_i − 2` queries, while `D_ℓ = 0`. -/
  tickets : Multiset (Key × ChainIndex)
  /-- Held FORS secrets (contacts). -/
  skH : Finset LeafAt
  /-- Held non-canonical preimages of hidden leaf labels (oracle hits). -/
  pre : Finset LeafAt
  /-- Held FORS leaf labels. -/
  labH : Finset LeafAt
  /-- `L`: fresh digest queries that landed for a message unsigned at the time (SELECTION §2.3). -/
  landedLive : ℕ
  /-- The bad flag, set at the first bad step (P1A §2.3). -/
  bad : Bool

namespace HState

variable (σ : HState)

/-- The initial state: nothing disclosed, cached, held or bad (PHASE1B-v2 §8.1 step 1). -/
def init : HState where
  probes := 0
  views := 0
  pending := 0
  cache := fun _ _ => .fresh
  cachedMsgs := ∅
  signed := ∅
  depth := fun _ => none
  mark := fun _ => ∅
  tickets := 0
  skH := ∅
  pre := ∅
  labH := ∅
  landedLive := 0
  bad := false

/-! ## Availability (PHASE1B-v2 §1.4) -/

/-- `opened I c`: the leaves of tree `c` of instance `I` opened by the given disclosures. -/
def openedIn (vs : Multiset Disclosure) (I : Inst) (c : FTree) : Set FLeaf :=
  {t | ∃ d ∈ vs, d.view.1 = I ∧ d.view.2 c = t}

/-- `lab t :⇔ t ∈ opened ∨ t⊕1 ∈ opened ∨ labH t`. -/
def labIn (vs : Multiset Disclosure) (I : Inst) (c : FTree) (t : FLeaf) : Prop :=
  t ∈ openedIn vs I c ∨ sib t ∈ openedIn vs I c ∨ (I, c, t) ∈ σ.labH

/-- `avail I c := opened I c ∪ {t | (skH t ∨ pre t) ∧ lab (t⊕1)}` (the sibling condition, P1A §2.2). -/
def availIn (vs : Multiset Disclosure) (I : Inst) (c : FTree) : Set FLeaf :=
  openedIn vs I c ∪ {t | ((I, c, t) ∈ σ.skH ∨ (I, c, t) ∈ σ.pre) ∧ σ.labIn vs I c (sib t)}

/-- One-probe completable leaves: `opc I c := {t ∉ avail | lab (t⊕1) ∨ skH t ∨ pre t}`. -/
def opcIn (vs : Multiset Disclosure) (I : Inst) (c : FTree) : Set FLeaf :=
  {t | t ∉ σ.availIn vs I c ∧ (σ.labIn vs I c (sib t) ∨ (I, c, t) ∈ σ.skH ∨ (I, c, t) ∈ σ.pre)}

/-- `views_e`: the disclosures minus the (at most one) disclosure tagged `sel e` (the shield, Erratum 1). -/
def viewsFor (e : PendingElt) : Multiset Disclosure :=
  σ.views.erase ⟨e.view, .sel e⟩

/-- `Covered_e :⇔ ∀ c, v.t c ∈ avail_e v.I c`. -/
def Covered (e : PendingElt) : Prop :=
  ∀ c, e.view.2 c ∈ σ.availIn (σ.viewsFor e) e.view.1 c

/-- `near_e`: exactly one tree misses, and its leaf is one-probe completable (`opc` excludes `avail`). -/
def Near (e : PendingElt) : Prop :=
  ∃ c, e.view.2 c ∈ σ.opcIn (σ.viewsFor e) e.view.1 c ∧
    ∀ c', c' ≠ c → e.view.2 c' ∈ σ.availIn (σ.viewsFor e) e.view.1 c'

/-- `revealed`: a held preimage at an opened leaf, any disclosure counted (P1A §2.3, Erratum 1). -/
def Revealed : Prop :=
  ∃ t ∈ σ.pre, t.2.2 ∈ openedIn σ.views t.1 t.2.1

/-- `Compatible`: `D_ℓ = e_i` with a stored marker `i` (P1A §2.2). -/
def Compatible : Prop :=
  ∃ ℓ i, σ.depth ℓ = some i ∧ i ∈ σ.mark ℓ

/-! ## Classes (PHASE1B-v2 §1.4) -/

/-- **bad**: the flag, a Covered pending element, revealed, or Compatible. -/
def IsBad : Prop :=
  σ.bad = true ∨ (∃ e ∈ σ.pending, σ.Covered e) ∨ σ.Revealed ∨ σ.Compatible

/-- **A** (armed): not bad, and a near-armed pending element or a key with `D_ℓ = 0` and a stored marker. -/
def InA : Prop :=
  ¬ σ.IsBad ∧ ((∃ e ∈ σ.pending, σ.Near e) ∨ ∃ ℓ, σ.depth ℓ = none ∧ (σ.mark ℓ).Nonempty)

/-- **C** (contact): not bad, and some key with `D_ℓ = e_i`. -/
def InC : Prop :=
  ¬ σ.IsBad ∧ ∃ ℓ i, σ.depth ℓ = some i

/-- **U**: not bad, not A, not C. -/
def InU : Prop :=
  ¬ σ.IsBad ∧ ¬ σ.InA ∧ ¬ σ.InC

/-- `T`: the total number of tickets. -/
def ticketCount : ℕ := σ.tickets.card

/-- No held flag (the states of the closing, PHASE1B-v2 §8.1). -/
def FlagFree : Prop := σ.skH = ∅ ∧ σ.pre = ∅ ∧ σ.labH = ∅

/-- Every pending phantom copy has its own disclosure: a phantom `u` (a `Y` extra or a `T` outcome `ph`) adds the
pending element `⟨phantom, u⟩` together with the disclosure of `u` tagged with it (PHASE1B-v2 §1.5). Completions of
real states (which have no phantoms) satisfy it. -/
def PhantomsDisclosed : Prop :=
  ∀ u : View, σ.pending.count ⟨.phantom, u⟩ ≤ σ.views.count ⟨u, .sel ⟨.phantom, u⟩⟩

/-! ## Updates (P1A Theorem 4.1's successors) -/

/-- `σ⁺`: one more hazard-bearing probe. -/
def withProbe : HState := { σ with probes := σ.probes + 1 }

/-- The bad successor. -/
def setBad : HState := { σ with bad := true }

/-- `D_ℓ := e_i`; the tickets of `ℓ` are dropped (P1A L3.3). -/
def setDepth (ℓ : Key) (i : ChainIndex) : HState :=
  { σ with depth := Function.update σ.depth ℓ (some i), tickets := σ.tickets.filter (·.1 ≠ ℓ) }

/-- A new unit marker `(ℓ, i)` (P1A L3.5'). -/
def addMark (ℓ : Key) (i : ChainIndex) : HState :=
  { σ with mark := Function.update σ.mark ℓ (insert i (σ.mark ℓ)) }

/-- A new ticket on chain `i` of key `ℓ` (P1A L3.4). -/
def addTicket (ℓ : Key) (i : ChainIndex) : HState := { σ with tickets := (ℓ, i) ::ₘ σ.tickets }

/-- A ticket used at the frontier (P1A L3.3). -/
def useTicket (ℓ : Key) (i : ChainIndex) : HState := { σ with tickets := σ.tickets.erase (ℓ, i) }

/-- `skH t` (a contact at the secret; it makes the label held too). -/
def addSkH (t : LeafAt) : HState := { σ with skH := insert t σ.skH, labH := insert t σ.labH }

/-- `pre t` (an oracle hit at the hidden label; it makes the label held too). -/
def addPre (t : LeafAt) : HState := { σ with pre := insert t σ.pre, labH := insert t σ.labH }

/-- `labH t` (a pair contact). -/
def addLabH (t : LeafAt) : HState := { σ with labH := insert t σ.labH }

/-- A fresh digest `(m, R)` lands with view `v`: a new pending element, `R` becomes a hit, and the cap counter
grows if `m` is unsigned (P1A §3.7, Erratum 1, SELECTION §2.3). -/
def landDigest (m : Message) (R : Randomness) (v : View) : HState :=
  { σ with
    pending := ⟨.real m R, v⟩ ::ₘ σ.pending
    cache := Function.update σ.cache m (Function.update (σ.cache m) R (.hit v))
    cachedMsgs := insert m σ.cachedMsgs
    landedLive := if m ∈ σ.signed then σ.landedLive else σ.landedLive + 1 }

/-- A fresh digest `(m, R)` does not land: `R` becomes a miss. -/
def missDigest (m : Message) (R : Randomness) : HState :=
  { σ with
    cache := Function.update σ.cache m (Function.update (σ.cache m) R .miss)
    cachedMsgs := insert m σ.cachedMsgs }

theorem landDigest_cache_self (m : Message) (R : Randomness) (v : View) :
    (σ.landDigest m R v).cache m R = .hit v := by
  simp [landDigest]

theorem landDigest_cache_of_ne {m m' : Message} {R R' : Randomness} (v : View) (h : (m', R') ≠ (m, R)) :
    (σ.landDigest m R v).cache m' R' = σ.cache m' R' := by
  by_cases hm : m' = m
  · subst hm
    have hR : R' ≠ R := fun hR => h (by rw [hR])
    simp [landDigest, hR]
  · simp [landDigest, hm]

theorem missDigest_cache_self (m : Message) (R : Randomness) : (σ.missDigest m R).cache m R = .miss := by
  simp [missDigest]

theorem missDigest_cache_of_ne {m m' : Message} {R R' : Randomness} (h : (m', R') ≠ (m, R)) :
    (σ.missDigest m R).cache m' R' = σ.cache m' R' := by
  by_cases hm : m' = m
  · subst hm
    have hR : R' ≠ R := fun hR => h (by rw [hR])
    simp [missDigest, hR]
  · simp [missDigest, hm]

/-- A new disclosure. -/
def disclose (d : Disclosure) : HState := { σ with views := d ::ₘ σ.views }

/-- `m` is now signed. -/
def markSigned (m : Message) : HState := { σ with signed := insert m σ.signed }

end HState

/-! ## Completions (PHASE1B-v2 §1.5, SELECTION §2.1) -/

/-- One item of a completion: a uniform view (a future signature), a tagged selection of a pending element (a `T`
outcome `sel`), or a phantom (a `Y` extra or a `T` outcome `ph`). -/
inductive Addition
  | uniform (v : View)
  | tagged (e : PendingElt)
  | phantom (u : View)
  deriving DecidableEq

/-- The disclosures an addition makes. A phantom discloses its view tagged with its own pending copy. -/
def Addition.discs : Addition → Multiset Disclosure
  | .uniform v => {⟨v, .uniform⟩}
  | .tagged e => {⟨e.view, .sel e⟩}
  | .phantom u => {⟨u, .sel ⟨.phantom, u⟩⟩}

/-- The pending elements an addition makes: a phantom's shielded copy. -/
def Addition.pends : Addition → Multiset PendingElt
  | .phantom u => {⟨.phantom, u⟩}
  | _ => 0

/-- `σ ⊕ W`: append the disclosures and pending elements of a completion. Nothing is removed. -/
def HState.complete (σ : HState) (W : Multiset Addition) : HState :=
  { σ with
    views := σ.views + W.bind Addition.discs
    pending := σ.pending + W.bind Addition.pends }

/-! ## The order of completed states (PHASE1B-v2 §3) -/

/-- `τ ⪯ τ'` at the same `p`: disclosures, pending elements, flags, markers and tickets grow; depths only go from
`0` to some `e_i`; bad is preserved (PHASE1B-v2 §3). -/
structure HState.Le (τ τ' : HState) : Prop where
  probes : τ.probes = τ'.probes
  views : τ.views ≤ τ'.views
  pending : τ.pending ≤ τ'.pending
  skH : τ.skH ⊆ τ'.skH
  pre : τ.pre ⊆ τ'.pre
  labH : τ.labH ⊆ τ'.labH
  depth : ∀ ℓ, τ.depth ℓ = none ∨ τ.depth ℓ = τ'.depth ℓ
  mark : ∀ ℓ, τ.mark ℓ ⊆ τ'.mark ℓ
  tickets : τ.ticketCount ≤ τ'.ticketCount
  bad : τ.bad = true → τ'.bad = true

/-- Completions move up in `⪯` (P1B-v2 (M1), (M2)). -/
theorem HState.le_complete (σ : HState) (W : Multiset Addition) : σ.Le (σ.complete W) where
  probes := rfl
  views := Multiset.le_add_right _ _
  pending := Multiset.le_add_right _ _
  skH := subset_rfl
  pre := subset_rfl
  labH := subset_rfl
  depth := fun _ => Or.inr rfl
  mark := fun _ => subset_rfl
  tickets := le_rfl
  bad := id

/-! ## Availability along the order -/

namespace HState

/-- `opened` grows with the disclosures. -/
theorem openedIn_mono {vs vs' : Multiset Disclosure} (h : vs ≤ vs') (I : Inst) (c : FTree) :
    openedIn vs I c ⊆ openedIn vs' I c :=
  fun _ ⟨d, hd, h1, h2⟩ => ⟨d, Multiset.mem_of_le h hd, h1, h2⟩

/-- `lab` grows with the disclosures and the held labels. -/
theorem labIn_mono {σ σ' : HState} (hl : σ.labH ⊆ σ'.labH) {vs vs' : Multiset Disclosure} (h : vs ≤ vs')
    {I : Inst} {c : FTree} {t : FLeaf} (ht : σ.labIn vs I c t) : σ'.labIn vs' I c t := by
  rcases ht with ht | ht | ht
  · exact Or.inl (openedIn_mono h I c ht)
  · exact Or.inr (Or.inl (openedIn_mono h I c ht))
  · exact Or.inr (Or.inr (hl ht))

/-- `avail` grows with the disclosures and the flags. -/
theorem availIn_mono {σ σ' : HState} (hs : σ.skH ⊆ σ'.skH) (hp : σ.pre ⊆ σ'.pre) (hl : σ.labH ⊆ σ'.labH)
    {vs vs' : Multiset Disclosure} (h : vs ≤ vs') (I : Inst) (c : FTree) :
    σ.availIn vs I c ⊆ σ'.availIn vs' I c := by
  rintro t (ht | ⟨hsp, hlab⟩)
  · exact Or.inl (openedIn_mono h I c ht)
  · exact Or.inr ⟨hsp.imp (fun h => hs h) (fun h => hp h), labIn_mono hl h hlab⟩

/-- The shielded disclosures of a pending element grow along `⪯` (the shield erases the same disclosure on both
sides). -/
theorem viewsFor_mono {τ τ' : HState} (h : τ.Le τ') (e : PendingElt) : τ.viewsFor e ≤ τ'.viewsFor e :=
  Multiset.erase_le_erase _ h.views

/-- **Bad is upward closed** (PHASE1B-v2 Lemma F-mono, step 1: the shield removes the same disclosure on both
sides). -/
theorem isBad_mono {τ τ' : HState} (h : τ.Le τ') (hb : τ.IsBad) : τ'.IsBad := by
  rcases hb with hb | ⟨e, he, hcov⟩ | ⟨t, ht, ho⟩ | ⟨ℓ, i, hd, hm⟩
  · exact Or.inl (h.bad hb)
  · exact Or.inr (Or.inl ⟨e, Multiset.mem_of_le h.pending he,
      fun c => availIn_mono h.skH h.pre h.labH (viewsFor_mono h e) _ c (hcov c)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, h.pre ht, openedIn_mono h.views _ _ ho⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨ℓ, i, ?_, h.mark ℓ hm⟩))
    rcases h.depth ℓ with h0 | h0
    · rw [h0] at hd; cases hd
    · rw [← h0, hd]

end HState

end leanSphincs.V2
