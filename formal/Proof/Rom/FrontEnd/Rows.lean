module

public import Proof.Rom.FrontEnd.State
public import Proof.Rom.Potential.Params
public import Proof.Rom.Lib.Expect
public import Proof.Classification.Encoding

@[expose] public section

/-!
# The step classes and the kernel decomposition

Every step of the run (an adversary query, one of the verifier's 812 queries, or a signature) falls into one
`StepClass`. The signer's own queries are not steps: a repeat is a repeat of an earlier step query.
`KernelRow σ s μ` states that `μ`, the law of the successor hazard state, is a disjoint union of hazard events with
bounded rates and named successors: the bad successor `σ⁺.setBad`, specific larger targets (a flag, a depth, a
marker, a ticket), and the stay state `σ⁺` (`σ` with one more probe for probes, `σ` otherwise). Exact rates are not
replaced by bounds here, and no monotonicity of a potential is assumed: the consumer replaces rates by bounds at
completed states, where monotonicity holds.

The fresh-digest and sign rows are exact laws (`digestLaw`, `signLaw`).
-/

open ENNReal NNReal

namespace leanSphincs.Rom

variable [Params]

/-! ## Rates in `ℝ≥0∞` -/

/-- `ν` in `ℝ≥0∞`. -/
noncomputable def nuE : ℝ≥0∞ := ENNReal.ofReal nu

/-- `a_p` in `ℝ≥0∞`. -/
noncomputable def aPE (p : ℕ) : ℝ≥0∞ := ENNReal.ofReal (aP p)

/-- `γ_p` in `ℝ≥0∞`. -/
noncomputable def gammaPE (p : ℕ) : ℝ≥0∞ := ENNReal.ofReal (gammaP p)

/-- `λ = 2^(subtreeHeight − totalHeight)`, the landing probability of a fresh digest. -/
noncomputable def landNN : ℝ≥0 := ((2 : ℝ≥0) ^ (totalHeight - subtreeHeight))⁻¹

theorem landNN_le_one : landNN ≤ 1 := by
  unfold landNN
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- `λ` in `ℝ≥0∞`. -/
noncomputable def landE : ℝ≥0∞ := (landNN : ℝ≥0∞)

theorem landE_le_one : landE ≤ 1 := by
  unfold landE; exact_mod_cast landNN_le_one

/-- `N_x(e_i)`: the number of valid words `w` with `(x − w)^+ = e_i` (`Security.EncodingCode.unitNeighbors`). -/
noncomputable def unitCount (x : Encoding) (i : ChainIndex) : ℕ :=
  (Security.EncodingCode.unitNeighbors x i).card

/-- The randomizer after `R` in the scan order. -/
def succRand : Equiv.Perm Randomness := Equiv.addRight 1

/-! ## Step classes -/

/-- The class of one step. -/
inductive StepClass
  /-- A query to the private uniform sampler: no cost, no change. -/
  | noop
  /-- A repeat of an earlier step query, a canonical query whose components are all known, a query with no site
  (PRF and SHAKE inputs after seed elimination), or a digest that the signer's scan decided. -/
  | free
  /-- A hit-only probe (non-canonical input at a known target, leaf at an opened `t`, height ≥ 2, roots,
  hypertree, spine, surrogates). -/
  | hitOnly
  /-- Chain frontier `x − 1` of chain `i` of key `ℓ`, `D_ℓ = 0`, the input not a ticket. -/
  | chainFrontier (ℓ : Key) (i : ChainIndex)
  /-- Chain frontier with a ticket of chain `i` of key `ℓ`. -/
  | chainTicket (ℓ : Key) (i : ChainIndex)
  /-- Chain address `j ≤ x − 2`, `D_ℓ = 0`; `atXm2` when `j = x − 2` (a ticket on failure). -/
  | chainDeep (ℓ : Key) (i : ChainIndex) (atXm2 : Bool)
  /-- Any chain query that is not free at a key with `D_ℓ = e_i`. -/
  | chainContact (ℓ : Key)
  /-- A fresh encoding query at key `ℓ`, whose signed codeword is `x`. -/
  | encoding (ℓ : Key) (x : Encoding)
  /-- A FORS leaf probe at `t`. -/
  | leafProbe (t : LeafAt)
  /-- A height-1 FORS probe over the pair `{t, t⊕1}`. -/
  | pairProbe (t : LeafAt)
  /-- A fresh digest query `(m, R)`. -/
  | digest (m : Message) (R : Randomness)
  /-- A signature on a fresh message. -/
  | sign (m : Message)
  /-- A signature on an already signed message (deterministic signer: no change). -/
  | signRepeat

/-- Paid steps: every hash query (the verifier's included) costs one; signatures and uniform sampling none. -/
def StepClass.cost : StepClass → ℕ
  | .noop => 0
  | .sign _ => 0
  | .signRepeat => 0
  | _ => 1

/-- Signatures used. -/
def StepClass.signs : StepClass → ℕ
  | .sign _ => 1
  | .signRepeat => 1
  | _ => 0

/-- Steps that change neither the cache, the signed set, the disclosures nor the pending set, so that their law
commutes with appending a completion. -/
def StepClass.IsLocal : StepClass → Prop
  | .digest _ _ => False
  | .sign _ => False
  | _ => True

/-! ## Exact laws of the fresh digest and of a signature -/

/-- A fresh digest `(m, R)`: it lands with probability `λ` with a uniform kept view, independent of the state. -/
noncomputable def digestLaw (σ : HState) (m : Message) (R : Randomness) : PMF HState :=
  (bern landE landE_le_one).bind fun landed =>
    if landed then (unif View).map (σ.landDigest m R) else PMF.pure (σ.missDigest m R)

/-- The end of the signer's scan from a start. -/
inductive ScanEnd
  /-- A cached landed randomizer, with its view. -/
  | sel (R : Randomness) (v : View)
  /-- An uncached randomizer that lands: a fresh uniform view. -/
  | landed
  /-- No landing within the attempts. -/
  | exhausted

/-- The signer's scan `R = R0 + i` for at most `A` attempts: a cached hit stops, a cached miss goes on, an uncached
randomizer lands with probability `λ`. -/
noncomputable def scanLaw (st : Randomness → CacheStatus) : ℕ → Randomness → PMF ScanEnd
  | 0, _ => PMF.pure .exhausted
  | A + 1, r =>
      match st r with
      | .hit v => PMF.pure (.sel r v)
      | .miss => scanLaw st A (succRand r)
      | .fresh => (bern landE landE_le_one).bind fun b =>
          if b then PMF.pure .landed else scanLaw st A (succRand r)

/-- A signature on a fresh message `m`: the scan from a uniform start `R0`, then the disclosure of the selected
cached view tagged `sel (m, R')` (the pair stays pending), a fresh uniform view, or nothing on no landing (the
counter searches succeed on `¬bad₀`, so a landing always gives a signature). -/
noncomputable def signLaw (σ : HState) (m : Message) : PMF HState :=
  ((unif Randomness).bind (scanLaw (σ.cache m) digestAttemptLimit)).bind fun o =>
    match o with
    | .sel R v => PMF.pure ((σ.disclose ⟨v, .sel ⟨.real m R, v⟩⟩).markSigned m)
    | .landed => (unif View).map fun v => (σ.disclose ⟨v, .uniform⟩).markSigned m
    | .exhausted => PMF.pure (σ.markSigned m)

/-! ## The kernel decomposition -/

/-- A law supported on the listed states. -/
def SupportedOn {α : Type} (μ : PMF α) (S : Set α) : Prop := μ.support ⊆ S

open Classical HState in
/-- **The kernel row of a step class.** `μ` is the law of the next hazard state after a step of class `s` at the non-bad
state `σ`. Notation: `σ⁺ = σ.withProbe`, `a_p = 1/(S − p)`; "known" labels are `lab` (opened, sibling opened, or held),
at the global disclosures. -/
def KernelRow (σ : HState) : StepClass → PMF HState → Prop
  | .noop, μ => μ = PMF.pure σ
  | .free, μ => μ = PMF.pure σ
  | .signRepeat, μ => μ = PMF.pure σ
  | .hitOnly, μ =>
      SupportedOn μ {σ.withProbe.setBad, σ.withProbe} ∧ μ σ.withProbe.setBad ≤ nuE
  | .chainFrontier ℓ i, μ =>
      σ.depth ℓ = none ∧
      SupportedOn μ {σ.withProbe.setBad, (σ.withProbe.setDepth ℓ i), σ.withProbe} ∧
      μ (σ.withProbe.setDepth ℓ i) ≤ aPE σ.probes ∧
      μ σ.withProbe.setBad ≤ (1 - μ (σ.withProbe.setDepth ℓ i)) * nuE
  | .chainTicket ℓ i, μ =>
      σ.depth ℓ = none ∧ (ℓ, i) ∈ σ.tickets ∧
      SupportedOn μ {σ.withProbe.setBad, (σ.withProbe.useTicket ℓ i)} ∧
      μ σ.withProbe.setBad ≤ gammaPE σ.probes
  | .chainDeep ℓ i atXm2, μ =>
      σ.depth ℓ = none ∧
      SupportedOn μ {σ.withProbe.setBad, if atXm2 then σ.withProbe.addTicket ℓ i else σ.withProbe} ∧
      μ σ.withProbe.setBad ≤ aPE σ.probes
  | .chainContact ℓ, μ =>
      (σ.depth ℓ).isSome ∧
      SupportedOn μ {σ.withProbe.setBad, σ.withProbe} ∧ μ σ.withProbe.setBad ≤ gammaPE σ.probes
  | .encoding ℓ x, μ =>
      TargetSum.Valid x ∧
      match σ.depth ℓ with
      | none =>
          SupportedOn μ ({σ.setBad, σ} ∪ Set.range (σ.addMark ℓ)) ∧ μ σ.setBad ≤ nuE ∧
            ∀ i, i ∉ σ.mark ℓ → μ (σ.addMark ℓ i) ≤ unitCount x i * nuE
      | some _ => SupportedOn μ {σ.setBad, σ} ∧ μ σ.setBad ≤ 36 * nuE
  | .leafProbe t, μ =>
      if t.2.2 ∈ openedIn σ.views t.1 t.2.1 then
        SupportedOn μ {σ.withProbe.setBad, σ.withProbe} ∧ μ σ.withProbe.setBad ≤ nuE
      else if σ.labIn σ.views t.1 t.2.1 t.2.2 then
        SupportedOn μ {σ.withProbe.setBad, σ.withProbe.addSkH t, σ.withProbe} ∧
          μ (σ.withProbe.addSkH t) ≤ aPE σ.probes ∧
          μ σ.withProbe.setBad ≤ (1 - μ (σ.withProbe.addSkH t)) * nuE
      else
        SupportedOn μ {σ.withProbe.addSkH t, σ.withProbe.addPre t, σ.withProbe} ∧
          μ (σ.withProbe.addSkH t) ≤ aPE σ.probes ∧
          μ (σ.withProbe.addPre t) ≤ (1 - μ (σ.withProbe.addSkH t)) * nuE
  | .pairProbe t, μ =>
      let s : LeafAt := (t.1, t.2.1, sib t.2.2)
      let known (u : LeafAt) : Prop := σ.labIn σ.views u.1 u.2.1 u.2.2
      if known t ∧ known s then
        SupportedOn μ {σ.withProbe.setBad, σ.withProbe} ∧ μ σ.withProbe.setBad ≤ nuE
      else if known t ∨ known s then
        let hidden : LeafAt := if known t then s else t
        SupportedOn μ {σ.withProbe.setBad, σ.withProbe.addLabH hidden, σ.withProbe} ∧
          μ (σ.withProbe.addLabH hidden) ≤ aPE σ.probes ∧
          μ σ.withProbe.setBad ≤ (1 - μ (σ.withProbe.addLabH hidden)) * nuE
      else
        SupportedOn μ {σ.withProbe.setBad, σ.withProbe} ∧
          μ σ.withProbe.setBad ≤ nuE + 2 * aPE σ.probes ^ 2
  | .digest m R, μ => σ.cache m R = .fresh ∧ μ = digestLaw σ m R
  | .sign m, μ => m ∉ σ.signed ∧ μ = signLaw σ m

/-! ## Successors of the rows -/

/-- The successors of a fresh digest: it lands with some view, or misses. -/
theorem mem_support_digestLaw {σ σ' : HState} {m : Message} {R : Randomness}
    (h : σ' ∈ (digestLaw σ m R).support) : (∃ v, σ' = σ.landDigest m R v) ∨ σ' = σ.missDigest m R := by
  unfold digestLaw at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨b, -, hb⟩ := h
  cases b
  · simp only [Bool.false_eq_true, ite_false, PMF.support_pure, Set.mem_singleton_iff] at hb
    exact Or.inr hb
  · simp only [ite_true, PMF.support_map, Set.mem_image] at hb
    obtain ⟨v, -, rfl⟩ := hb
    exact Or.inl ⟨v, rfl⟩

/-- The successors of a signature: one more disclosure and `m` signed, or `m` signed only. -/
theorem mem_support_signLaw {σ σ' : HState} {m : Message} (h : σ' ∈ (signLaw σ m).support) :
    (∃ d, σ' = (σ.disclose d).markSigned m) ∨ σ' = σ.markSigned m := by
  unfold signLaw at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨o, -, ho⟩ := h
  cases o with
  | sel R v =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
      exact Or.inl ⟨_, ho⟩
  | landed =>
      simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨v, -, rfl⟩ := ho
      exact Or.inl ⟨_, rfl⟩
  | exhausted =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
      exact Or.inr ho

/-- The successors of a local row: at most `cost` more probes, and the cache, the cached and signed messages, the
disclosures, the pending set and `L` unchanged. -/
theorem KernelRow.local_succ {σ : HState} {s : StepClass} {μ : PMF HState} (h : KernelRow σ s μ)
    (hs : s.IsLocal) {σ' : HState} (hσ' : σ' ∈ μ.support) :
    σ'.probes ≤ σ.probes + s.cost ∧ σ'.cache = σ.cache ∧ σ'.cachedMsgs = σ.cachedMsgs ∧
      σ'.signed = σ.signed ∧ σ'.views = σ.views ∧ σ'.pending = σ.pending ∧
      σ'.landedLive = σ.landedLive := by
  cases s with
  | noop | free | signRepeat =>
      rw [show μ = PMF.pure σ from h, PMF.support_pure, Set.mem_singleton_iff] at hσ'
      subst hσ'
      simp
  | hitOnly =>
      rcases h.1 hσ' with rfl | rfl <;> simp [HState.withProbe, HState.setBad, StepClass.cost]
  | chainFrontier ℓ i =>
      rcases h.2.1 hσ' with rfl | rfl | rfl <;>
        simp [HState.withProbe, HState.setBad, HState.setDepth, StepClass.cost]
  | chainTicket ℓ i =>
      rcases h.2.2.1 hσ' with rfl | rfl <;>
        simp [HState.withProbe, HState.setBad, HState.useTicket, StepClass.cost]
  | chainDeep ℓ i b =>
      rcases h.2.1 hσ' with rfl | h'
      · simp [HState.withProbe, HState.setBad, StepClass.cost]
      · cases b <;> (rw [Set.mem_singleton_iff] at h'; subst h'; simp [HState.withProbe, HState.addTicket,
          StepClass.cost])
  | chainContact ℓ =>
      rcases h.2.1 hσ' with rfl | rfl <;> simp [HState.withProbe, HState.setBad, StepClass.cost]
  | encoding ℓ x =>
      obtain ⟨-, h⟩ := h
      cases hd : σ.depth ℓ <;> rw [hd] at h <;> simp only at h
      · rcases h.1 hσ' with (rfl | rfl) | ⟨i, rfl⟩ <;> simp [HState.setBad, HState.addMark, StepClass.cost]
      · rcases h.1 hσ' with rfl | rfl <;> simp [HState.setBad, StepClass.cost]
  | leafProbe t =>
      simp only [KernelRow] at h
      split_ifs at h
      · rcases h.1 hσ' with rfl | rfl <;> simp [HState.withProbe, HState.setBad, StepClass.cost]
      · rcases h.1 hσ' with rfl | rfl | rfl <;>
          simp [HState.withProbe, HState.setBad, HState.addSkH, StepClass.cost]
      · rcases h.1 hσ' with rfl | rfl | rfl <;>
          simp [HState.withProbe, HState.addSkH, HState.addPre, StepClass.cost]
  | pairProbe t =>
      simp only [KernelRow] at h
      split_ifs at h <;>
        (have h' := h.1 hσ'
         simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
         rcases h' with rfl | rfl | rfl <;>
           simp [HState.withProbe, HState.setBad, HState.addLabH, StepClass.cost])
  | digest m R => exact hs.elim
  | sign m => exact hs.elim

/-- Successors of a row have at most one more probe, and none for steps that are not paid. -/
theorem KernelRow.probes_le {σ : HState} {s : StepClass} {μ : PMF HState} (h : KernelRow σ s μ) :
    ∀ σ' ∈ μ.support, σ'.probes ≤ σ.probes + s.cost := by
  intro σ' hσ'
  cases s with
  | digest m R =>
      rcases mem_support_digestLaw (h.2 ▸ hσ') with ⟨v, rfl⟩ | rfl <;>
        simp [HState.landDigest, HState.missDigest, StepClass.cost]
  | sign m =>
      rcases mem_support_signLaw (h.2 ▸ hσ') with ⟨d, rfl⟩ | rfl <;>
        simp [HState.disclose, HState.markSigned, StepClass.cost]
  | _ => exact (h.local_succ trivial hσ').1

/-- A local step changes neither the cache, the cached and signed messages, the disclosures nor the pending set; it
changes only `p`, flags, WOTS data and `bad`. -/
theorem KernelRow.local_frozen {σ : HState} {s : StepClass} {μ : PMF HState} (h : KernelRow σ s μ)
    (hs : s.IsLocal) : ∀ σ' ∈ μ.support, σ'.cache = σ.cache ∧ σ'.cachedMsgs = σ.cachedMsgs ∧
      σ'.signed = σ.signed ∧ σ'.views = σ.views ∧ σ'.pending = σ.pending ∧ σ'.landedLive = σ.landedLive :=
  fun _ hσ' => (h.local_succ hs hσ').2

end leanSphincs.Rom
