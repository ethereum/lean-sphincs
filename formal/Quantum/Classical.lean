module

public import Quantum.Model
public import Proof.Transfer.Sponge
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.OracleComp.EvalDist.Sum

@[expose] public section

/-!
# The QRPM on classical programs is the classical random-permutation model

The bridge of `quantum-security/qrpm-design.md`, §2 ("the two agree on classical programs"),
between the quantum model of `Quantum/Model.lean`, which draws the whole permutation uniformly
before the program runs, and the classical model of `Model/RandomPermutation.lean`, which draws
`π` lazily, one edge per fresh query. Two facts:

* **Lazy sampling is uniform sampling.** For a finite `PermutationState`, an algorithm over coins,
  `π` and `π⁻¹` (`unifSpec + permutationOracleSpec PermutationState`) run against the lazily sampled
  permutation (`lazyPermutationOracles`, which at `PermutationState = KeccakState` is the model's
  `lazyRandomPermutationOracles`) from no edge has the output distribution of the uniform mixture,
  over all `|PermutationState|!` permutations `π`, of the algorithm with `π` and `π⁻¹` fixed
  (`fixedPermutationOracles π`): `evalDist_lazy_eq`. The induction is on the algorithm, from any
  edge list `E` that is a partial bijection: the lazy run from `E` is the average over the
  `(|PermutationState| - |E|)!` permutations extending `E` (`factorial_mul_prEvent_lazy`), because a
  fresh forward answer, uniform outside the current range, splits the extensions of `E` into fibers
  of equal size (`card_permExtensions`), and likewise for an inverse answer.
* **Classical calls of the quantum oracle are classical queries.** `ClassicalOn R x pa Φ` says
  that the quantum program `x` runs against the runtime `R` as the classical sampler `pa`: its
  branch at each value `a` is the probability that `pa` returns `a` times one fixed map `Φ`. It is
  closed under sequencing (`ClassicalOn.bind`) and passes through `OracleComp.toQuantumAt`
  (`classicalOn_toQuantumAt`). The basis-state calls `qrpmImpl e B` (coins, then basis calls of
  `π` and `π⁻¹` at `e t`, read back through `e`, the calls the challenger of `Quantum/Game.lean`
  makes) run against `permutationRuntime π` as the fixed permutation `e⁻¹ ∘ π ∘ e`
  (`classicalOn_qrpmImpl`). With the first fact, a program that runs classically against every
  `π` has in the QRPM the distribution of its classical algorithm under the lazily sampled
  permutation (`qrpmEvalDistMap_of_classicalOn`), in particular every classical algorithm run by
  basis-state calls (`qrpmEvalDistMap_toQuantumAt_qrpmImpl`).
-/

open OracleComp OracleSpec MeasureTheory leanSphincs.Model Quantum
open leanSphincs.Transfer (prEvent_uniformAvoiding mem_of_fwdLookup_eq_some fwdLookup_eq_none_iff
  mem_of_invLookup_eq_some invLookup_eq_none_iff)
open scoped ENNReal Kronecker

universe u₁ v₁

namespace leanSphincs.Quantum

/-! ## Lazy and eager sampling of a permutation -/

section LazyEager

variable {PermutationState : Type} [Fintype PermutationState] [DecidableEq PermutationState]

/-- A log of edges is a partial bijection: its inputs are distinct and its outputs are
distinct. The lazily sampled permutation keeps its log a partial bijection. -/
def IsPartialPerm (E : PermutationEdges PermutationState) : Prop :=
  (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup

omit [Fintype PermutationState] [DecidableEq PermutationState] in
/-- The empty log is a partial bijection. -/
theorem isPartialPerm_nil : IsPartialPerm ([] : PermutationEdges PermutationState) :=
  ⟨List.nodup_nil, List.nodup_nil⟩

omit [Fintype PermutationState] [DecidableEq PermutationState] in
/-- Adding an edge with a fresh input and a fresh output keeps a partial bijection. -/
theorem isPartialPerm_cons {E : PermutationEdges PermutationState}
    (hE : IsPartialPerm E) {x y : PermutationState}
    (hx : x ∉ E.map Prod.fst) (hy : y ∉ E.map Prod.snd) : IsPartialPerm ((x, y) :: E) :=
  ⟨List.nodup_cons.mpr ⟨hx, hE.1⟩, List.nodup_cons.mpr ⟨hy, hE.2⟩⟩

/-- A partial bijection extends to a permutation of `PermutationState`. -/
theorem exists_perm_extends {E : PermutationEdges PermutationState} (hE : IsPartialPerm E) :
    ∃ π : Equiv.Perm PermutationState, ∀ e ∈ E, π e.1 = e.2 := by
  classical
  let f : {e // e ∈ E} → PermutationState := fun e ↦ e.1.1
  let g : {e // e ∈ E} → PermutationState := fun e ↦ e.1.2
  have hf : Function.Injective f := fun e e' h ↦
    Subtype.ext (List.inj_on_of_nodup_map hE.1 e.2 e'.2 h)
  have hg : Function.Injective g := fun e e' h ↦
    Subtype.ext (List.inj_on_of_nodup_map hE.2 e.2 e'.2 h)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨π, fun e he ↦ hπ ⟨e, he⟩⟩

/-- The permutations of `PermutationState` that extend the edge list `E`. -/
def permExtensions (E : PermutationEdges PermutationState) : Finset (Equiv.Perm PermutationState) :=
  Finset.univ.filter fun π ↦ ∀ e ∈ E, π e.1 = e.2

theorem mem_permExtensions {E : PermutationEdges PermutationState}
    {π : Equiv.Perm PermutationState} :
    π ∈ permExtensions E ↔ ∀ e ∈ E, π e.1 = e.2 := by
  simp [permExtensions]

theorem mem_permExtensions_cons {E : PermutationEdges PermutationState} {e : PermutationState
    × PermutationState} {π : Equiv.Perm PermutationState} :
    π ∈ permExtensions (e :: E) ↔ π e.1 = e.2 ∧ π ∈ permExtensions E := by
  simp [mem_permExtensions]

/-- Splitting the extensions of `E` by the value `pick π` of a fresh point: the sum over the
extensions is the sum, over the unused values `z`, of the sum over the extensions of `E` with the
edge `mk z` added. -/
theorem sum_permExtensions_fiber {β : Type*} [AddCommMonoid β]
    {E : PermutationEdges PermutationState}
    (l : List PermutationState) (pick : Equiv.Perm PermutationState → PermutationState)
      (mk : PermutationState → PermutationState × PermutationState)
    (hpick : ∀ π ∈ permExtensions E, pick π ∉ l)
    (hmk : ∀ z π, π (mk z).1 = (mk z).2 ↔ pick π = z) (f : Equiv.Perm PermutationState → β) :
    ∑ π ∈ permExtensions E, f π =
      ∑ z ∈ Finset.univ.filter (· ∉ l), ∑ π ∈ permExtensions (mk z :: E), f π := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (t := Finset.univ.filter (· ∉ l))
    fun π hπ ↦ by simpa using hpick π hπ]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext π
  simp only [Finset.mem_filter, mem_permExtensions_cons, hmk]
  tauto

/-- An extension of `E` sends an input outside `E` to an output outside `E`. -/
theorem apply_notMem_snd {E : PermutationEdges PermutationState} {π : Equiv.Perm PermutationState}
    (hπ : π ∈ permExtensions E) {x : PermutationState} (hx : x ∉ E.map Prod.fst) :
    π x ∉ E.map Prod.snd := by
  simp only [List.mem_map] at hx ⊢
  rintro ⟨e, he, hex⟩
  refine hx ⟨e, he, π.injective ?_⟩
  rw [mem_permExtensions.mp hπ e he, hex]

/-- An extension of `E` sends an output outside `E` back to an input outside `E`. -/
theorem symm_apply_notMem_fst {E : PermutationEdges PermutationState}
    {π : Equiv.Perm PermutationState}
    (hπ : π ∈ permExtensions E) {y : PermutationState} (hy : y ∉ E.map Prod.snd) :
    π.symm y ∉ E.map Prod.fst := by
  simp only [List.mem_map] at hy ⊢
  rintro ⟨e, he, hey⟩
  refine hy ⟨e, he, ?_⟩
  rw [← mem_permExtensions.mp hπ e he, hey, Equiv.apply_symm_apply]

theorem card_filter_notMem {l : List PermutationState} (hl : l.Nodup) :
    (Finset.univ.filter (· ∉ l)).card = Fintype.card PermutationState - l.length := by
  have h : Finset.univ.filter (· ∉ l) = l.toFinsetᶜ := by
    ext
    simp
  rw [h, Finset.card_compl, List.toFinset_card_of_nodup hl]

omit [DecidableEq PermutationState] in
theorem length_lt_card {l : List PermutationState} (hl : l.Nodup)
    {x : PermutationState} (hx : x ∉ l) :
    l.length < Fintype.card PermutationState := by
  have := (List.nodup_cons.mpr ⟨hx, hl⟩).length_le_card
  simpa using this

theorem exists_notMem_of_length_lt {l : List PermutationState}
    (h : l.length < Fintype.card PermutationState) :
    ∃ x, x ∉ l := by
  by_contra hne
  push Not at hne
  have h1 : (Finset.univ : Finset PermutationState).card ≤ l.toFinset.card :=
    Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hne x)
  have h2 := List.toFinset_card_le l
  rw [Finset.card_univ] at h1
  omega

/-- **The number of permutations extending a partial bijection** `E` is `(|PermutationState| -
|E|)!`. -/
theorem card_permExtensions {E : PermutationEdges PermutationState} (hE : IsPartialPerm E) :
    (permExtensions E).card = (Fintype.card PermutationState - E.length).factorial := by
  induction h : Fintype.card PermutationState - E.length generalizing E with
  | zero =>
    have hall : ∀ x, x ∈ E.map Prod.fst := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := hne
      have := length_lt_card hE.1 hx
      simp only [List.length_map] at this
      omega
    obtain ⟨π, hπ⟩ := exists_perm_extends hE
    rw [Nat.factorial_zero, Finset.card_eq_one]
    refine ⟨π, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_permExtensions.mpr hπ, fun φ hφ ↦ Equiv.ext fun x ↦ ?_⟩⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hall x)
    rw [mem_permExtensions.mp hφ e he, hπ e he]
  | succ n ih =>
    obtain ⟨x, hx⟩ : ∃ x, x ∉ E.map Prod.fst :=
      exists_notMem_of_length_lt (by simp only [List.length_map]; omega)
    rw [Finset.card_eq_sum_ones, sum_permExtensions_fiber (E.map Prod.snd) (fun π ↦ π x)
      (fun z ↦ (x, z)) (fun π hπ ↦ apply_notMem_snd hπ hx) (fun _ _ ↦ Iff.rfl)]
    have hfib : ∀ z ∈ Finset.univ.filter (· ∉ E.map Prod.snd),
        ∑ π ∈ permExtensions ((x, z) :: E), (1 : ℕ) = n.factorial := by
      intro z hz
      rw [← Finset.card_eq_sum_ones]
      refine ih (isPartialPerm_cons hE hx (Finset.mem_filter.mp hz).2) ?_
      simp only [List.length_cons]
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_filter_notMem hE.2, smul_eq_mul,
      List.length_map, h, Nat.factorial_succ]

theorem apply_eq_of_mem_permExtensions {E : PermutationEdges PermutationState}
    {π : Equiv.Perm PermutationState}
    (hπ : π ∈ permExtensions E) {x y : PermutationState} (h : (x, y) ∈ E) : π x = y :=
  mem_permExtensions.mp hπ _ h

theorem apply_eq_of_mem_permExtensions_cons {E : PermutationEdges PermutationState}
    {π : Equiv.Perm PermutationState}
    {x y : PermutationState} (hπ : π ∈ permExtensions ((x, y) :: E)) : π x = y :=
  (mem_permExtensions_cons.mp hπ).1

omit [Fintype PermutationState] [DecidableEq PermutationState] in
theorem factorial_succ_mul_inv (m : ℕ) :
    ((m + 1).factorial : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ = m.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

variable [SampleableType PermutationState]

/-- A uniform draw outside a duplicate-free list `l` that misses some point hits each point
outside `l` with probability `1 / (|PermutationState| - |l|)`, and a point of `l` never. -/
theorem prEvent_uniformAvoiding_eq {l : List PermutationState} (hl : l.Nodup) (h : ∃ y,
    y ∉ l) (y : PermutationState) :
    Pr{let z ← uniformAvoiding l}[z = y] =
      if y ∈ l then 0 else ((Fintype.card PermutationState - l.length : ℕ) : ℝ≥0∞)⁻¹ := by
  refine (prEvent_uniformAvoiding h (· = y)).trans ?_
  have hc : (Finset.univ.filter fun z ↦ z ∉ l).card = Fintype.card PermutationState - l.length :=
    card_filter_notMem hl
  rw [hc]
  split_ifs with hy
  · have : (Finset.univ.filter fun z ↦ z ∉ l ∧ z = y) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      rintro hz rfl
      exact hz hy
    rw [this, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  · have : (Finset.univ.filter fun z ↦ z ∉ l ∧ z = y) = {y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro rfl
        exact ⟨hy, rfl⟩
    rw [this, Finset.card_singleton, Nat.cast_one, one_div]

/-- The classical model's oracles over any finite `PermutationState`: coins forwarded, `π` and `π⁻¹`
the lazily sampled permutation. At `PermutationState = KeccakState` it is the model's
`lazyRandomPermutationOracles`. -/
noncomputable def lazyPermutationOracles :
    QueryImpl (unifSpec + permutationOracleSpec PermutationState) (StateT
      (PermutationEdges PermutationState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => lazyRandomPermutation q

omit [SampleableType PermutationState] in
/-- The classical model's oracles answered by a fixed permutation `π`: coins forwarded, `π`
itself and `π⁻¹`. -/
noncomputable def fixedPermutationOracles (π : Equiv.Perm PermutationState) :
    QueryImpl (unifSpec + permutationOracleSpec PermutationState) ProbComp
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (π x)
  | .inr (.inverse y) => pure (π.symm y)

/-- A computation over the coins alone, run against the lazy oracles, leaves the edges as they
are. -/
theorem run_simulateQ_lazyPermutationOracles_liftM {α : Type} (p : ProbComp α)
    (E : PermutationEdges PermutationState) :
    (simulateQ lazyPermutationOracles
      (liftM p : OracleComp
        (unifSpec + permutationOracleSpec PermutationState) α)).run E = (·, E) <$> p := by
  rw [← liftComp_eq_liftM]
  induction p using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind n k ih =>
    have hq : simulateQ lazyPermutationOracles (liftComp (liftM (unifSpec.query n) : ProbComp _)
        (unifSpec + permutationOracleSpec PermutationState)) =
          (liftM (unifSpec.query n) : StateT
            (PermutationEdges PermutationState) ProbComp (Fin (n + 1))) := by
      rw [liftComp_liftM_query, OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query,
        simulateQ_spec_query]
      rfl
    rw [liftComp_bind, simulateQ_bind, hq, StateT.run_bind]
    simp only [ih]
    rfl

/-- **Lazy sampling from a partial bijection is uniform extension.** Run from an edge list `E` that
is a partial bijection, the lazily sampled permutation gives every output the average, over the
`(|PermutationState| - |E|)!` permutations extending `E`, of its probability against that
permutation. -/
theorem factorial_mul_prEvent_lazy {α : Type}
    (oa : OracleComp (unifSpec + permutationOracleSpec PermutationState) α)
      {E : PermutationEdges PermutationState}
    (hE : IsPartialPerm E) (a : α) :
    ((Fintype.card PermutationState - E.length).factorial : ℝ≥0∞) *
        Pr{let z ← (simulateQ lazyPermutationOracles oa).run' E}[z = a] =
      ∑ π ∈ permExtensions E, Pr{let z ← simulateQ (fixedPermutationOracles π) oa}[z = a] := by
  classical
  induction oa using OracleComp.inductionOn generalizing E with
  | pure b =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, Finset.sum_const,
      card_permExtensions hE, nsmul_eq_mul]
  | query_bind t k ih =>
    have hlazy : (simulateQ lazyPermutationOracles
        (liftM ((unifSpec + permutationOracleSpec PermutationState).query t) >>= k)).run' E =
          (lazyPermutationOracles t).run E >>= fun p ↦
            (simulateQ lazyPermutationOracles (k p.1)).run' p.2 := by
      simp [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    have heager (π : Equiv.Perm PermutationState) :
        simulateQ (fixedPermutationOracles π)
          (liftM ((unifSpec + permutationOracleSpec PermutationState).query t) >>= k) =
          fixedPermutationOracles π t >>= fun u ↦ simulateQ (fixedPermutationOracles π) (k u) := by
      simp [simulateQ_bind]
    change _ * Pr{let z ← (simulateQ lazyPermutationOracles
        (liftM ((unifSpec + permutationOracleSpec PermutationState).query t) >>= k)).run' E}[z
          = a] =
      ∑ π ∈ permExtensions E, Pr{let z ← (simulateQ (fixedPermutationOracles π)
        (liftM ((unifSpec + permutationOracleSpec PermutationState).query t) >>= k))}[z = a]
    simp only [hlazy, heager]
    rcases t with n | (x | y)
    · have hrun : (lazyPermutationOracles (PermutationState := PermutationState) (.inl n)).run E =
          ((liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u ↦ pure (u, E)) := rfl
      have he (π : Equiv.Perm PermutationState) : fixedPermutationOracles π (.inl n) =
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      simp only [hrun, he, bind_assoc, pure_bind, prEvent_bind_eq_sum_fintype]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_left_comm, ih u hE, Finset.mul_sum]
      rfl
    · cases hx : forwardLookup E x with
      | some y =>
        have hrun : (lazyPermutationOracles (PermutationState := PermutationState) (.inr
          (.forward x))).run E = pure (y, E) := by
          simp [lazyPermutationOracles, lazyRandomPermutation, hx]
        simp only [hrun, fixedPermutationOracles, pure_bind]
        rw [ih y hE]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        rw [apply_eq_of_mem_permExtensions hπ (mem_of_fwdLookup_eq_some hx)]
      | none =>
        have hx' : x ∉ E.map Prod.fst := fwdLookup_eq_none_iff.mp hx
        have hlt : E.length < Fintype.card PermutationState := by
          simpa using length_lt_card hE.1 hx'
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card PermutationState - E.length = m + 1 :=
          ⟨Fintype.card PermutationState - E.length - 1, by omega⟩
        have hfree : ∃ y, y ∉ E.map Prod.snd := exists_notMem_of_length_lt (by simpa using hlt)
        have hrun : (lazyPermutationOracles (PermutationState := PermutationState)
          (.inr (.forward x))).run E =
            (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) := by
          simp [lazyPermutationOracles, lazyRandomPermutation, hx]
        simp only [hrun, fixedPermutationOracles, pure_bind, bind_map_left]
        rw [prEvent_bind_eq_sum_fintype, sum_permExtensions_fiber (E.map Prod.snd)
          (fun π ↦ π x) (fun z ↦ (x, z)) (fun π hπ ↦ apply_notMem_snd hπ hx')
          (fun _ _ ↦ Iff.rfl), Finset.mul_sum,
          ← Finset.sum_filter_of_ne (s := Finset.univ) (p := (· ∉ E.map Prod.snd))]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hy' := (Finset.mem_filter.mp hy).2
          have hm' : Fintype.card PermutationState - ((x, y) :: E).length = m := by
            simp only [List.length_cons]
            omega
          rw [prEvent_uniformAvoiding_eq hE.2 hfree, ite_eq_right hy', List.length_map, hm,
            ← mul_assoc, factorial_succ_mul_inv, ← hm', ih y (isPartialPerm_cons hE hx' hy')]
          refine Finset.sum_congr rfl fun π hπ ↦ ?_
          rw [apply_eq_of_mem_permExtensions_cons hπ]
        · intro y _ hne
          by_contra hy
          refine hne ?_
          rw [prEvent_uniformAvoiding_eq hE.2 hfree, ite_eq_left hy, zero_mul, mul_zero]
    · cases hy : inverseLookup E y with
      | some x =>
        have hrun : (lazyPermutationOracles (PermutationState := PermutationState) (.inr
          (.inverse y))).run E = pure (x, E) := by
          simp [lazyPermutationOracles, lazyRandomPermutation, hy]
        simp only [hrun, fixedPermutationOracles, pure_bind]
        rw [ih x hE]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        rw [(Equiv.symm_apply_eq π).mpr
          (apply_eq_of_mem_permExtensions hπ (mem_of_invLookup_eq_some hy)).symm]
      | none =>
        have hy' : y ∉ E.map Prod.snd := invLookup_eq_none_iff.mp hy
        have hlt : E.length < Fintype.card PermutationState := by
          simpa using length_lt_card hE.2 hy'
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card PermutationState - E.length = m + 1 :=
          ⟨Fintype.card PermutationState - E.length - 1, by omega⟩
        have hfree : ∃ x, x ∉ E.map Prod.fst := exists_notMem_of_length_lt (by simpa using hlt)
        have hrun : (lazyPermutationOracles (PermutationState := PermutationState)
          (.inr (.inverse y))).run E =
            (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) := by
          simp [lazyPermutationOracles, lazyRandomPermutation, hy]
        simp only [hrun, fixedPermutationOracles, pure_bind, bind_map_left]
        rw [prEvent_bind_eq_sum_fintype, sum_permExtensions_fiber (E.map Prod.fst)
          (fun π ↦ π.symm y) (fun z ↦ (z, y)) (fun π hπ ↦ symm_apply_notMem_fst hπ hy')
          (fun _ π ↦ ((Equiv.symm_apply_eq π).trans eq_comm).symm), Finset.mul_sum,
          ← Finset.sum_filter_of_ne (s := Finset.univ) (p := (· ∉ E.map Prod.fst))]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := (Finset.mem_filter.mp hx).2
          have hm' : Fintype.card PermutationState - ((x, y) :: E).length = m := by
            simp only [List.length_cons]
            omega
          rw [prEvent_uniformAvoiding_eq hE.1 hfree, ite_eq_right hx', List.length_map, hm,
            ← mul_assoc, factorial_succ_mul_inv, ← hm', ih x (isPartialPerm_cons hE hx' hy')]
          refine Finset.sum_congr rfl fun π hπ ↦ ?_
          rw [(Equiv.symm_apply_eq π).mpr (apply_eq_of_mem_permExtensions_cons hπ).symm]
        · intro x _ hne
          by_contra hx
          refine hne ?_
          rw [prEvent_uniformAvoiding_eq hE.1 hfree, ite_eq_left hx, zero_mul, mul_zero]

/-- **Lazy sampling is uniform sampling.** The lazily sampled permutation, run from no edge, gives
every output the average, over all `|PermutationState|!` permutations `π`, of its probability when
`π` and `π⁻¹` are answered by that fixed permutation. -/
theorem prEvent_lazy_eq {α : Type} (oa : OracleComp
    (unifSpec + permutationOracleSpec PermutationState) α)
    (a : α) :
    Pr{let z ← (simulateQ lazyPermutationOracles oa).run' []}[z = a] =
      ((Fintype.card PermutationState).factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm PermutationState,
          Pr{let z ← simulateQ (fixedPermutationOracles π) oa}[z = a] := by
  have h := factorial_mul_prEvent_lazy oa isPartialPerm_nil a
  have hext : permExtensions ([] : PermutationEdges PermutationState) = Finset.univ := by
    ext
    simp [permExtensions]
  rw [hext, List.length_nil, Nat.sub_zero] at h
  rw [← h, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero])
    (ENNReal.natCast_ne_top _), one_mul]

/-- **Lazy sampling is uniform sampling**, as output measures: the run of the lazily sampled
permutation from no edge is the uniform mixture of the runs against fixed permutations. -/
theorem evalDist_lazy_eq {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + permutationOracleSpec PermutationState) α) :
    𝒟[(simulateQ lazyPermutationOracles oa).run' []] =
      ((Fintype.card PermutationState).factorial : ℝ≥0∞)⁻¹ •
        ∑ π : Equiv.Perm PermutationState, 𝒟[simulateQ (fixedPermutationOracles π) oa] := by
  classical
  ext s hs
  have hP (m : ProbComp α) :
      𝒟[m] s = ∑' x, if x ∈ s then Pr{let z ← m}[z = x] else 0 := by
    rw [← prEvent_eq_tsum_ite, prEvent_eq_evalDist m (· ∈ s) hs.mem, Set.ofPred_mem_eq]
  rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  simp only [hP, prEvent_lazy_eq]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  split_ifs <;> simp

end LazyEager

/-! ## Classical programs against a quantum runtime -/

section Runtime

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {A B C : QReg}

/-- **A program that runs as a classical sampler against `R`, through the map `Φ`**: its branch
at each value `a` is the probability that `pa` returns `a` times `Φ`, a map on the program
register and the runtime's private register that does not depend on `a`. A program on a fixed
register that only reads classical answers has `Φ = id`. -/
def ClassicalOn {α : Type} (x : QComp spec A B α) (pa : ProbComp α)
    (Φ : MatrixMap (A × R.D) (B × R.D)) : Prop :=
  ∀ a, (R.run₂ .instruments x).branch a = ((Pr{let z ← pa}[z = a]).toReal : ℂ) • Φ

variable {R}

/-- A program that returns at once runs as the sampler that returns at once. -/
theorem classicalOn_pure {α : Type} (x : α) :
    ClassicalOn R (QuantumComp₂.pure x : QComp spec B B α) (pure x) LinearMap.id := by
  classical
  intro a
  rw [QuantumRuntime.run₂_pure, prEvent_pure]
  by_cases h : a = x
  · subst h
    simp
  · simp [Ne.symm h, SubInstrument.branch_pure_of_ne h]

/-- A local operation with one outcome runs as the sampler of that outcome, through its unique
branch framed by the runtime's private register. -/
theorem classicalOn_act (p : SubInstrument A B Unit) :
    ClassicalOn R (QComp.act (spec := spec) p) (pure ()) ((p.frame R.D).branch ()) := by
  intro a
  rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure, prEvent_pure,
    ite_eq_left (Subsingleton.elim _ _)]
  simp

/-- The sampler and the map of a program that runs classically can be rewritten. -/
theorem ClassicalOn.congr {α : Type} {x : QComp spec A B α} {pa pb : ProbComp α}
    {Φ Ψ : MatrixMap (A × R.D) (B × R.D)} (h : ClassicalOn R x pa Φ) (hpa : pa = pb)
    (hΦ : Φ = Ψ) : ClassicalOn R x pb Ψ :=
  hpa ▸ hΦ ▸ h

/-- Sequencing programs that run as classical samplers runs as the sequenced sampler, through
the composite map. -/
theorem ClassicalOn.bind {α β : Type} {x : QComp spec A B α} {pa : ProbComp α}
    {Φ : MatrixMap (A × R.D) (B × R.D)} {k : α → QComp spec B C β} {pk : α → ProbComp β}
    {Ψ : MatrixMap (B × R.D) (C × R.D)} (hx : ClassicalOn R x pa Φ)
    (hk : ∀ a, ClassicalOn R (k a) (pk a) Ψ) :
    ClassicalOn R (x.bind k) (pa >>= pk) (Ψ ∘ₗ Φ) := by
  intro c
  have hne (a : α) : Pr{let z ← pa}[z = a] * Pr{let z ← pk a}[z = c] ≠ ∞ :=
    ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _)
  have hsum : ∑' a, Pr{let z ← pa}[z = a] * Pr{let z ← pk a}[z = c] ≠ ∞ := by
    rw [← prEvent_bind_eq_tsum]
    exact prEvent_ne_top _
  refine LinearMap.ext fun ρ ↦ ?_
  rw [QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_apply, prEvent_bind_eq_tsum,
    ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum, LinearMap.smul_apply,
    ← (Complex.summable_ofReal.mpr (ENNReal.summable_toReal hsum)).tsum_smul_const]
  refine tsum_congr fun a ↦ ?_
  simp only [hx a, hk a c, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul,
    ENNReal.toReal_mul, Complex.ofReal_mul]

/-- Sequencing programs on a fixed register that run classically through the identity. -/
theorem ClassicalOn.bind_id {α β : Type} {x : QComp spec B B α} {pa : ProbComp α}
    {k : α → QComp spec B B β} {pk : α → ProbComp β} (hx : ClassicalOn R x pa LinearMap.id)
    (hk : ∀ a, ClassicalOn R (k a) (pk a) LinearMap.id) :
    ClassicalOn R (x.bind k) (pa >>= pk) LinearMap.id :=
  (hx.bind hk).congr rfl (LinearMap.id_comp _)

/-- Relabelling the value of a program that runs as a classical sampler relabels the sampler. -/
theorem ClassicalOn.map {α β : Type} {x : QComp spec B B α} {pa : ProbComp α}
    (hx : ClassicalOn R x pa LinearMap.id) (g : α → β) :
    ClassicalOn R (x.map g) (g <$> pa) LinearMap.id := by
  rw [QuantumComp₂.map_eq_bind_pure, map_eq_bind_pure_comp]
  exact hx.bind_id fun a ↦ classicalOn_pure (g a)

/-- **A classical algorithm whose queries run as classical samplers**: if every answer program
`q t` runs as `impl t` against `R`, the algorithm `oa` run by these programs runs as
`simulateQ impl oa`. -/
theorem classicalOn_toQuantumAt {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {q : QueryImpl ospec (QComp spec B B)} {impl : QueryImpl ospec ProbComp}
    (hq : ∀ t, ClassicalOn R (q t) (impl t) LinearMap.id) {α : Type} (oa : OracleComp ospec α) :
    ClassicalOn R (oa.toQuantumAt q) (simulateQ impl oa) LinearMap.id := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    rw [toQuantumAt_pure, simulateQ_pure]
    exact classicalOn_pure x
  | query_bind t k ih =>
    rw [toQuantumAt_query_bind, simulateQ_bind, simulateQ_spec_query]
    exact (hq t).bind_id ih

/-- A program that runs as the sampler `pa` through the identity has as outcome measure the
output measure of `pa` scaled by the trace of the input substate. -/
theorem ClassicalOn.outcomeMeasure {α : Type} [MeasurableSpace α] {x : QComp spec B B α}
    {pa : ProbComp α} (h : ClassicalOn R x pa LinearMap.id) (ρ : SubState (B × R.D)) :
    (R.run₂ .instruments x).outcomeMeasure ρ = ENNReal.ofReal ρ.matrix.trace.re • 𝒟[pa] := by
  classical
  ext s hs
  rw [DSubInstrument.outcomeMeasure_apply _ _ hs, smul_apply, smul_eq_mul]
  unfold ClassicalOn at h
  simp_rw [h, LinearMap.smul_apply, LinearMap.id_apply, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (prEvent_ne_top _)]
  calc
    _ = ENNReal.ofReal ρ.matrix.trace.re *
        ∑' a, if a ∈ s then Pr{let z ← pa}[z = a] else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a ↦ ?_
      by_cases ha : a ∈ s <;> simp [ha, mul_comm]
    _ = _ := by
      congr 1
      rw [← OracleComp.prEvent_eq_tsum_ite]
      exact prEvent_eq_evalDist pa (· ∈ s) hs.mem

end Runtime

/-! ## Basis-state calls of the quantum oracle -/

section Permutation

variable {PermutationState : Type} [Fintype PermutationState] [DecidableEq PermutationState]
    [AddCommGroup PermutationState]

/-- The oracle of `π` as an emulated oracle of VCVio: the oracle unitary of each port, beside
the trivial private register. -/
noncomputable def permutationEmulated (π : Equiv.Perm PermutationState) :
    EmulatedOracle PermutationPort fun _ ↦ QReg.of (PermutationState × PermutationState) where
  S := QReg.of Unit
  init := SubState.basis ()
  U p := oracleUnitary ⇑(portPermutation π p) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  unitary _ := Matrix.kronecker_mem_unitary (oracleUnitary_mem_unitaryGroup _) (one_mem _)

/-- The runtime of the oracle of `π` is the runtime of its emulated oracle. -/
theorem permutationRuntime_eq_toRuntime (π : Equiv.Perm PermutationState) :
    permutationRuntime π = (permutationEmulated π).toRuntime := by
  refine congrArg (QuantumRuntime.mk _ _) (funext fun p ↦ DSubInstrument.ext <| funext fun r ↦ ?_)
  cases p <;>
  · rw [DSubInstrument.branch_frame_apply, branch_oracleQuery_apply, MatrixMap.amplify_conj]
    rfl

/-- **A basis-state call of the oracle of `π`**: from the basis input `a`, the call of port `p`
reads `(a.1, a.2 + π_p a.1)` with certainty and leaves the held register untouched. -/
theorem branch_run₂_callBasis_permutationRuntime
    (π : Equiv.Perm PermutationState) (p : PermutationPort)
    (B : QReg) (a : PermutationState × PermutationState) {β : Type} [DecidableEq β]
      (read : PermutationState × PermutationState → Unit → β) (c : β) :
    ((permutationRuntime π).run₂ .instruments
        (QComp.callBasis (spec := qrpmSpec PermutationState) p B a read)).branch c =
      if read (a.1, a.2 + portPermutation π p a.1) () = c then LinearMap.id else 0 := by
  rw [permutationRuntime_eq_toRuntime]
  refine ((permutationEmulated π).branch_run₂_callBasis p B a read c).trans ?_
  have hblock (o : PermutationState × PermutationState) : (permutationEmulated π).block p o a =
      if o = (a.1, a.2 + portPermutation π p a.1) then 1 else 0 := by
    ext d d'
    obtain ⟨⟩ := d
    obtain ⟨⟩ := d'
    change oracleUnitary ⇑(portPermutation π p) o a * (1 : Matrix Unit Unit ℂ) () () = _
    rw [oracleUnitary_apply, Matrix.one_apply_eq, mul_one]
    split_ifs <;> rfl
  simp only [hblock]
  rw [Finset.sum_eq_single (a.1, a.2 + portPermutation π p a.1)]
  · simp [MatrixMap.conj_one]
  · intro o _ ho
    simp [ho, MatrixMap.conj_zero]
  · simp

variable {ClassicalState : Type} [DecidableEq ClassicalState]

/-- **The classical model's oracles by basis-state calls of the quantum oracle** beside a held
register `B`, through an equivalence `e : ClassicalState ≃ PermutationState`: a coin by a uniform
coin, `π t` by a basis call of the forward port at `(e t, 0)` read back through `e`, and `π⁻¹ t`
likewise at the inverse port. At `ClassicalState = KeccakState` it is the challenger's
`SufCma.permutationImpl`. -/
noncomputable def qrpmImpl (e : ClassicalState ≃ PermutationState) (B : QReg) :
    QueryImpl (unifSpec + permutationOracleSpec ClassicalState) (QComp
      (qrpmSpec PermutationState) B B)
  | .inl n => QComp.coinImpl (qrpmSpec PermutationState) B n
  | .inr (.forward s) => QComp.callBasis (spec
    := qrpmSpec PermutationState) PermutationPort.forward B
      ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
        (o : PermutationState × PermutationState).2
  | .inr (.inverse s) => QComp.callBasis (spec
    := qrpmSpec PermutationState) PermutationPort.inverse B
      ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
        (o : PermutationState × PermutationState).2

/-- Against the oracle of `π`, each basis-state call branches as the fixed permutation
`e⁻¹ ∘ π ∘ e` answers the query. -/
theorem classicalOn_qrpmImpl (e : ClassicalState ≃ PermutationState) (B : QReg)
    (π : Equiv.Perm PermutationState)
    (t : (unifSpec + permutationOracleSpec ClassicalState).Domain) :
    ClassicalOn (permutationRuntime π) (qrpmImpl e B t)
      (fixedPermutationOracles (e.symm.permCongr π) t) LinearMap.id := by
  classical
  intro y
  rcases t with n | (s | s)
  · have hp : Pr{let z ← fixedPermutationOracles (e.symm.permCongr π) (.inl n)}[z = y] =
        (Fintype.card (Fin (n + 1)) : ℝ≥0∞)⁻¹ := by
      change Pr{let z ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))}[z = y] = _
      simpa [Finset.filter_eq'] using
        (prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun x ↦ x = y))
    rw [hp, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv,
      Complex.ofReal_natCast]
    change ((permutationRuntime π).run₂ .instruments
      (QComp.coinImpl (qrpmSpec PermutationState) B n)).branch y = _
    rw [QComp.coinImpl, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
      DSubInstrument.branch_frame_apply]
    refine LinearMap.ext fun ρ ↦ ?_
    ext x x'
    simp [SubInstrument.branch_uniform_apply]
  · change ((permutationRuntime π).run₂ .instruments (QComp.callBasis (spec
    := qrpmSpec PermutationState)
      PermutationPort.forward B ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
        (o : PermutationState × PermutationState).2)).branch y = _
    rw [branch_run₂_callBasis_permutationRuntime]
    simp only [fixedPermutationOracles, prEvent_pure, portPermutation, zero_add,
      Equiv.permCongr_apply, Equiv.symm_symm]
    split_ifs <;> simp
  · have hinv : (e.symm.permCongr π).symm s = e.symm (π.symm (e s)) := by
      rw [Equiv.symm_apply_eq]
      simp
    change ((permutationRuntime π).run₂ .instruments (QComp.callBasis (spec
      := qrpmSpec PermutationState)
      PermutationPort.inverse B ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
        (o : PermutationState × PermutationState).2)).branch y = _
    rw [branch_run₂_callBasis_permutationRuntime]
    simp only [fixedPermutationOracles, prEvent_pure, portPermutation, zero_add, hinv]
    split_ifs <;> simp

/-- Against the oracle of `π`, a classical algorithm run by basis-state calls runs as the
algorithm against the fixed permutation `e⁻¹ ∘ π ∘ e`. -/
theorem classicalOn_toQuantumAt_qrpmImpl (e : ClassicalState ≃ PermutationState) (B : QReg)
    (π : Equiv.Perm PermutationState) {α : Type}
    (oa : OracleComp (unifSpec + permutationOracleSpec ClassicalState) α) :
    ClassicalOn (permutationRuntime π) (oa.toQuantumAt (qrpmImpl e B))
      (simulateQ (fixedPermutationOracles (e.symm.permCongr π)) oa) LinearMap.id :=
  classicalOn_toQuantumAt (classicalOn_qrpmImpl e B π) oa

/-- **A program that runs classically against every permutation, in the QRPM.** If against the
oracle of every `π` the program `x` runs as `oa` against the fixed permutation `e⁻¹ ∘ π ∘ e`, its
observed distribution in the QRPM, from the held substate `ρ`, is the output measure of `oa`
against the lazily sampled permutation of `ClassicalState`, scaled by the trace of `ρ`. -/
theorem qrpmEvalDistMap_of_classicalOn [Fintype ClassicalState] [SampleableType ClassicalState]
    (e : ClassicalState ≃ PermutationState) {B : QReg}
    {α β : Type} [MeasurableSpace β] {x : QComp (qrpmSpec PermutationState) B B α}
    {oa : OracleComp (unifSpec + permutationOracleSpec ClassicalState) α}
    (hx : ∀ π, ClassicalOn (permutationRuntime π) x
      (simulateQ (fixedPermutationOracles (e.symm.permCongr π)) oa) LinearMap.id)
    (ρ : SubState B) (g : α → β) :
    qrpmEvalDistMap .instruments x ρ (fun _ p ↦ g p.2.2) =
      ENNReal.ofReal ρ.matrix.trace.re •
        𝒟[g <$> (simulateQ lazyPermutationOracles oa).run' []] := by
  have hπ (π : Equiv.Perm PermutationState) :
      (permutationRuntime π).evalDistMap .instruments x ρ (fun p ↦ g p.2.2) =
        ENNReal.ofReal ρ.matrix.trace.re •
          𝒟[g <$> simulateQ (fixedPermutationOracles (e.symm.permCongr π)) oa] := by
    refine (QuantumRuntime.evalDist₂_map_eq_evalDistMap _ _ g _ ρ).symm.trans ?_
    rw [QuantumRuntime.evalDist₂, ((hx π).map g).outcomeMeasure, SubState.trace_re_prod,
      trace_re_permutationRuntime_init, mul_one]
  have hlazy : g <$> (simulateQ lazyPermutationOracles oa).run' [] =
      (simulateQ lazyPermutationOracles (g <$> oa)).run' [] := by
    simp [StateT.run'_eq, StateT.run_map]
  refine (sampledEvalDistMap_eq_sum _ _ _ _ _).trans ?_
  rw [hlazy, evalDist_lazy_eq]
  simp only [hπ, simulateQ_map]
  rw [Equiv.sum_comp e.symm.permCongr
      (fun ψ ↦ ENNReal.ofReal ρ.matrix.trace.re •
        𝒟[g <$> simulateQ (fixedPermutationOracles ψ) oa]),
    ← Finset.smul_sum, smul_comm, Fintype.card_perm, Fintype.card_congr e]

/-- **A program on the trivial register that runs classically against every permutation**
returns each value in the QRPM, from the trivial state, with the probability that `oa` returns
it against the lazily sampled permutation of `ClassicalState`. -/
theorem qrpmEvalDistMap_of_classicalOn_singleton [Fintype ClassicalState]
    [SampleableType ClassicalState] (e : ClassicalState ≃ PermutationState)
    {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x : QComp (qrpmSpec PermutationState) (QReg.of Unit) (QReg.of Unit) α}
    {oa : OracleComp (unifSpec + permutationOracleSpec ClassicalState) α}
    (hx : ∀ π, ClassicalOn (permutationRuntime π) x
      (simulateQ (fixedPermutationOracles (e.symm.permCongr π)) oa) LinearMap.id) (a : α) :
    qrpmEvalDistMap .instruments x (SubState.basis ()) (fun _ p ↦ p.2.2) {a} =
      Pr{let z ← (simulateQ lazyPermutationOracles oa).run' []}[z = a] := by
  have h := qrpmEvalDistMap_of_classicalOn e hx (SubState.basis ()) id
  rw [SubState.matrix_basis, Matrix.trace_single_eq_same, Complex.one_re, ENNReal.ofReal_one,
    one_smul, id_map] at h
  rw [prEvent_eq_evalDist_singleton]
  exact congrArg (· {a}) h

/-- **The QRPM on classical programs is the classical random-permutation model.** A classical
algorithm over coins, `π` and `π⁻¹` on `ClassicalState`, run in the QRPM on `PermutationState ≃
ClassicalState` by basis-state calls beside a held register in the substate `ρ`, has as observed
distribution the output measure of the algorithm against the lazily sampled permutation of
`ClassicalState`, scaled by the trace of `ρ`. -/
theorem qrpmEvalDistMap_toQuantumAt_qrpmImpl [Fintype ClassicalState]
    [SampleableType ClassicalState] (e : ClassicalState ≃ PermutationState)
    (B : QReg) {α β : Type} [MeasurableSpace β]
    (oa : OracleComp (unifSpec + permutationOracleSpec ClassicalState) α)
      (ρ : SubState B) (g : α → β) :
    qrpmEvalDistMap .instruments (oa.toQuantumAt (qrpmImpl e B)) ρ (fun _ p ↦ g p.2.2) =
      ENNReal.ofReal ρ.matrix.trace.re •
        𝒟[g <$> (simulateQ lazyPermutationOracles oa).run' []] :=
  qrpmEvalDistMap_of_classicalOn e (fun π ↦ classicalOn_toQuantumAt_qrpmImpl e B π oa) ρ g

end Permutation

end leanSphincs.Quantum

end
