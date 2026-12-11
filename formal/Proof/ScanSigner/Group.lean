module

public import Proof.ScanSigner.LoopWalk
public import Proof.Base.Domination

@[expose] public section

/-! The group of one message: for the scan loop `R = R0 + i`, the cached digests of an unsigned message
act as the operator `grp`, the mean over the start `R0` of the walk payoffs: a cached hit discloses its
view, a fresh position that lands nothing for a fresh start and a uniform view for a cached start. -/

open ENNReal

namespace leanSphincs.LoopWalk

open leanSphincs.Base.Domination

variable {α V : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (p : ℝ≥0∞) (A : ℕ) (U : Finset V)

noncomputable def grp (st : α → St) (ext : α → Multiset V) (F : Multiset V → ℝ≥0∞) (d : Multiset V) : ℝ≥0∞ :=
  (Fintype.card α : ℝ≥0∞)⁻¹ *
    gv σ p st (fun x => F (d + ext x)) (F d) (freshAvg U fun v => F (d + {v})) A

/-- The mass that the group leaves on the identity. -/
noncomputable def idMass (st : α → St) : ℝ≥0∞ :=
  (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => 0) 1 0 A

variable {σ p A U}

omit [DecidableEq α] in
theorem grp_add (st : α → St) (ext : α → Multiset V) (F G : Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun e => F e + G e) d = grp σ p A U st ext F d + grp σ p A U st ext G d := by
  unfold grp
  rw [freshAvg_add, gv_add, mul_add]

omit [DecidableEq α] in
theorem grp_const_mul (st : α → St) (ext : α → Multiset V) (c : ℝ≥0∞) (F : Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun e => c * F e) d = c * grp σ p A U st ext F d := by
  unfold grp
  rw [freshAvg_mul, gv_const_mul]
  ring

omit [DecidableEq α] in
theorem grp_le_of_le (st : α → St) (ext : α → Multiset V) {F G : Multiset V → ℝ≥0∞} (h : ∀ e, F e ≤ G e)
    (d : Multiset V) : grp σ p A U st ext F d ≤ grp σ p A U st ext G d := by
  unfold grp
  refine mul_le_mul' le_rfl (gv_mono st (fun x => h _) (h d) (freshAvg_mono U fun v _ => h _) A)

omit [DecidableEq α] in
theorem grp_congr (st : α → St) (ext : α → Multiset V) {F G : Multiset V → ℝ≥0∞} (h : ∀ e, F e = G e)
    (d : Multiset V) : grp σ p A U st ext F d = grp σ p A U st ext G d :=
  le_antisymm (grp_le_of_le st ext (fun e => (h e).le) d) (grp_le_of_le st ext (fun e => (h e).ge) d)

omit [DecidableEq α] in
theorem grp_shift (st : α → St) (ext : α → Multiset V) (F : Multiset V → ℝ≥0∞) (m d : Multiset V) :
    grp σ p A U st ext (fun e => F (e + m)) d = grp σ p A U st ext F (d + m) := by
  unfold grp
  simp only [add_right_comm _ _ m]

omit [DecidableEq α] in
theorem grp_mono (st : α → St) (ext : α → Multiset V) {F : Multiset V → ℝ≥0∞} (hF : Monotone' F) :
    Monotone' (grp σ p A U st ext F) := by
  intro small large hle
  unfold grp
  refine mul_le_mul' le_rfl (gv_mono st (fun x => hF _ _ (add_le_add hle le_rfl)) (hF _ _ hle)
    (freshAvg_mono U fun v _ => hF _ _ (add_le_add hle le_rfl)) A)

section Card

variable (hp : p ≤ 1)
include hp

omit [DecidableEq α] in
theorem grp_const [Nonempty α] (hU : U.Nonempty) (st : α → St) (ext : α → Multiset V) (c : ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun _ => c) d = c := by
  unfold grp
  rw [freshAvg_const U hU, gv_const hp, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

omit [DecidableEq α] in
theorem grp_fresh [Nonempty α] (st : α → St) (hst : ∀ r, st r = .fresh) (ext : α → Multiset V)
    (F : Multiset V → ℝ≥0∞) (d : Multiset V) : grp σ p A U st ext F d = F d := by
  unfold grp
  rw [gv_fresh hp st hst, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

end Card

omit [DecidableEq α] in
theorem freshAvg_comm {W : Type} (T : Finset W) (g : V → W → ℝ≥0∞) :
    freshAvg U (fun v => freshAvg T fun t => g v t) = freshAvg T (fun t => freshAvg U fun v => g v t) := by
  simp only [freshAvg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

omit [DecidableEq α] in
theorem grp_freshAvg {W : Type} [DecidableEq W] (T : Finset W) (st : α → St) (ext : α → Multiset V)
    (h : W → Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun e => freshAvg T fun t => h t e) d =
      freshAvg T (fun t => grp σ p A U st ext (h t) d) := by
  unfold grp
  rw [freshAvg_comm T (fun v t => h t (d + {v}))]
  simp only [freshAvg]
  rw [gv_const_mul, gv_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- A weighted family of translations applied to a base function. -/
noncomputable def mixAp (M : List (ℝ≥0∞ × Multiset V)) (F : Multiset V → ℝ≥0∞) (d : Multiset V) : ℝ≥0∞ :=
  (M.map fun c => c.1 * F (d + c.2)).sum

omit [DecidableEq α] in
theorem grp_mixAp (st : α → St) (ext : α → Multiset V) (F : Multiset V → ℝ≥0∞) :
    ∀ (M : List (ℝ≥0∞ × Multiset V)) (d : Multiset V),
      grp σ p A U st ext (fun e => mixAp M F e) d = mixAp M (grp σ p A U st ext F) d
  | [], d => by
      have h := grp_const_mul (σ := σ) (p := p) (A := A) (U := U) st ext 0 (fun _ => 0) d
      simpa [mixAp] using h
  | c :: M, d => by
      have ih := grp_mixAp st ext F M d
      simp only [mixAp, List.map_cons, List.sum_cons] at ih ⊢
      rw [grp_add st ext (fun e => c.1 * F (e + c.2)), grp_const_mul, grp_shift, ih]

theorem grp_eq_mixAp (st : α → St) (ext : α → Multiset V) :
    ∃ M : List (ℝ≥0∞ × Multiset V), ∀ (F : Multiset V → ℝ≥0∞) (d : Multiset V),
      grp σ p A U st ext F d = mixAp M F d := by
  classical
  set c := (Fintype.card α : ℝ≥0∞)⁻¹
  refine ⟨(Finset.univ.toList.map fun z => (c * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A, ext z)) ++
    ((c * gv σ p st (fun _ => 0) 1 0 A, 0) ::
      (U.toList.map fun v => (c * gv σ p st (fun _ => 0) 0 1 A * (U.card : ℝ≥0∞)⁻¹, ({v} : Multiset V)))), ?_⟩
  intro F d
  have h1 : ((Finset.univ : Finset α).toList.map fun z =>
      c * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A * F (d + ext z)).sum =
      ∑ z, c * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A * F (d + ext z) :=
    Finset.sum_map_toList _ _
  have h2 : (U.toList.map fun v => c * gv σ p st (fun _ => 0) 0 1 A * (U.card : ℝ≥0∞)⁻¹ * F (d + {v})).sum =
      ∑ v ∈ U, c * gv σ p st (fun _ => 0) 0 1 A * (U.card : ℝ≥0∞)⁻¹ * F (d + {v}) :=
    Finset.sum_map_toList _ _
  unfold grp mixAp
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [h1, h2, gv_decomp, add_zero, ← Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun z _ => by ring
  · congr 1
    · ring
    · unfold freshAvg
      ring

theorem grp_comm {β : Type} [Fintype β] [DecidableEq β] (τ : Equiv.Perm β) (A' : ℕ) (st : α → St)
    (ext : α → Multiset V) (st' : β → St) (ext' : β → Multiset V) (F : Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (grp τ p A' U st' ext' F) d = grp τ p A' U st' ext' (grp σ p A U st ext F) d := by
  obtain ⟨M, hM⟩ := grp_eq_mixAp (σ := σ) (p := p) (A := A) (U := U) st ext
  rw [hM, ← grp_mixAp]
  exact (grp_congr st' ext' (fun e => hM F e) d).symm

end leanSphincs.LoopWalk
