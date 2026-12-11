module

public import Proof.V2.Core.Potential
public import Proof.V2.Front.Rows
public import Proof.ScanSigner.Group
public import Proof.CoverPotential.FairCoin

@[expose] public section

/-!
# Selection: the group law of `T_m`, the identity mass, the cap (SELECTION §2–§4; PHASE1B-v2 §6.2)

For an unsigned message `m` with a nonempty cache, the selection draw `T_m` is the scan walk from a uniform start
(SELECTION §2.1): it ends at the first cached hit `x` (outcome `sel x`: the view `v(x)` tagged `sel (m, x)`), at an
uncached position whose `λ`-coin succeeds (outcome `none` for an uncached start, a phantom `ph` for a cached start),
or after `2^32` attempts (`none`). Its expectation operator is the existing `LoopWalk.grp`, with `ph` as the
average over phantoms (`phantomSet`); `N₀ = P(T_m = none)` is the existing `LoopWalk.idMass`. `tExp` composes the
groups of all live messages (independent draws).

Lemma N0 (identity mass), Lemma GR (group row), Lemmas EX, Y, MT (PHASE1B-v2 §6.2) and the cap supermartingale
`Λ(L, n) = (65/64)^(L − Lmax) (1 + λ/64)^n` (the existing `H0.lam`, with `Lmax = H0.LmaxOf x`) are stated here.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open LoopWalk Base.Domination

/-! ## The group law of `T_m` (SELECTION §2.1) -/

/-- The status map `st_m` of a message. -/
def stOf (σ : HState) (m : Message) (R : Randomness) : LoopWalk.St :=
  match σ.cache m R with
  | .fresh => .fresh
  | .miss => .miss
  | .hit _ => .hit

/-- The outcome `sel x` of a cached hit: the view `v(x)` tagged `sel (m, x)`. -/
def extOf (σ : HState) (m : Message) (R : Randomness) : Multiset Addition :=
  match σ.cache m R with
  | .hit v => {Addition.tagged ⟨.real m R, v⟩}
  | _ => 0

/-- The phantom additions, over which the `ph` outcome averages. -/
noncomputable def phantomSet : Finset Addition := Finset.univ.image Addition.phantom

/-- The messages whose `T_m` is drawn: unsigned, with a nonempty cache. -/
def liveMsgs (σ : HState) : Finset Message := σ.cachedMsgs.filter (· ∉ σ.signed)

/-- `G_st(F)(d) = E_{T_m}[F(d + T_m)]` (SELECTION §2.1): the existing `LoopWalk.grp`. -/
noncomputable def tGroup (σ : HState) (m : Message) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    ℝ≥0∞ :=
  grp succRand landE digestAttemptLimit phantomSet (stOf σ m) (extOf σ m) F d

/-- `E_T[F(d + T)]`: the independent groups of all live messages. -/
noncomputable def tExp (σ : HState) (F : Multiset Addition → ℝ≥0∞) : Multiset Addition → ℝ≥0∞ :=
  (liveMsgs σ).toList.foldr (fun m G => tGroup σ m G) F

/-- `N₀(σ, m) = P(T_m = none)`, the identity mass (the existing `LoopWalk.idMass`). -/
noncomputable def idMassOf (σ : HState) (m : Message) : ℝ≥0∞ :=
  idMass succRand landE digestAttemptLimit (stOf σ m)

/-! ## Lemma N0 (SELECTION §3) -/

/-- `φ(g) = (1 − λ)(1 − (1 − λ)^g)/λ`. -/
noncomputable def phiSel (g : ℝ) : ℝ :=
  (1 - (landNN : ℝ)) * (1 - (1 - (landNN : ℝ)) ^ g) / (landNN : ℝ)

/-- The number of uncached and of landed positions of a message. -/
noncomputable def freshCount (σ : HState) (m : Message) : ℕ :=
  (Finset.univ.filter fun R => stOf σ m R = .fresh).card

noncomputable def hitCount (σ : HState) (m : Message) : ℕ :=
  (Finset.univ.filter fun R => stOf σ m R = .hit).card

/-- `ν` is the uniform mass of one randomizer. -/
theorem nuE_eq_inv_card : nuE = (Fintype.card Randomness : ℝ≥0∞)⁻¹ := by
  rw [Security.HiddenDebt.card_digest, nuE, nu, Security.HiddenDebt.spaceReal, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast]
  push_cast
  rfl

/-! ### The fresh starts that feed a hit

From a fresh start `r`, the walk reaches the first cached hit `x` ahead of it (when it does not land or exhaust
first) with probability at most `(1 − λ)^j`, where `r` is the `j`-th fresh position counted back from `x`. A fresh
start feeds at most one hit, so the hits share the fresh positions. -/

section FeedingStarts

omit [Params]

variable {α : Type} [DecidableEq α] {σ : Equiv.Perm α} {p : ℝ≥0∞}

/-- A walk that passes the `i` positions before `y` meets no cached hit among them. -/
theorem pass_ne_zero_not_hit {st : α → St} {y : α} :
    ∀ {i : ℕ}, pass σ p st y i ≠ 0 → ∀ k, 0 < k → k ≤ i → st ((σ⁻¹ ^ k) y) ≠ .hit
  | 0, _, k, hk, hki => absurd hki (by omega)
  | i + 1, h, k, hk, hki => by
      change (match st ((σ⁻¹ ^ (i + 1)) y) with
        | .hit => 0
        | .miss => 1
        | .fresh => 1 - p) * pass σ p st y i ≠ 0 at h
      rcases Nat.lt_or_ge k (i + 1) with hlt | hge
      · exact pass_ne_zero_not_hit (right_ne_zero_of_mul h) k hk (by omega)
      · obtain rfl : k = i + 1 := by omega
        intro hh
        have h1 := left_ne_zero_of_mul h
        rw [hh] at h1
        exact h1 rfl

variable (σ p) in
open Classical in
/-- The distances `i ∈ (0, n]` whose position before `y` is fresh and passes on to `y`. -/
noncomputable def fedSet (st : α → St) (y : α) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun i => 0 < i ∧ st ((σ⁻¹ ^ i) y) = .fresh ∧ pass σ p st y i ≠ 0

omit [DecidableEq α] in
theorem fedSet_zero (st : α → St) (y : α) : fedSet σ p st y 0 = ∅ := by
  unfold fedSet
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hi
  have h1 := hi.1
  have h2 := hi.2.1
  omega

omit [DecidableEq α] in
theorem fedSet_succ_of_not (st : α → St) (y : α) (j : ℕ)
    (h : ¬(st ((σ⁻¹ ^ (j + 1)) y) = .fresh ∧ pass σ p st y (j + 1) ≠ 0)) :
    fedSet σ p st y (j + 1) = fedSet σ p st y j := by
  unfold fedSet
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, h0, hf, hp⟩
    refine ⟨?_, h0, hf, hp⟩
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact hlt
    · obtain rfl : i = j + 1 := by omega
      exact absurd ⟨hf, hp⟩ h
  · rintro ⟨hi, h0, hf, hp⟩
    exact ⟨by omega, h0, hf, hp⟩

omit [DecidableEq α] in
theorem fedSet_succ_of (st : α → St) (y : α) (j : ℕ)
    (h : st ((σ⁻¹ ^ (j + 1)) y) = .fresh ∧ pass σ p st y (j + 1) ≠ 0) :
    fedSet σ p st y (j + 1) = insert (j + 1) (fedSet σ p st y j) := by
  unfold fedSet
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hi, h0, hf, hp⟩
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact Or.inr ⟨hlt, h0, hf, hp⟩
    · exact Or.inl (by omega)
  · rintro (rfl | ⟨hi, h0, hf, hp⟩)
    · exact ⟨by omega, by omega, h.1, h.2⟩
    · exact ⟨by omega, h0, hf, hp⟩

omit [DecidableEq α] in
theorem succ_notMem_fedSet (st : α → St) (y : α) (j : ℕ) : j + 1 ∉ fedSet σ p st y j := by
  unfold fedSet
  simp

omit [DecidableEq α] in
/-- The passing probability is at most `(1 − p)` per fed position, and the fed positions weigh at most
`(1 − p)(1 − (1 − p)^g)/p` for `g` of them (in additive form). -/
theorem back_add_pow_le (hp : p ≤ 1) (st : α → St) (y : α) :
    ∀ j, pass σ p st y j ≤ (1 - p) ^ (fedSet σ p st y j).card ∧
      p * back σ p st y j + (1 - p) ^ ((fedSet σ p st y j).card + 1) ≤ 1 - p
  | 0 => by
      rw [fedSet_zero]
      have h1 : pass σ p st y 0 = 1 := rfl
      have h2 : back σ p st y 0 = 0 := rfl
      rw [h1, h2]
      simp
  | j + 1 => by
      obtain ⟨ihp, ihb⟩ := back_add_pow_le hp st y j
      have hb : back σ p st y (j + 1) = back σ p st y j +
          (if st ((σ⁻¹ ^ (j + 1)) y) = .fresh then pass σ p st y (j + 1) else 0) := rfl
      have hpa : pass σ p st y (j + 1) = (match st ((σ⁻¹ ^ (j + 1)) y) with
          | .hit => 0
          | .miss => 1
          | .fresh => 1 - p) * pass σ p st y j := rfl
      by_cases hc : st ((σ⁻¹ ^ (j + 1)) y) = .fresh ∧ pass σ p st y (j + 1) ≠ 0
      · rw [fedSet_succ_of st y j hc, Finset.card_insert_of_notMem (succ_notMem_fedSet st y j), hb]
        simp only [hc.1, ↓reduceIte]
        set c := (fedSet σ p st y j).card
        have hp1 : pass σ p st y (j + 1) ≤ (1 - p) ^ (c + 1) := by
          rw [hpa, hc.1, pow_succ']
          exact mul_le_mul' le_rfl ihp
        refine ⟨hp1, ?_⟩
        calc p * (back σ p st y j + pass σ p st y (j + 1)) + (1 - p) ^ (c + 1 + 1)
            ≤ p * (back σ p st y j + (1 - p) ^ (c + 1)) + (1 - p) ^ (c + 1 + 1) := by gcongr
          _ = p * back σ p st y j + (p + (1 - p)) * (1 - p) ^ (c + 1) := by ring
          _ = p * back σ p st y j + (1 - p) ^ (c + 1) := by rw [add_tsub_cancel_of_le hp, one_mul]
          _ ≤ 1 - p := ihb
      · rw [fedSet_succ_of_not st y j hc]
        have hz : st ((σ⁻¹ ^ (j + 1)) y) = .fresh → pass σ p st y (j + 1) = 0 := fun hf => by
          by_contra h0
          exact hc ⟨hf, h0⟩
        have hback : back σ p st y (j + 1) = back σ p st y j := by
          rw [hb]
          by_cases hf : st ((σ⁻¹ ^ (j + 1)) y) = .fresh
          · simp only [hf, ↓reduceIte, hz hf, add_zero]
          · simp only [hf, ↓reduceIte, add_zero]
        refine ⟨?_, by rw [hback]; exact ihb⟩
        by_cases hf : st ((σ⁻¹ ^ (j + 1)) y) = .fresh
        · rw [hz hf]
          exact bot_le
        · rw [hpa]
          cases h : st ((σ⁻¹ ^ (j + 1)) y) with
          | hit => simp
          | miss => simpa using ihp
          | fresh => exact absurd h hf

variable [Fintype α]

/-- The fresh starts that reach `y` weigh at most the fed positions before `y`. -/
theorem sum_reach_le_back (st : α → St) (y : α) (A : ℕ) (hA : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) :
    ∑ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0) ≤ back σ p st y (A - 1) := by
  set h : α → ℝ≥0∞ := fun x => if st x = .fresh then 1 else 0 with hdef
  have hpoint : ∀ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0) ≤
      ∑ i ∈ Finset.range A, (if (σ⁻¹ ^ i) y = r then
        (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) else 0) := by
    intro r
    split_ifs with hr
    · by_cases h0 : reach σ p st y A r = 0
      · rw [h0]; exact bot_le
      · obtain ⟨i, hi0, hiA, hri⟩ := reach_ne_zero st y A r hr.1 h0
        subst hri
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => if (σ⁻¹ ^ j) y = (σ⁻¹ ^ i) y then
          (if 0 < j then h ((σ⁻¹ ^ j) y) * pass σ p st y j else 0) else 0) (fun _ _ => bot_le)
          (Finset.mem_range.2 hiA))
        have hh : h ((σ⁻¹ ^ i) y) = 1 := ite_eq_left hr.2
        rw [ite_eq_left rfl, ite_eq_left hi0, hh, one_mul]
        exact reach_le_pass st y A hA i hi0 hiA A
    · exact bot_le
  calc ∑ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0)
      ≤ ∑ r, ∑ i ∈ Finset.range A, (if (σ⁻¹ ^ i) y = r then
          (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) else 0) :=
        Finset.sum_le_sum fun r _ => hpoint r
    _ = ∑ i ∈ Finset.range A, (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = back σ p st y (A - 1) := sum_range_back st y h (fun _ => rfl) A

/-- Two fed positions of hits coincide only for the same hit and distance. -/
theorem eq_of_fed {st : α → St} {x x' : α} {i i' n n' : ℕ} (hx : st x = .hit) (hx' : st x' = .hit)
    (hi : i ∈ fedSet σ p st x n) (hi' : i' ∈ fedSet σ p st x' n') (he : (σ⁻¹ ^ i) x = (σ⁻¹ ^ i') x') :
    x = x' ∧ i = i' := by
  have key : ∀ {x x' : α} {i i' n' : ℕ}, st x = .hit → i' ∈ fedSet σ p st x' n' → i < i' →
      (σ⁻¹ ^ i) x ≠ (σ⁻¹ ^ i') x' := by
    intro x x' i i' n' hx hi' hlt he
    unfold fedSet at hi'
    rw [Finset.mem_filter] at hi'
    have hsplit : (σ⁻¹ ^ i') x' = (σ⁻¹ ^ i) ((σ⁻¹ ^ (i' - i)) x') := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hsplit] at he
    have hxe : x = (σ⁻¹ ^ (i' - i)) x' := (σ⁻¹ ^ i).injective he
    exact pass_ne_zero_not_hit hi'.2.2.2 (i' - i) (by omega) (by omega) (by rw [← hxe]; exact hx)
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact absurd he (key hx hi' hlt)
  · exact ⟨(σ⁻¹ ^ i).injective he, rfl⟩
  · exact absurd he.symm (key hx' hi hgt)

/-- The hits share the fresh positions: their fed sets have total size at most the number of fresh positions. -/
theorem sum_card_fedSet_le (st : α → St) (n : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x => st x = .hit), (fedSet σ p st x n).card ≤
      (Finset.univ.filter fun r => st r = .fresh).card := by
  calc ∑ x ∈ Finset.univ.filter (fun x => st x = .hit), (fedSet σ p st x n).card
      = ((Finset.univ.filter fun x => st x = .hit).sigma fun x => fedSet σ p st x n).card :=
        (Finset.card_sigma _ _).symm
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn (fun a => (σ⁻¹ ^ a.2) a.1) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have h2 := ha.2
        unfold fedSet at h2
        rw [Finset.mem_filter] at h2
        exact h2.2.2.1
      · rintro ⟨x, i⟩ ha ⟨x', i'⟩ ha' he
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
        obtain ⟨rfl, rfl⟩ := eq_of_fed ha.1 ha'.1 ha.2 ha'.2 he
        rfl

/-- The fresh starts weigh at most the identity group value plus the reach of the hits. -/
theorem fresh_le_gv_add (hp : p ≤ 1) (st : α → St) (A : ℕ) :
    ((Finset.univ.filter fun r => st r = .fresh).card : ℝ≥0∞) ≤ gv σ p st (fun _ => 0) 1 0 A +
      ∑ x ∈ Finset.univ.filter (fun x => st x = .hit),
        ∑ r, (if r ≠ x ∧ st r = .fresh then reach σ p st x A r else 0) := by
  have hone : ∀ r, 1 = walk σ p st (fun _ => 0) 1 1 A r + walk σ p st (fun _ => 1) 0 0 A r := by
    intro r
    rw [← walk_add]
    simp only [zero_add, add_zero]
    exact (walk_const hp st 1 A r).symm
  have hpoint : ∀ r, (if st r = .fresh then (1 : ℝ≥0∞) else 0) ≤
      walk σ p st (fun _ => 0) (if st r = .fresh then 1 else 0) 1 A r +
        ∑ x ∈ Finset.univ.filter (fun x => st x = .hit),
          (if r ≠ x ∧ st r = .fresh then reach σ p st x A r else 0) := by
    intro r
    by_cases hr : st r = .fresh
    · simp only [hr, and_true, ↓reduceIte]
      refine le_trans (le_of_eq (hone r)) (add_le_add le_rfl ?_)
      refine (hit_le_sum_reach st A r).trans (le_of_eq ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : st x = .hit
      · have hrx : r ≠ x := fun h => by rw [h, hx] at hr; cases hr
        simp [hx, hrx]
      · simp [hx]
    · simp only [hr, ↓reduceIte]
      exact bot_le
  calc ((Finset.univ.filter fun r => st r = .fresh).card : ℝ≥0∞)
      = ∑ r, (if st r = .fresh then (1 : ℝ≥0∞) else 0) := by rw [Finset.sum_boole]
    _ ≤ ∑ r, (walk σ p st (fun _ => 0) (if st r = .fresh then 1 else 0) 1 A r +
          ∑ x ∈ Finset.univ.filter (fun x => st x = .hit),
            (if r ≠ x ∧ st r = .fresh then reach σ p st x A r else 0)) :=
        Finset.sum_le_sum fun r _ => hpoint r
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        rfl

end FeedingStarts

/-! ### Jensen for `φ` and the bound -/

theorem landNN_pos : (0 : ℝ) < (landNN : ℝ) := by
  unfold landNN
  positivity

/-- `φ` at a natural argument from the additive bound `λ a + (1 − λ)^(g+1) ≤ 1 − λ`. -/
theorem le_phiSel_of {a : ℝ} {g : ℕ}
    (h : (landNN : ℝ) * a + (1 - (landNN : ℝ)) ^ (g + 1) ≤ 1 - (landNN : ℝ)) : a ≤ phiSel g := by
  unfold phiSel
  rw [Real.rpow_natCast, le_div_iff₀ landNN_pos]
  nlinarith [pow_succ (1 - (landNN : ℝ)) g]

/-- Concavity and monotonicity of `φ`: `∑_x φ(g_x) ≤ h φ(f/h)` when `∑_x g_x ≤ f` over `h` hits. -/
theorem sum_phiSel_le {ι : Type*} (H : Finset ι) (hH : H.Nonempty) (g : ι → ℕ) {f : ℝ}
    (hf : ((∑ x ∈ H, g x : ℕ) : ℝ) ≤ f) :
    ∑ x ∈ H, phiSel (g x) ≤ H.card * phiSel (f / H.card) := by
  set q := 1 - (landNN : ℝ) with hq
  have hq0 : 0 ≤ q := by rw [hq]; have := landNN_le_one; exact sub_nonneg.2 (by exact_mod_cast this)
  have hn : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
  have hphi : ∀ t, phiSel t = q / landNN * (1 - q ^ t) := fun t => by unfold phiSel; rw [← hq]; ring
  rcases hq0.eq_or_lt with hq0 | hqpos
  · simp [hphi, ← hq0]
  have hconv := (convexOn_rpow_left hqpos).map_sum_le (t := H) (w := fun _ => (H.card : ℝ)⁻¹)
    (p := fun x => (g x : ℝ)) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  have hmono : q ^ (f / H.card) ≤ q ^ ((H.card : ℝ)⁻¹ * ∑ x ∈ H, (g x : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hqpos (by rw [hq]; linarith [landNN_pos]) ?_
    rw [inv_mul_eq_div]
    gcongr
    exact_mod_cast hf
  have hsum : (H.card : ℝ) * q ^ (f / H.card) ≤ ∑ x ∈ H, q ^ (g x : ℝ) := by
    have := mul_le_mul_of_nonneg_left (hmono.trans hconv) hn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
  simp only [hphi]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hK : 0 ≤ q / landNN := div_nonneg hq0 landNN_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hsum hK]

/-- The hits of a message's cache. -/
noncomputable def hitSet (σ : HState) (m : Message) : Finset Randomness :=
  Finset.univ.filter fun x => stOf σ m x = .hit

/-- The number of fresh positions fed to the hit `x` within the attempt limit. -/
noncomputable def fedCount (σ : HState) (m : Message) (x : Randomness) : ℕ :=
  (fedSet succRand landE (stOf σ m) x (digestAttemptLimit - 1)).card

/-- The hits share the fresh positions of a message. -/
theorem sum_fedCount_le (σ : HState) (m : Message) : ∑ x ∈ hitSet σ m, fedCount σ m x ≤ freshCount σ m :=
  sum_card_fedSet_le _ _

/-- The identity mass is at least `ν (f − ∑_x φ(g_x))`, with `g_x` the fresh positions fed to the hit `x`. -/
theorem ofReal_le_idMassOf (σ : HState) (m : Message) {X : ℝ}
    (hX : X ≤ freshCount σ m - ∑ x ∈ hitSet σ m, phiSel (fedCount σ m x)) :
    ENNReal.ofReal (nu * X) ≤ idMassOf σ m := by
  set st := stOf σ m with hst
  have hA : ∀ x j, 0 < j → j < digestAttemptLimit → (succRand ^ j) x ≠ x :=
    fun x j h0 hj => Security.GraphView.nextRand_pow_ne x j h0 (lt_trans hj digestAttemptLimit_lt)
  set a : Randomness → ℝ≥0∞ := fun x =>
    ∑ r, (if r ≠ x ∧ st r = .fresh then reach succRand landE st x digestAttemptLimit r else 0) with ha
  have ha_ne : ∀ x, a x ≠ ⊤ := fun x => ENNReal.sum_ne_top.2 fun r _ => by
    split_ifs
    · exact reach_ne_top _ _ _ _
    · exact ENNReal.zero_ne_top
  have hlam : landE.toReal = (landNN : ℝ) := ENNReal.coe_toReal landNN
  have hq : (1 - landE).toReal = 1 - (landNN : ℝ) := by
    rw [ENNReal.toReal_sub_of_le landE_le_one ENNReal.one_ne_top, hlam, ENNReal.toReal_one]
  have hreal : ∀ x, (a x).toReal ≤ phiSel (fedCount σ m x) := by
    intro x
    apply le_phiSel_of
    have hb : landE * a x + (1 - landE) ^ (fedCount σ m x + 1) ≤ 1 - landE :=
      (add_le_add (mul_le_mul' le_rfl (sum_reach_le_back st x _ (hA x))) le_rfl).trans
        (back_add_pow_le landE_le_one st x _).2
    have hl : landE ≠ ⊤ := ENNReal.coe_ne_top
    have := ENNReal.toReal_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) hb
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hl (ha_ne x))
      (ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)), ENNReal.toReal_mul, ENNReal.toReal_pow, hlam,
      hq] at this
  have hgv_ne : gv succRand landE st (fun _ => 0) 1 0 digestAttemptLimit ≠ ⊤ := by
    unfold gv
    exact ENNReal.sum_ne_top.2 fun r _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (walk_le landE_le_one st (fun _ => bot_le) (by split_ifs <;> simp) le_rfl _ _)
  have hmain := fresh_le_gv_add (σ := succRand) landE_le_one st digestAttemptLimit
  have hmainR : (freshCount σ m : ℝ) ≤
      (gv succRand landE st (fun _ => 0) 1 0 digestAttemptLimit).toReal + ∑ x ∈ hitSet σ m, (a x).toReal := by
    have hs : ∑ x ∈ hitSet σ m, a x ≠ ⊤ := ENNReal.sum_ne_top.2 fun x _ => ha_ne x
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hgv_ne, hs⟩) hmain
    rwa [ENNReal.toReal_add hgv_ne hs, ENNReal.toReal_sum (fun x _ => ha_ne x), ENNReal.toReal_natCast] at this
  have hX' : X ≤ (gv succRand landE st (fun _ => 0) 1 0 digestAttemptLimit).toReal := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ hitSet σ m) => hreal x
    linarith
  calc ENNReal.ofReal (nu * X)
      ≤ ENNReal.ofReal (nu * (gv succRand landE st (fun _ => 0) 1 0 digestAttemptLimit).toReal) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hX' nu_pos.le)
    _ = nuE * gv succRand landE st (fun _ => 0) 1 0 digestAttemptLimit := by
        rw [ENNReal.ofReal_mul nu_pos.le, ENNReal.ofReal_toReal hgv_ne]
        rfl
    _ = idMassOf σ m := by
        rw [nuE_eq_inv_card]
        rfl

/-- **Lemma N0** (SELECTION §3): `N₀ ≥ ν (f − h φ(f/h))` for `h ≥ 1` hits and `f` fresh positions. -/
theorem idMass_ge_N0 (σ : HState) (m : Message) (h1 : 1 ≤ hitCount σ m) :
    ENNReal.ofReal (nu * (freshCount σ m - hitCount σ m * phiSel (freshCount σ m / hitCount σ m))) ≤
      idMassOf σ m := by
  refine ofReal_le_idMassOf σ m ?_
  have hphi := sum_phiSel_le (hitSet σ m) (Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
    (fedCount σ m) (f := freshCount σ m) (by exact_mod_cast sum_fedCount_le σ m)
  have hc : ((hitSet σ m).card : ℝ) = hitCount σ m := rfl
  rw [hc] at hphi
  linarith

/-- The cap `Lmax(x)`: the existing `LmaxOf` at `x` (SELECTION §2.3 uses `⌈(65/64)λx⌉ + 2^15 ≤ LmaxOf x`). -/
def capOf (x : ℕ) : ℕ := Security.H0.LmaxOf x

/-- `N₀min(u) = ν[(S − x) − h̄ φ((S − x)/h̄)]`, `h̄ = Lmax(x) − 1` (SELECTION §3). -/
noncomputable def N0min (x : ℕ) : ℝ :=
  nu * ((Security.HiddenDebt.spaceReal - x) - ((capOf x : ℝ) - 1) *
    phiSel ((Security.HiddenDebt.spaceReal - x) / ((capOf x : ℝ) - 1)))

/-! ### Shape of `φ`: sign, perspective and slope -/

section PhiShape

/-- `φ(t) = (1 − λ)/λ · (1 − (1 − λ)^t)`. -/
theorem phiSel_eq (t : ℝ) :
    phiSel t = (1 - (landNN : ℝ)) / landNN * (1 - (1 - (landNN : ℝ)) ^ t) := by
  unfold phiSel
  ring

theorem one_sub_landNN_nonneg : 0 ≤ 1 - (landNN : ℝ) :=
  sub_nonneg.2 (by exact_mod_cast landNN_le_one)

theorem one_sub_landNN_le_one : 1 - (landNN : ℝ) ≤ 1 := by linarith [landNN_pos]

theorem phiSel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phiSel t := by
  rw [phiSel_eq]
  exact mul_nonneg (div_nonneg one_sub_landNN_nonneg landNN_pos.le)
    (sub_nonneg.2 (Real.rpow_le_one one_sub_landNN_nonneg one_sub_landNN_le_one ht))

/-- The perspective of `φ` is nondecreasing: `h φ(F/h) ≤ n φ(F/n)` for `0 < h ≤ n` (concavity, `φ(0) = 0`). -/
theorem phiSel_persp {h n : ℝ} (F : ℝ) (hh : 0 < h) (hn : h ≤ n) : h * phiSel (F / h) ≤ n * phiSel (F / n) := by
  set q := 1 - (landNN : ℝ) with hq
  have hn0 : 0 < n := hh.trans_le hn
  have hK : 0 ≤ q / landNN := div_nonneg one_sub_landNN_nonneg landNN_pos.le
  rcases one_sub_landNN_nonneg.eq_or_lt with hq0 | hqpos
  · simp [phiSel_eq, ← hq0]
  have hc := (convexOn_rpow_left hqpos).2 (Set.mem_univ (F / h)) (Set.mem_univ 0) (div_nonneg hh.le hn0.le)
    (sub_nonneg.2 ((div_le_one hn0).2 hn)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.rpow_zero, mul_one] at hc
  have he : h / n * (F / h) = F / n := by field_simp
  rw [he] at hc
  have hc' : n * q ^ (F / n) ≤ h * q ^ (F / h) + (n - h) := by
    calc n * q ^ (F / n) ≤ n * (h / n * q ^ (F / h) + (1 - h / n)) := mul_le_mul_of_nonneg_left hc hn0.le
      _ = h * q ^ (F / h) + (n - h) := by field_simp
  rw [phiSel_eq, phiSel_eq, ← hq]
  nlinarith [mul_le_mul_of_nonneg_left hc' hK]

/-- `φ` has slope at most one on `[0, ∞)`: `φ(b) − φ(a) ≤ b − a` for `0 ≤ a ≤ b` (from `log(1 − λ) ≥ −λ/(1 − λ)`). -/
theorem phiSel_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phiSel b - phiSel a ≤ b - a := by
  set q := 1 - (landNN : ℝ) with hq
  have hK0 : 0 ≤ q / landNN := div_nonneg one_sub_landNN_nonneg landNN_pos.le
  rcases one_sub_landNN_nonneg.eq_or_lt with hq0 | hqpos
  · have hq00 : q = 0 := hq0.symm
    simp only [phiSel_eq, ← hq, hq00, zero_div, zero_mul, sub_zero]
    linarith
  have hK : q / (landNN : ℝ) * (q⁻¹ - 1) = 1 := by
    have hl : (landNN : ℝ) ≠ 0 := landNN_pos.ne'
    have hq' : q ≠ 0 := hqpos.ne'
    rw [mul_sub, mul_one, div_mul_eq_mul_div, mul_inv_cancel₀ hq', ← sub_div,
      show 1 - q = (landNN : ℝ) by rw [hq]; ring, div_self hl]
  have h1 : q ^ b = q ^ a * q ^ (b - a) := by
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  have hexp : 1 - q ^ (b - a) ≤ (q⁻¹ - 1) * (b - a) := by
    rw [Real.rpow_def_of_pos hqpos]
    have he := Real.add_one_le_exp (Real.log q * (b - a))
    have hl := Real.one_sub_inv_le_log_of_pos hqpos
    nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.2 hab)]
  have hqa : q ^ a ≤ 1 := Real.rpow_le_one hqpos.le one_sub_landNN_le_one ha
  have hqa0 : 0 ≤ q ^ a := Real.rpow_nonneg hqpos.le a
  have hqba : q ^ (b - a) ≤ 1 := Real.rpow_le_one hqpos.le one_sub_landNN_le_one (sub_nonneg.2 hab)
  rw [phiSel_eq, phiSel_eq, ← hq, h1]
  calc q / landNN * (1 - q ^ a * q ^ (b - a)) - q / landNN * (1 - q ^ a)
      = q / landNN * (q ^ a * (1 - q ^ (b - a))) := by ring
    _ ≤ q / landNN * (1 - q ^ (b - a)) := mul_le_mul_of_nonneg_left (by nlinarith) hK0
    _ ≤ q / landNN * ((q⁻¹ - 1) * (b - a)) := mul_le_mul_of_nonneg_left hexp hK0
    _ = b - a := by rw [← mul_assoc, hK, one_mul]

end PhiShape

/-- **Lemma N0, per state** (SELECTION §3, monotonicity): under the cap (`h ≤ L < Lmax`, so `h ≤ Lmax − 1`), with
`x ≤ S` and at least `S − x` uncached positions, `N₀(σ, m) ≥ N₀min(u)`. -/
theorem idMass_ge_N0min (σ : HState) (m : Message) (x : ℕ) (hcap : σ.landedLive < capOf x)
    (hh : hitCount σ m ≤ σ.landedLive) (hxS : (x : ℝ) ≤ Security.HiddenDebt.spaceReal)
    (hfresh : Security.HiddenDebt.spaceReal - x ≤ freshCount σ m) :
    ENNReal.ofReal (N0min x) ≤ idMassOf σ m := by
  unfold N0min
  refine ofReal_le_idMassOf σ m ?_
  set f0 := Security.HiddenDebt.spaceReal - x with hf0def
  set hb := (capOf x : ℝ) - 1 with hbdef
  set f := (freshCount σ m : ℝ) with hfdef
  have hf0 : 0 ≤ f0 := sub_nonneg.2 hxS
  have hhb : (hitCount σ m : ℝ) ≤ hb := by
    have h' : ((hitCount σ m + 1 : ℕ) : ℝ) ≤ capOf x := by exact_mod_cast (by omega : hitCount σ m + 1 ≤ capOf x)
    push_cast at h'
    rw [hbdef]
    linarith
  have hb0 : 0 ≤ hb := le_trans (Nat.cast_nonneg _) hhb
  have hsum : ∑ y ∈ hitSet σ m, phiSel (fedCount σ m y) ≤ hb * phiSel (f / hb) := by
    rcases (hitSet σ m).eq_empty_or_nonempty with hE | hne
    · rw [hE, Finset.sum_empty]
      exact mul_nonneg hb0 (phiSel_nonneg (div_nonneg (Nat.cast_nonneg _) hb0))
    · have h1 := sum_phiSel_le (hitSet σ m) hne (fedCount σ m) (f := f) (by rw [hfdef]; exact_mod_cast sum_fedCount_le σ m)
      have hpos : (0 : ℝ) < (hitSet σ m).card := by exact_mod_cast hne.card_pos
      exact h1.trans (phiSel_persp f hpos hhb)
  have hlip : f0 - hb * phiSel (f0 / hb) ≤ f - hb * phiSel (f / hb) := by
    rcases hb0.eq_or_lt with hz | hpos
    · rw [← hz]
      simp only [_root_.div_zero, zero_mul, sub_zero]
      exact hfresh
    · have := phiSel_sub_le (div_nonneg hf0 hb0) (div_le_div_of_nonneg_right hfresh hb0)
      have hm := mul_le_mul_of_nonneg_left this hb0
      have hne := hpos.ne'
      have e1 : hb * (f0 / hb) = f0 := by field_simp
      have e2 : hb * (f / hb) = f := by field_simp
      rw [mul_sub, mul_sub, e1, e2] at hm
      linarith
  linarith

/-- `f₀ − n φ(f₀/n) ≤ f − h φ(f/h)` for `0 ≤ f₀ ≤ f` and `0 < h ≤ n`: the N0 bound is nondecreasing in the fresh
count and nonincreasing in the hit count. -/
theorem sub_mul_phiSel_mono {f0 f h n : ℝ} (hf0 : 0 ≤ f0) (hf : f0 ≤ f) (hh : 0 < h) (hn : h ≤ n) :
    f0 - n * phiSel (f0 / n) ≤ f - h * phiSel (f / h) := by
  have hn0 : 0 < n := hh.trans_le hn
  have hlip := mul_le_mul_of_nonneg_left
    (phiSel_sub_le (div_nonneg hf0 hn0.le) (div_le_div_of_nonneg_right hf hn0.le)) hn0.le
  have hne := hn0.ne'
  have e1 : n * (f0 / n) = f0 := by field_simp
  have e2 : n * (f / n) = f := by field_simp
  rw [mul_sub, mul_sub, e1, e2] at hlip
  linarith [phiSel_persp f hh hn]

/-- **N₀min ≥ 0.18277** on `[812ν, ½)` for the standard key (`λ = 2^-8`; SELECTION §3): monotonicity in `u`
(`sub_mul_phiSel_mono`) and one evaluation at `u = ½`, where `(1 − λ)^(2^143/h̄) ≥ (255/256)^(4033/16)` is checked
through its 16th power. The bound holds on all of `[0, ½)`; the lower end is the range of the closing. -/
theorem N0min_ge (hH : totalHeight = 28) (hb : subtreeHeight = 20) (x : ℕ) (_hx : 812 ≤ x) (hx' : x < 2 ^ 143) :
    (18277 / 100000 : ℝ) ≤ N0min x := by
  have hlam : (landNN : ℝ) = 1 / 256 := by
    unfold landNN
    rw [hH, hb]
    norm_num
  have hS : Security.HiddenDebt.spaceReal = 2 ^ 144 := by
    unfold Security.HiddenDebt.spaceReal
    rw [digestBits_eq]
  have hcapTop : capOf (2 ^ 143) = 65 * 2 ^ 129 + 2 ^ 15 := by
    unfold capOf Security.H0.LmaxOf Security.H0.scanM
    rw [hH, hb]
    norm_num
  have hcapLo : 2 ^ 15 ≤ capOf x := by
    unfold capOf Security.H0.LmaxOf
    exact Nat.le_add_left _ _
  have hcapHi : capOf x ≤ 65 * 2 ^ 129 + 2 ^ 15 := by
    rw [← hcapTop]
    exact Security.H0.LmaxOf_mono hx'.le
  -- `h̄ = Lmax(x) − 1 ≤ Lmax(2^143) − 1 =: H` and `S − x ≥ 2^143`
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℝ, Hs = 65 * 2 ^ 129 + 2 ^ 15 - 1 := ⟨_, rfl⟩
  have hHs0 : 0 < Hs := by rw [hHs]; norm_num
  have hhb0 : (0 : ℝ) < (capOf x : ℝ) - 1 := by
    have : ((2 ^ 15 : ℕ) : ℝ) ≤ capOf x := by exact_mod_cast hcapLo
    push_cast at this
    linarith
  have hhbHs : (capOf x : ℝ) - 1 ≤ Hs := by
    have : (capOf x : ℝ) ≤ ((65 * 2 ^ 129 + 2 ^ 15 : ℕ) : ℝ) := by exact_mod_cast hcapHi
    push_cast at this
    rw [hHs]
    linarith
  have hF : (2 : ℝ) ^ 143 ≤ Security.HiddenDebt.spaceReal - x := by
    have : (x : ℝ) ≤ 2 ^ 143 := by exact_mod_cast hx'.le
    rw [hS]
    linarith
  have hmono := sub_mul_phiSel_mono (by positivity) hF hhb0 hhbHs
  -- the value at `u = ½`: `(1 − λ)^(2^143/H) ≥ (255/256)^(4033/16) ≥ 0.372853`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 255 / 256 := ⟨_, rfl⟩
  have hlq : 1 - (landNN : ℝ) = q := by rw [hlam, hq]; norm_num
  have hq0 : 0 < q := by rw [hq]; norm_num
  have hq1 : q ≤ 1 := by rw [hq]; norm_num
  have hroot : (372853 / 1000000 : ℝ) ≤ q ^ ((4033 : ℝ) / 16) := by
    have h16 : (q ^ ((4033 : ℝ) / 16)) ^ 16 = q ^ 4033 := by
      conv_lhs => rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hq0.le, show (4033 : ℝ) / 16 * ((16 : ℕ) : ℝ) = ((4033 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (Real.rpow_nonneg hq0.le _) ?_
    rw [h16, hq, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 372853 ^ 16 * 256 ^ 4033 ≤ 255 ^ 4033 * 1000000 ^ 16 := by decide +kernel
    exact_mod_cast hnat
  have hexp : q ^ ((4033 : ℝ) / 16) ≤ q ^ ((2 : ℝ) ^ 143 / Hs) := by
    refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1 ?_
    rw [div_le_div_iff₀ hHs0 (by norm_num), hHs]
    norm_num
  have hphi : phiSel ((2 : ℝ) ^ 143 / Hs) ≤ 255 * (1 - 372853 / 1000000) := by
    rw [phiSel_eq, hlq, hlam, show q / (1 / 256 : ℝ) = 255 by rw [hq]; norm_num]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hroot.trans hexp) 1) (by norm_num)
  have hnu : nu = 1 / 2 ^ 144 := by
    unfold nu
    rw [hS]
  have hval : (18277 / 100000 : ℝ) ≤ nu * ((2 : ℝ) ^ 143 - Hs * phiSel ((2 : ℝ) ^ 143 / Hs)) := by
    calc (18277 / 100000 : ℝ) ≤ 1 / 2 ^ 144 * ((2 : ℝ) ^ 143 - Hs * (255 * (1 - 372853 / 1000000))) := by
          rw [hHs]
          norm_num
      _ ≤ nu * ((2 : ℝ) ^ 143 - Hs * phiSel ((2 : ℝ) ^ 143 / Hs)) := by
          rw [hnu]
          exact mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left hphi hHs0.le) _) (by positivity)
  unfold N0min
  exact hval.trans (mul_le_mul_of_nonneg_left hmono nu_pos.le)

/-! ## The payment coin (SELECTION §2.2) -/

/-- `p_Y` on automated: `2ν`. -/
noncomputable def pAuto : ℝ≥0∞ := 2 * nuE

/-- `p_std(x) = (2 − λ)ν / ((1 − λ) N₀min(u))` (SELECTION §2.2). -/
noncomputable def pStd (x : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 - (landNN : ℝ)) * nu / ((1 - (landNN : ℝ)) * N0min x))

/-! ## Lemma GR (SELECTION §4.2) -/

/-! ### The walk coupling

A fresh position `y` is probed: with probability `p` it becomes a hit paying `c`, otherwise a miss. The hit branch
and the miss branch run on different base functions (`I₁ ≥ I₀`); the coupled walks agree until they reach `y`. -/

section GroupRowWalk

omit [Params]

variable {α : Type} [DecidableEq α] {σ : Equiv.Perm α} {p : ℝ≥0∞}

/-- An outside draw commutes with the walk. -/
theorem expect_walk {β : Type} (μ : PMF β) (st : α → St) (item : β → α → ℝ≥0∞) (fr ex : β → ℝ≥0∞) :
    ∀ (A : ℕ) (r : α), expect μ (fun b => walk σ p st (item b) (fr b) (ex b) A r) =
      walk σ p st (fun x => expect μ fun b => item b x) (expect μ fr) (expect μ ex) A r
  | 0, _ => rfl
  | A + 1, r => by
      cases h : st r with
      | hit => simp only [walk_succ_hit _ _ _ _ h]
      | miss =>
          simp only [walk_succ_miss _ _ _ _ h]
          exact expect_walk μ st item fr ex A (σ r)
      | fresh =>
          simp only [walk_succ_fresh _ _ _ _ h]
          rw [expect_add, expect_const_mul, expect_const_mul, expect_walk μ st item fr ex A (σ r)]

/-- The walk of a linear combination of payoffs. -/
theorem walk_lin (st : α → St) (a b : ℝ≥0∞) (I J : α → ℝ≥0∞) (fr fr' ex ex' : ℝ≥0∞) (A : ℕ) (r : α) :
    walk σ p st (fun x => a * I x + b * J x) (a * fr + b * fr') (a * ex + b * ex') A r =
      a * walk σ p st I fr ex A r + b * walk σ p st J fr' ex' A r := by
  rw [walk_add, walk_const_mul, walk_const_mul]

/-- A walk from `σ y` with fewer attempts than the period does not see the status of `y`. -/
theorem walk_update_miss_succ (st : α → St) (I : α → ℝ≥0∞) (fr ex : ℝ≥0∞) (y : α) (A : ℕ)
    (hA : ∀ j, 0 < j → j < A + 1 → (σ ^ j) y ≠ y) :
    walk σ p (Function.update st y .miss) I fr ex A (σ y) = walk σ p st I fr ex A (σ y) := by
  have h := walk_update_of_not_visit (σ := σ) (p := p) st I fr ex y .miss (I y) A (σ y)
    (fun i hi => by
      have := hA (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)
      rwa [pow_succ, Equiv.Perm.mul_apply] at this)
  rwa [Function.update_eq_self] at h

/-- The coupling from a start other than `y`, with the same landing payoffs in both maps: the branches lose at most
`p (P − fr₀)` when the walk reaches `y`, where `P ≥ c` bounds the hit's payoff. -/
theorem walk_probe_le (hp : p ≤ 1) (st : α → St) (y : α) (hy : st y = .fresh) {I0 I1 : α → ℝ≥0∞}
    (hI : ∀ x, I0 x ≤ I1 x) {fr0 fr1 ex0 ex1 c P : ℝ≥0∞} (hfr : fr0 ≤ fr1) (hex : ex0 ≤ ex1) (hc : c ≤ P) :
    ∀ (A : ℕ), (∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) → ∀ r : α,
      p * walk σ p (Function.update st y .hit) (Function.update I1 y c) fr1 ex1 A r +
          (1 - p) * walk σ p (Function.update st y .miss) I0 fr0 ex0 A r ≤
        p * walk σ p st I1 fr1 ex1 A r + (1 - p) * walk σ p st I0 fr0 ex0 A r +
          reach σ p st y A r * (p * (P - fr0))
  | 0, _, r => by simp [walk_zero, reach]
  | A + 1, hA, r => by
      have hA' : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y := fun j h0 hj => hA j h0 (Nat.lt_succ_of_lt hj)
      by_cases hr : r = y
      · subst hr
        rw [walk_succ_hit _ _ _ _ (Function.update_self ..), walk_succ_miss _ _ _ _ (Function.update_self ..),
          walk_succ_fresh _ _ _ _ hy, walk_succ_fresh _ _ _ _ hy, reach_self, Function.update_self,
          walk_update_miss_succ st I0 fr0 ex0 r A hA, one_mul]
        have hmono : walk σ p st I0 fr0 ex0 A (σ r) ≤ walk σ p st I1 fr1 ex1 A (σ r) := walk_mono st hI hfr hex A (σ r)
        set W0 := walk σ p st I0 fr0 ex0 A (σ r)
        set W1 := walk σ p st I1 fr1 ex1 A (σ r)
        calc p * c + (1 - p) * W0 ≤ p * (fr0 + (P - fr0)) + (1 - p) * W0 :=
              add_le_add (mul_le_mul' le_rfl (hc.trans le_add_tsub)) le_rfl
          _ = p * fr0 + (1 - p) * W0 + p * (P - fr0) := by ring
          _ = (p + (1 - p)) * (p * fr0) + (p + (1 - p)) * ((1 - p) * W0) + p * (P - fr0) := by
              rw [add_tsub_cancel_of_le hp]
              ring
          _ = p * (p * fr0 + (1 - p) * W0) + (1 - p) * (p * fr0 + (1 - p) * W0) + p * (P - fr0) := by ring
          _ ≤ p * (p * fr1 + (1 - p) * W1) + (1 - p) * (p * fr0 + (1 - p) * W0) + p * (P - fr0) := by gcongr
      · have hsth : Function.update st y St.hit r = st r := Function.update_of_ne hr _ _
        have hstm : Function.update st y St.miss r = st r := Function.update_of_ne hr _ _
        have hitem : Function.update I1 y c r = I1 r := Function.update_of_ne hr _ _
        have ih := walk_probe_le hp st y hy hI hfr hex hc A hA' (σ r)
        cases h : st r with
        | hit =>
            rw [walk_succ_hit _ _ _ _ (hsth.trans h), walk_succ_hit _ _ _ _ (hstm.trans h),
              walk_succ_hit _ _ _ _ h, walk_succ_hit _ _ _ _ h, reach_succ_hit A hr h, hitem, zero_mul,
              add_zero]
        | miss =>
            rw [walk_succ_miss _ _ _ _ (hsth.trans h), walk_succ_miss _ _ _ _ (hstm.trans h),
              walk_succ_miss _ _ _ _ h, walk_succ_miss _ _ _ _ h, reach_succ_miss A hr h]
            exact ih
        | fresh =>
            rw [walk_succ_fresh _ _ _ _ (hsth.trans h), walk_succ_fresh _ _ _ _ (hstm.trans h),
              walk_succ_fresh _ _ _ _ h, walk_succ_fresh _ _ _ _ h, reach_succ_fresh A hr h]
            set Wh := walk σ p (Function.update st y St.hit) (Function.update I1 y c) fr1 ex1 A (σ r)
            set Wm := walk σ p (Function.update st y St.miss) I0 fr0 ex0 A (σ r)
            set W1 := walk σ p st I1 fr1 ex1 A (σ r)
            set W0 := walk σ p st I0 fr0 ex0 A (σ r)
            set ρ := reach σ p st y A (σ r)
            calc p * (p * fr1 + (1 - p) * Wh) + (1 - p) * (p * fr0 + (1 - p) * Wm)
                = p * (p * fr1) + (1 - p) * (p * fr0) + (1 - p) * (p * Wh + (1 - p) * Wm) := by ring
              _ ≤ p * (p * fr1) + (1 - p) * (p * fr0) + (1 - p) * (p * W1 + (1 - p) * W0 + ρ * (p * (P - fr0))) := by
                  gcongr
              _ = _ := by ring

/-- The coupling from the start `y` itself: the miss branch turns `y` into a cached start, whose landing payoff
`fr_m ≤ fr₀ + δ` is at most `δ` more; the total loss is at most `δ` when `c ≤ fr₀ + δ`. -/
theorem walk_probe_start_le (hp : p ≤ 1) (st : α → St) (y : α) (hy : st y = .fresh) {I0 I1 : α → ℝ≥0∞}
    (hI : ∀ x, I0 x ≤ I1 x) {fr0 fr1 frh frm ex0 ex1 c δ : ℝ≥0∞} (hfr : fr0 ≤ fr1) (hex : ex0 ≤ ex1)
    (hc : c ≤ fr0 + δ) (hm : frm ≤ fr0 + δ) (A : ℕ) (hA : ∀ j, 0 < j → j < A + 1 → (σ ^ j) y ≠ y) :
    p * walk σ p (Function.update st y .hit) (Function.update I1 y c) frh ex1 (A + 1) y +
        (1 - p) * walk σ p (Function.update st y .miss) I0 frm ex0 (A + 1) y ≤
      p * walk σ p st I1 fr1 ex1 (A + 1) y + (1 - p) * walk σ p st I0 fr0 ex0 (A + 1) y + δ := by
  rw [walk_succ_hit _ _ _ _ (Function.update_self ..), walk_succ_miss _ _ _ _ (Function.update_self ..),
    walk_succ_fresh _ _ _ _ hy, walk_succ_fresh _ _ _ _ hy, Function.update_self,
    walk_update_miss_succ st I0 frm ex0 y A hA]
  have hid : walk σ p st (fun _ => 0) 1 0 A (σ y) ≤ 1 := walk_le hp st (fun _ => zero_le_one) le_rfl zero_le_one A _
  have hW : walk σ p st I0 frm ex0 A (σ y) ≤ walk σ p st I0 fr0 ex0 A (σ y) + δ := by
    calc walk σ p st I0 frm ex0 A (σ y) ≤ walk σ p st I0 (fr0 + δ) ex0 A (σ y) :=
          walk_mono st (fun _ => le_rfl) hm le_rfl A _
      _ = walk σ p st I0 fr0 ex0 A (σ y) + δ * walk σ p st (fun _ => 0) 1 0 A (σ y) := walk_fr_add _ _ _ _ _ _ _
      _ ≤ walk σ p st I0 fr0 ex0 A (σ y) + δ := add_le_add le_rfl (mul_le_of_le_one_right' hid)
  have hmono : walk σ p st I0 fr0 ex0 A (σ y) ≤ walk σ p st I1 fr1 ex1 A (σ y) := walk_mono st hI hfr hex A (σ y)
  set W0 := walk σ p st I0 fr0 ex0 A (σ y)
  set W1 := walk σ p st I1 fr1 ex1 A (σ y)
  calc p * c + (1 - p) * walk σ p st I0 frm ex0 A (σ y) ≤ p * (fr0 + δ) + (1 - p) * (W0 + δ) :=
        add_le_add (mul_le_mul' le_rfl hc) (mul_le_mul' le_rfl hW)
    _ = p * fr0 + (1 - p) * W0 + (p + (1 - p)) * δ := by ring
    _ = (p + (1 - p)) * (p * fr0) + (p + (1 - p)) * ((1 - p) * W0) + δ := by
        rw [add_tsub_cancel_of_le hp]
        ring
    _ = p * (p * fr0 + (1 - p) * W0) + (1 - p) * (p * fr0 + (1 - p) * W0) + δ := by ring
    _ ≤ p * (p * fr1 + (1 - p) * W1) + (1 - p) * (p * fr0 + (1 - p) * W0) + δ := by gcongr

end GroupRowWalk

omit [Params] in
/-- `freshAvg` of a linear combination. -/
theorem freshAvg_lin {V : Type} (U : Finset V) (a b : ℝ≥0∞) (g h : V → ℝ≥0∞) :
    freshAvg U (fun u => a * g u + b * h u) = a * freshAvg U g + b * freshAvg U h := by
  unfold freshAvg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [Params] in
/-- An outside draw commutes with `freshAvg`. -/
theorem expect_freshAvg {α W : Type} (μ : PMF α) (U : Finset W) (g : α → W → ℝ≥0∞) :
    expect μ (fun a => freshAvg U (g a)) = freshAvg U fun u => expect μ fun a => g a u := by
  simp only [freshAvg, expect_const_mul, expect_finset_sum]

omit [Params] in
/-- **The group row on walk values** (SELECTION §4.2): a fresh `y` is probed, landing with probability `p` and a
drawn view `w` (its outcome `tag w`), on base functions `F¹_w ≥ F⁰`, with the exact item
`E_w F¹_w(tag w) ≤ F⁰(ph)`; the coupled group values lose at most `(2 − p)(F⁰(ph) − F⁰(∅))`. -/
theorem gv_probe_le {α V W : Type} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} {p : ℝ≥0∞} (hp : p ≤ 1)
    {A : ℕ} (hA1 : 0 < A) (hA : ∀ x j, 0 < j → j < A → (σ ^ j) x ≠ x) (st : α → St) (y : α)
    (hy : st y = .fresh) (ext : α → Multiset V) (U : Finset V) (μ : PMF W) (tag : W → Multiset V)
    (F1 : W → Multiset V → ℝ≥0∞) (F0 : Multiset V → ℝ≥0∞) (h10 : ∀ w d, F0 d ≤ F1 w d)
    (hitem : expect μ (fun w => F1 w (tag w)) ≤ freshAvg U (fun a => F0 {a})) :
    p * expect μ (fun w => gv σ p (Function.update st y .hit) (fun x => F1 w (Function.update ext y (tag w) x))
          (F1 w 0) (freshAvg U fun a => F1 w {a}) A) +
        (1 - p) * gv σ p (Function.update st y .miss) (fun x => F0 (ext x)) (F0 0) (freshAvg U fun a => F0 {a}) A ≤
      gv σ p st (fun x => p * expect μ (fun w => F1 w (ext x)) + (1 - p) * F0 (ext x))
          (p * expect μ (fun w => F1 w 0) + (1 - p) * F0 0)
          (freshAvg U fun a => p * expect μ (fun w => F1 w {a}) + (1 - p) * F0 {a}) A +
        (2 - p) * (freshAvg U (fun a => F0 {a}) - F0 0) := by
  have hle : ∀ d, F0 d ≤ expect μ (fun w => F1 w d) := fun d =>
    (expect_const μ (F0 d)).symm.le.trans (expect_mono μ fun w => h10 w d)
  have hI : ∀ x, F0 (ext x) ≤ expect μ (fun w => F1 w (ext x)) := fun x => hle _
  have hitem' : (fun x => expect μ fun w => F1 w (Function.update ext y (tag w) x)) =
      Function.update (fun x => expect μ fun w => F1 w (ext x)) y (expect μ fun w => F1 w (tag w)) := by
    funext x
    by_cases hx : x = y
    · rw [hx]
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hx]
  have hPfr : freshAvg U (fun a => F0 {a}) ≤ freshAvg U (fun a => expect μ fun w => F1 w {a}) :=
    freshAvg_mono U fun a _ => hle _
  set P := freshAvg U (fun a => F0 {a}) with hP
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  -- the loss of each start
  set D : α → ℝ≥0∞ := fun r => if r = y then P - F0 0 else
    reach σ p st y (A' + 1) r * (p * (P - if st r = .fresh then F0 0 else P)) with hD
  have hpt : ∀ r, p * expect μ (fun w => walk σ p (Function.update st y .hit)
          (fun x => F1 w (Function.update ext y (tag w) x))
          (if Function.update st y .hit r = .fresh then F1 w 0 else freshAvg U fun a => F1 w {a}) (F1 w 0) (A' + 1) r) +
        (1 - p) * walk σ p (Function.update st y .miss) (fun x => F0 (ext x))
          (if Function.update st y .miss r = .fresh then F0 0 else P) (F0 0) (A' + 1) r ≤
      walk σ p st (fun x => p * expect μ (fun w => F1 w (ext x)) + (1 - p) * F0 (ext x))
          (if st r = .fresh then p * expect μ (fun w => F1 w 0) + (1 - p) * F0 0 else
            freshAvg U fun a => p * expect μ (fun w => F1 w {a}) + (1 - p) * F0 {a})
          (p * expect μ (fun w => F1 w 0) + (1 - p) * F0 0) (A' + 1) r + D r := by
    intro r
    rw [expect_walk, hitem']
    by_cases hr : r = y
    · rw [hr]
      simp only [Function.update_self, hy, ↓reduceIte, reduceCtorEq, hD]
      rw [walk_lin]
      exact walk_probe_start_le hp st y hy hI (hle 0) (hle 0) (hitem.trans le_add_tsub) le_add_tsub A'
        (hA y)
    · simp only [Function.update_of_ne hr, hD, hr, ↓reduceIte]
      by_cases hf : st r = .fresh
      · simp only [hf, ↓reduceIte]
        rw [walk_lin]
        exact walk_probe_le hp st y hy hI (hle 0) (hle 0) hitem (A' + 1) (hA y) r
      · simp only [hf, ↓reduceIte]
        rw [expect_freshAvg, freshAvg_lin, walk_lin]
        exact walk_probe_le hp st y hy hI hPfr (hle 0) hitem (A' + 1) (hA y) r
  -- the losses add up to `(2 − p) δ₀`
  have hDsum : ∑ r, D r ≤ (2 - p) * (P - F0 0) := by
    have hsplit : ∀ r, D r ≤ (if r = y then P - F0 0 else 0) +
        (if r ≠ y ∧ st r = .fresh then reach σ p st y (A' + 1) r else 0) * (p * (P - F0 0)) := by
      intro r
      by_cases hr : r = y
      · simp [hD, hr]
      · by_cases hf : st r = .fresh
        · simp [hD, hr, hf]
        · simp [hD, hr, hf]
    have hreach := sum_reach_le (σ := σ) hp st y (A' + 1) (hA y)
    calc ∑ r, D r ≤ ∑ r, ((if r = y then P - F0 0 else 0) +
          (if r ≠ y ∧ st r = .fresh then reach σ p st y (A' + 1) r else 0) * (p * (P - F0 0))) :=
          Finset.sum_le_sum fun r _ => hsplit r
      _ = (P - F0 0) + p * (∑ r, if r ≠ y ∧ st r = .fresh then reach σ p st y (A' + 1) r else 0) * (P - F0 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul]
          simp only [Finset.mem_univ, ↓reduceIte]
          ring
      _ ≤ (P - F0 0) + (1 - p) * (P - F0 0) := add_le_add le_rfl (mul_le_mul' hreach le_rfl)
      _ = (2 - p) * (P - F0 0) := by
          rw [show (2 : ℝ≥0∞) - p = 1 + (1 - p) from (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top
            ENNReal.one_ne_top hp) (by rw [add_assoc, tsub_add_cancel_of_le hp, one_add_one_eq_two])).symm]
          ring
  unfold gv
  rw [expect_finset_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ r, (walk σ p st (fun x => p * expect μ (fun w => F1 w (ext x)) + (1 - p) * F0 (ext x))
          (if st r = .fresh then p * expect μ (fun w => F1 w 0) + (1 - p) * F0 0 else
            freshAvg U fun a => p * expect μ (fun w => F1 w {a}) + (1 - p) * F0 {a})
          (p * expect μ (fun w => F1 w 0) + (1 - p) * F0 0) (A' + 1) r + D r) :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = _ + ∑ r, D r := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl hDsum

theorem stOf_landDigest (σ : HState) (m : Message) (y : Randomness) (v : View) :
    stOf (σ.landDigest m y v) m = Function.update (stOf σ m) y .hit := by
  funext R
  by_cases h : R = y
  · rw [h, Function.update_self]
    simp [stOf, HState.landDigest_cache_self]
  · rw [Function.update_of_ne h]
    simp only [stOf]
    rw [HState.landDigest_cache_of_ne _ v (show (m, R) ≠ (m, y) by simp [h])]

theorem extOf_landDigest (σ : HState) (m : Message) (y : Randomness) (v : View) :
    extOf (σ.landDigest m y v) m = Function.update (extOf σ m) y {Addition.tagged ⟨.real m y, v⟩} := by
  funext R
  by_cases h : R = y
  · rw [h, Function.update_self]
    simp [extOf, HState.landDigest_cache_self]
  · rw [Function.update_of_ne h]
    simp only [extOf]
    rw [HState.landDigest_cache_of_ne _ v (show (m, R) ≠ (m, y) by simp [h])]

theorem stOf_missDigest (σ : HState) (m : Message) (y : Randomness) :
    stOf (σ.missDigest m y) m = Function.update (stOf σ m) y .miss := by
  funext R
  by_cases h : R = y
  · rw [h, Function.update_self]
    simp [stOf, HState.missDigest_cache_self]
  · rw [Function.update_of_ne h]
    simp only [stOf]
    rw [HState.missDigest_cache_of_ne _ (show (m, R) ≠ (m, y) by simp [h])]

theorem extOf_missDigest (σ : HState) (m : Message) (y : Randomness) (hy : σ.cache m y = .fresh) :
    extOf (σ.missDigest m y) m = extOf σ m := by
  funext R
  by_cases h : R = y
  · rw [h]
    simp [extOf, HState.missDigest_cache_self, hy]
  · simp only [extOf]
    rw [HState.missDigest_cache_of_ne _ (show (m, R) ≠ (m, y) by simp [h])]

/-- **Lemma GR** (SELECTION §4.2). For a fresh `y` of an unsigned `m`, base functions `F¹_v` (landed with view `v`)
and `F⁰` (not landed) with `F¹_v ≥ F⁰`, and the exact item
`E_v F¹_v(sel y) ≤ F⁰(ph)` (label invariance, fact (i)):
`λ E_v G_{st[y→hit,v]}(F¹_v) + (1 − λ) G_{st[y→miss]}(F⁰) ≤ G_st(H) + (2 − λ)ν δ₀`, with
`H = λ E_v F¹_v + (1 − λ) F⁰` and `δ₀ = F⁰(ph) − F⁰(∅)`. -/
theorem group_row (σ : HState) (m : Message) (y : Randomness) (hy : σ.cache m y = .fresh)
    (F1 : View → Multiset Addition → ℝ≥0∞) (F0 : Multiset Addition → ℝ≥0∞) (h10 : ∀ v d, F0 d ≤ F1 v d)
    (hitem : expect (unif View) (fun v => F1 v {Addition.tagged ⟨.real m y, v⟩}) ≤
      freshAvg phantomSet (fun a => F0 {a})) :
    landE * expect (unif View) (fun v => tGroup (σ.landDigest m y v) m (F1 v) 0) +
        (1 - landE) * tGroup (σ.missDigest m y) m F0 0 ≤
      tGroup σ m (fun d => landE * expect (unif View) (fun v => F1 v d) + (1 - landE) * F0 d) 0 +
        (2 - landE) * nuE * (freshAvg phantomSet (fun a => F0 {a}) - F0 0) := by
  have hy' : stOf σ m y = .fresh := by simp [stOf, hy]
  have hA : ∀ x j, 0 < j → j < digestAttemptLimit → (succRand ^ j) x ≠ x :=
    fun x j h0 hj => Security.GraphView.nextRand_pow_ne x j h0 (lt_trans hj digestAttemptLimit_lt)
  have h := gv_probe_le (σ := succRand) landE_le_one (by unfold digestAttemptLimit; positivity) hA (stOf σ m) y
    hy' (extOf σ m) phantomSet (unif View) (fun v => {Addition.tagged ⟨.real m y, v⟩}) F1 F0 h10 hitem
  unfold tGroup grp
  simp only [stOf_landDigest, extOf_landDigest, stOf_missDigest, extOf_missDigest σ m y hy, zero_add]
  rw [expect_const_mul, nuE_eq_inv_card]
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul' (le_refl (Fintype.card Randomness : ℝ≥0∞)⁻¹) h).trans (le_of_eq ?_))
  · ring
  · ring

/-! ## Lemmas EX, Y, MT (PHASE1B-v2 §6.2) -/

/-- **Lemma EX** (exchangeability): `E_v g(X + e_v ⊕ v_tag) ≤ E_{u,v} g(X + e_v ⊕ ph(u))`, for a new pending
element `e_v` with label `(m, R)` at a completed state whose pending phantoms have their own disclosures. The label
is new: `X` has no pending copy of `(m, R)` (at a completion of a well-formed state with `(m, R)` uncached this is
`HState.WF.pending_hit`). -/
theorem exchange (X : HState) (m : Message) (R : Randomness) (n : ℕ) (hX : X.PhantomsDisclosed)
    (hmR : ∀ e ∈ X.pending, e.id ≠ .real m R) :
    expect (unif View) (fun v => gfun ((X.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) n) ≤
      expect (unif View) (fun v => expect (unif View) fun u =>
        gfun ((X.landDigest m R v).complete {Addition.phantom u}) n) := by
  -- adding the pending element `e_v` moves up in `⪯` ((M2))
  have hle : ∀ u v, (X.complete {Addition.phantom u}).Le ((X.landDigest m R v).complete {Addition.phantom u}) :=
    fun u v =>
      { probes := rfl, views := le_rfl, pending := add_le_add_left (Multiset.le_cons_self _ _) _,
        skH := subset_rfl, pre := subset_rfl, labH := subset_rfl, depth := fun _ => Or.inr rfl,
        mark := fun _ => subset_rfl, tickets := le_rfl, bad := id }
  calc expect (unif View) (fun v => gfun ((X.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) n)
      ≤ expect (unif View) (fun v => gfun (X.complete {Addition.phantom v}) n) :=
        expect_mono _ fun v => tsub_le_tsub_left (psi0_phantom_le_tagged X m R v n hX hmR) 1
    _ = expect (unif View) (fun _ => expect (unif View) fun u => gfun (X.complete {Addition.phantom u}) n) :=
        (expect_const _ _).symm
    _ ≤ _ := expect_mono _ fun v => expect_mono _ fun u => gfun_mono (hle u v) n

/-- With `p = 1` and no rejected position a scan stops at its start: a hit gives its item, a fresh position lands. -/
theorem walk_one_succ {α : Type} (τ : Equiv.Perm α) {st : α → St} (hst : ∀ r, st r ≠ .miss) (item : α → ℝ≥0∞)
    (fr ex : ℝ≥0∞) (A : ℕ) (r : α) : walk τ 1 st item fr ex (A + 1) r = if st r = .hit then item r else fr := by
  cases h : st r with
  | hit => rw [walk_succ_hit _ _ _ _ h]; simp
  | miss => exact absurd h (hst r)
  | fresh => rw [walk_succ_fresh _ _ _ _ h]; simp

/-- The group law of `T_m` at `λ = 1` with no misses: each hit is selected with probability `ν`, and each fresh
position leaves `T_m` empty. -/
theorem tGroup_of_landE_one (hland : landE = 1) (σ : HState) (m : Message) (hmiss : ∀ R', σ.cache m R' ≠ .miss)
    (F : Multiset Addition → ℝ≥0∞) :
    tGroup σ m F 0 = (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
      ∑ r, if stOf σ m r = .hit then F (extOf σ m r) else F 0 := by
  have hst : ∀ r, stOf σ m r ≠ .miss := fun r h => by
    cases hc : σ.cache m r with
    | fresh => simp [stOf, hc] at h
    | miss => exact hmiss r hc
    | hit v => simp [stOf, hc] at h
  obtain ⟨A, hA⟩ : ∃ A, digestAttemptLimit = A + 1 := ⟨2 ^ 32 - 1, by unfold digestAttemptLimit; norm_num⟩
  unfold tGroup grp gv
  rw [hland, hA]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [walk_one_succ _ hst]
  by_cases h : stOf σ m r = .hit
  · simp [h]
  · have hf : stOf σ m r = .fresh := by
      cases h' : stOf σ m r
      · rfl
      · exact absurd h' (hst r)
      · exact absurd h' h
    simp [hf]

/-- **Lemma MT** (mass transfer; automated form, `λ = 1`): with no misses in `m`'s cache, `T_m` selects each hit
with probability `ν` and is `none` otherwise; a landed fresh digest at `R ∉ Q_m` moves mass `ν` from `none` to the
new pair and leaves the old pairs' masses unchanged. Stated additively (no truncated subtraction):
`G'(F) + ν F(∅) = G(F) + ν F(sel (m, R))`. -/
theorem mass_transfer_auto (σ : HState) (m : Message) (R : Randomness) (hR : σ.cache m R = .fresh)
    (hland : landE = 1) (hmiss : ∀ R', σ.cache m R' ≠ .miss) (v : View) (F : Multiset Addition → ℝ≥0∞) :
    tGroup (σ.landDigest m R v) m F 0 + nuE * F 0 =
      tGroup σ m F 0 + nuE * F {Addition.tagged ⟨.real m R, v⟩} := by
  have hmiss' : ∀ R', (σ.landDigest m R v).cache m R' ≠ .miss := fun R' => by
    by_cases h : R' = R
    · subst h
      rw [HState.landDigest_cache_self]
      simp
    · rw [HState.landDigest_cache_of_ne _ v (by simp [h])]
      exact hmiss R'
  have hagree : ∀ r, r ≠ R → stOf (σ.landDigest m R v) m r = stOf σ m r ∧
      extOf (σ.landDigest m R v) m r = extOf σ m r := fun r hr => by
    have hne : (m, r) ≠ (m, R) := by simp [hr]
    unfold stOf extOf
    rw [HState.landDigest_cache_of_ne _ v hne]
    exact ⟨rfl, rfl⟩
  rw [tGroup_of_landE_one hland _ _ hmiss', tGroup_of_landE_one hland _ _ hmiss, nuE_eq_inv_card, ← mul_add,
    ← mul_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ R), ← Finset.add_sum_erase _ _ (Finset.mem_univ R),
    Finset.sum_congr rfl fun r hr => by rw [(hagree r (Finset.ne_of_mem_erase hr)).1,
      (hagree r (Finset.ne_of_mem_erase hr)).2]]
  simp only [stOf, extOf, HState.landDigest_cache_self, hR]
  simp only [ite_true, reduceCtorEq, ite_false]
  ring

/-! ## The cap supermartingale (SELECTION §2.3, §4.3) -/

/-- `Λ(L, n) = (65/64)^L (1 + λ/64)^n (64/65)^Lmax`: the existing `ForsPotential.lam`. -/
noncomputable def capLam (x L n : ℕ) : ℝ≥0∞ := Security.ForsPotential.lam (capOf x) L n

/-- `λ` is the landing probability of the cover potential. -/
theorem landE_eq_landing : landE = Security.ForsPrice.landing := by
  unfold landE landNN Security.ForsPrice.landing
  rw [ENNReal.coe_inv (by positivity)]
  push_cast
  rfl

/-- The exact one-step identity on a fresh digest for an unsigned message:
`λ Λ(L+1, n) + (1 − λ) Λ(L, n) = Λ(L, n+1)` (SELECTION §4.3, "Cap part"; the existing `lam_newPair`). -/
theorem capLam_step (x L n : ℕ) :
    landE * capLam x (L + 1) n + (1 - landE) * capLam x L n = capLam x L (n + 1) := by
  rw [landE_eq_landing]
  unfold capLam Security.ForsPotential.lam
  set l := Security.ForsPrice.landing
  have hstep : l * ((65 : ℝ≥0∞) / 64) + (1 - l) = 1 + l / 64 := by
    have h65 : ((65 : ℝ≥0∞) / 64) = 1 + 1 / 64 := by
      rw [show (65 : ℝ≥0∞) = 64 + 1 by norm_num, ENNReal.add_div, ENNReal.div_self (by norm_num) (by norm_num)]
    rw [h65, mul_add, mul_one, add_right_comm, add_tsub_cancel_of_le Security.ForsPrice.landing_le_one, mul_one_div]
  calc l * (((65 : ℝ≥0∞) / 64) ^ (L + 1) * (1 + l / 64) ^ n * ((64 : ℝ≥0∞) / 65) ^ capOf x) +
        (1 - l) * (((65 : ℝ≥0∞) / 64) ^ L * (1 + l / 64) ^ n * ((64 : ℝ≥0∞) / 65) ^ capOf x)
      = ((65 : ℝ≥0∞) / 64) ^ L * (1 + l / 64) ^ n * ((64 : ℝ≥0∞) / 65) ^ capOf x *
          (l * ((65 : ℝ≥0∞) / 64) + (1 - l)) := by
        rw [pow_succ]
        ring
    _ = _ := by rw [hstep, pow_succ]; ring

/-- `Λ ≥ 1` once `L ≥ Lmax` (the existing `one_le_lam`). -/
theorem one_le_capLam (x L n : ℕ) (h : capOf x ≤ L) : 1 ≤ capLam x L n :=
  Security.ForsPotential.one_le_lam h n

/-- `Λ` is nondecreasing in `L` and `n` (the existing `lam_mono`). -/
theorem capLam_mono {x L L' n n' : ℕ} (hL : L ≤ L') (hn : n ≤ n') : capLam x L n ≤ capLam x L' n' :=
  Security.ForsPotential.lam_mono hL hn

/-- The start value: `Λ(0, x) ≤ 2^-512` (SELECTION §5 step 4 has `(64/65)^(2^15) = 2^-732.9`; the existing
`lam_start_le_pow` stops at `2^-512`, which the closing arithmetic allows). -/
theorem capLam_start (x : ℕ) : capLam x 0 x ≤ ((2 : ℝ≥0∞)⁻¹) ^ 512 :=
  Security.H0.lam_start_le_pow x 512 le_rfl

end leanSphincs.V2
