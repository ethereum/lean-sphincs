module

public import Proof.Qrpm.Assembly.SingleWiring
public import Proof.Qrpm.Multi.Coordinates
public import Proof.Qrpm.Multi.Counts

@[expose] public section

/-!
# The joint single masks of all users

The one-block candidate labels of all users are `Singleₙ n = Fin n × (Position × Digest)`; the
label `(i, l)` enters at the first block of user `i`'s one-block input, `block (par i) l`. The
first block fixes the public parameter at offset `0` and the whole one-block input
(`block_eq_block`), so for distinct public parameters the entering points of all labels are
distinct (`blockₙ_injective`), whatever the shared keys.

* `Uniqueₙ par π f`: the masked rates and masked output capacities of **all** labels of **all**
  users are injective. It depends only on the parameters, `π` and the shared keys `f`, and it
  forces distinct blocks and parameters (`Uniqueₙ.blk_injective`, `Uniqueₙ.par_injective`) and
  each scalar `Unique` (`Uniqueₙ.unique`).
* `card_singleₙ`: `#Singleₙ ≤ n · 2^201` from `#Position ≤ 2^57` (a hypothesis here).
* `unique_badₙ`: for distinct parameters and every key pair, `Uniqueₙ` fails for at most
  `(n·2^201)²(2^-1087 + 2^-511) ≤ n²·2^-108` of the permutations; `unique_bad_le`: `≤ 2^-28`
  for `n ≤ 2^40`.
* `paramₙ`, `param_injective`, `unique_bad_param`: the same at the public words `A` of the users;
  `unique_bad_profile`, `unique_bad_profile_le`: with the position count `card_position_lt`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged _root_.leanSphincs.QuantumGame.Qrpm.Load
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge
open scoped ENNReal Classical

section labels

variable [Params] {n : ℕ}

/-- The one-block candidate labels of all users. -/
abbrev Singleₙ (n : ℕ) := Fin n × Joint.Single

/-- The entering block of a label: the first block of its user's one-block input. -/
noncomputable def blockₙ (par : Fin n → PublicParameter) (l : Singleₙ n) : X :=
  Joint.block (par l.1) l.2

/-- The masked cells of all labels of all users, for the shared keys. -/
noncomputable def masksₙ (par : Fin n → PublicParameter) (π : Equiv.Perm (X × Z)) :
    Mass.LabCells X Z (Singleₙ n) JointKey where
  blkX _ := blockₙ par
  rateX f l := (π (blockₙ par l, (keys f).1 (blockₙ par l))).1
  capZ f l := gcap (keys f).2 (π (blockₙ par l, (keys f).1 (blockₙ par l)))

/-- **The joint enabling condition**: injective masked rates and masked capacities over all
labels of all users. -/
def Uniqueₙ (par : Fin n → PublicParameter) (π : Equiv.Perm (X × Z)) (f : JointKey) : Prop :=
  Function.Injective ((masksₙ par π).rateX f) ∧ Function.Injective ((masksₙ par π).capZ f)

/-- **The first block fixes the public parameter and the label.** -/
theorem block_eq_block {P P' : PublicParameter} {l l' : Joint.Single}
    (h : Joint.block P l = Joint.block P' l') : P = P' ∧ l = l' := by
  have hh := (Joint.head_block P l).trans ((congrArg some h).trans (Joint.head_block P' l').symm)
  have hP : P = P' := (tweak_head_inj hh).2
  subst hP
  exact ⟨rfl, Joint.block_injective P h⟩

/-- **Distinct parameters give distinct entering blocks** for all labels of all users. -/
theorem blockₙ_injective {par : Fin n → PublicParameter} (hpar : Function.Injective par) :
    Function.Injective (blockₙ par) := by
  rintro ⟨i, l⟩ ⟨i', l'⟩ h
  obtain ⟨hp, hl⟩ := block_eq_block h
  exact Prod.ext (hpar hp) hl

variable {par : Fin n → PublicParameter} {π : Equiv.Perm (X × Z)} {f : JointKey}

/-- The masked rate is a function of the entering block, so `Uniqueₙ` forces distinct blocks. -/
theorem Uniqueₙ.blk_injective (h : Uniqueₙ par π f) : Function.Injective (blockₙ par) :=
  fun a b hab ↦ h.1 (by simp only [masksₙ, hab])

/-- `Uniqueₙ` forces distinct public parameters: no injectivity of the users' words is assumed
on the enabled branch. -/
theorem Uniqueₙ.par_injective (h : Uniqueₙ par π f) (l : Joint.Single) :
    Function.Injective par := by
  intro i j hij
  have := h.blk_injective (a₁ := (i, l)) (a₂ := (j, l)) (by simp only [blockₙ, hij])
  exact congrArg Prod.fst this

/-- The scalar masks of user `i` are the joint masks at its labels. -/
theorem Uniqueₙ.unique (h : Uniqueₙ par π f) (i : Fin n) : Joint.Unique (par i) π f :=
  ⟨fun a b hab ↦ congrArg Prod.snd (h.1 (a₁ := (i, a)) (a₂ := (i, b)) hab),
    fun a b hab ↦ congrArg Prod.snd (h.2 (a₁ := (i, a)) (a₂ := (i, b)) hab)⟩

/-- The cells of the global masks for `Mass.singleSources`: all three are injective on the
enabled branch. -/
theorem Uniqueₙ.cells (h : Uniqueₙ par π f) :
    Function.Injective ((masksₙ par π).capZ f) ∧ Function.Injective ((masksₙ par π).blkX f) ∧
      Function.Injective ((masksₙ par π).rateX f) :=
  ⟨h.2, h.blk_injective, h.1⟩

end labels

section count

variable [Params] {n : ℕ}

/-- **`#Singleₙ ≤ n · 2^201`**, from the position count `#Position ≤ 2^57`. -/
theorem card_singleₙ (hP : Fintype.card Security.Position ≤ 2 ^ 57) :
    (Fintype.card (Singleₙ n) : ℝ≥0∞) ≤ n * 2 ^ 201 := by
  have hd : Fintype.card Digest = 2 ^ 144 := by rw [Fintype.card_bitVec, digestBits_eq]
  have hs : Fintype.card Joint.Single ≤ 2 ^ 201 := by
    rw [Fintype.card_prod, hd, show (2 : ℕ) ^ 201 = 2 ^ 57 * 2 ^ 144 by norm_num]
    exact Nat.mul_le_mul_right _ hP
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  gcongr
  exact_mod_cast hs

private theorem two_le_card : 2 ≤ Fintype.card (X × Z) := by
  rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 1088 + 512)

/-- `(n·2^201)² · 2^a · 2^-1599 = n² · 2^-b` for `402 + a + b = 1599`. -/
private theorem scale (n : ℕ) (a b : ℕ) (h : 402 + a + b = 1599) :
    ((n : ℝ≥0∞) * 2 ^ 201) ^ 2 * ((2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ 1599)⁻¹) =
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ (201 * 2)), ← pow_add, ← h,
    show 402 + a + b = (201 * 2 + a) + b by omega, two_pow_mul_inv]

/-- **The joint masks are injective but for `n² · 2^-108`** of the permutations, for distinct
public parameters and every shared key pair. -/
theorem unique_badₙ (hP : Fintype.card Security.Position ≤ 2 ^ 57)
    {par : Fin n → PublicParameter} (hpar : Function.Injective par) (f : JointKey) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Uniqueₙ par π f)) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ := by
  have hι : Function.Injective fun l : Singleₙ n ↦ (blockₙ par l, (keys f).1 (blockₙ par l)) :=
    fun l l' h ↦ blockₙ_injective hpar (congrArg Prod.fst h)
  have hS := card_singleₙ (n := n) hP
  have hD := Joint.card_perm_den
  have hr : avg (fun π : Equiv.Perm (X × Z) ↦
      flag (¬Function.Injective ((masksₙ par π).rateX f))) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 685)⁻¹ := by
    refine (avg_not_injective_le (fun π l ↦ (masksₙ par π).rateX f l)
      fun a b hab ↦ avg_perm_rate_le (hι.ne hab) two_le_card).trans ?_
    rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat]
    calc (Fintype.card (Singleₙ n) : ℝ≥0∞) ^ 2 *
          ((2 : ℝ≥0∞) ^ 512 * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
        ≤ ((n : ℝ≥0∞) * 2 ^ 201) ^ 2 * (2 ^ 512 * (2 ^ 1599)⁻¹) := by gcongr
      _ = _ := scale n 512 685 (by norm_num)
  have hc : avg (fun π : Equiv.Perm (X × Z) ↦
      flag (¬Function.Injective ((masksₙ par π).capZ f))) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 109)⁻¹ := by
    refine (avg_not_injective_le (fun π l ↦ (masksₙ par π).capZ f l)
      fun a b hab ↦ avg_perm_gcap_le (keys f).2 (hι.ne hab) two_le_card).trans ?_
    rw [card_rate, Nat.cast_pow, Nat.cast_ofNat]
    calc (Fintype.card (Singleₙ n) : ℝ≥0∞) ^ 2 *
          ((2 : ℝ≥0∞) ^ 1088 * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
        ≤ ((n : ℝ≥0∞) * 2 ^ 201) ^ 2 * (2 ^ 1088 * (2 ^ 1599)⁻¹) := by gcongr
      _ = _ := scale n 1088 109 (by norm_num)
  have hor (π : Equiv.Perm (X × Z)) : flag (¬Uniqueₙ par π f) ≤
      flag (¬Function.Injective ((masksₙ par π).rateX f)) +
        flag (¬Function.Injective ((masksₙ par π).capZ f)) := by
    by_cases ha : Function.Injective ((masksₙ par π).rateX f)
    · by_cases hb : Function.Injective ((masksₙ par π).capZ f)
      · rw [flag_false (not_not.mpr ⟨ha, hb⟩)]
        exact zero_le
      · rw [flag_true hb, flag_true fun hu : Uniqueₙ par π f ↦ hb hu.2]
        exact le_add_self
    · rw [flag_true ha, flag_true fun hu : Uniqueₙ par π f ↦ ha hu.1]
      exact le_self_add
  calc avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Uniqueₙ par π f))
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Function.Injective ((masksₙ par π).rateX f)) +
          flag (¬Function.Injective ((masksₙ par π).capZ f))) := avg_mono hor
    _ = _ := avg_add _ _
    _ ≤ (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 685)⁻¹ + (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 109)⁻¹ :=
        add_le_add hr hc
    _ ≤ (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 109)⁻¹ + (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 109)⁻¹ := by
        gcongr <;> norm_num
    _ = (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ := by
        rw [← mul_add, ← two_mul]
        congr 1
        simpa only [pow_one] using two_pow_mul_inv 1 108

/-- **`n² · 2^-108 ≤ 2^-28`** in the useful range `n ≤ 2^40`. -/
theorem unique_bad_le (hP : Fintype.card Security.Position ≤ 2 ^ 57) (hn : n ≤ 2 ^ 40)
    {par : Fin n → PublicParameter} (hpar : Function.Injective par) (f : JointKey) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Uniqueₙ par π f)) ≤ ((2 : ℝ≥0∞) ^ 28)⁻¹ := by
  refine (unique_badₙ hP hpar f).trans ?_
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  calc (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ ≤ (2 ^ 40) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ := by
        gcongr
    _ = _ := by rw [← pow_mul]; exact two_pow_mul_inv 80 28

end count

section profile

variable (p : Spec.Profile) {n : ℕ}

/-- The public parameters of the users' public words. -/
noncomputable def paramₙ (A : Fin n → Private.Word) : Fin n → @PublicParameter p.params :=
  fun i ↦ Joint.param p (A i)

/-- **The public parameter determines the public word.** -/
theorem param_injective : Function.Injective (Joint.param p) := by
  let _ := p.params
  intro P P' h
  have e : P.toList = P'.toList := by
    rw [← StaticWave.GraphSigner.par_bytes p P (Classical.arbitrary _),
      ← StaticWave.GraphSigner.par_bytes p P' (Classical.arbitrary _)]
    exact congrArg (bytesLE hashBytes) h
  exact Vector.toList_inj.mp e

theorem paramₙ_injective {A : Fin n → Private.Word} (hA : Function.Injective A) :
    Function.Injective (paramₙ p A) :=
  (param_injective p).comp hA

/-- **`E_dis` at the users' words**: for injective words and every key pair, the joint masks
fail for at most `n² · 2^-108` of the permutations. -/
theorem unique_bad_param (hP : Fintype.card (@Security.Position p.params) ≤ 2 ^ 57)
    {A : Fin n → Private.Word} (hA : Function.Injective A) (f : JointKey) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬@Uniqueₙ p.params n (paramₙ p A) π f)) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ :=
  @unique_badₙ p.params n hP _ (paramₙ_injective p hA) f

/-- **`E_dis` for both profiles**, with the position count `#Position < 2^57`. -/
theorem unique_bad_profile {A : Fin n → Private.Word} (hA : Function.Injective A) (f : JointKey) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬@Uniqueₙ p.params n (paramₙ p A) π f)) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 108)⁻¹ :=
  unique_bad_param p (card_position_lt p).le hA f

/-- **`E_dis ≤ 2^-28`** for both profiles in the useful range `n ≤ 2^40`. -/
theorem unique_bad_profile_le (hn : n ≤ 2 ^ 40) {A : Fin n → Private.Word}
    (hA : Function.Injective A) (f : JointKey) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬@Uniqueₙ p.params n (paramₙ p A) π f)) ≤
      ((2 : ℝ≥0∞) ^ 28)⁻¹ :=
  @unique_bad_le p.params n (card_position_lt p).le hn _ (paramₙ_injective p hA) f

end profile

end leanSphincs.QuantumGame.Multi.Qrpm
