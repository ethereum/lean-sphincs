module

public import Proof.Qrpm.Assembly.SingleLoad
public import Proof.Qrpm.Assembly.LoadRoot

@[expose] public section

/-!
# The single masks at capacity load two

`Unique` asks injective masked capacities over all `|Single| ≤ 2^221` labels, which fails for
`2^-69` of the permutations: that alone is a fixed floor of the scalar proof. Here the condition
is weakened to

* `Enabled A π f`: injective masked rates and **masked-capacity load at most two**. It fails for at
  most `2^-646 + 2^-361` of the permutations and keys (`avg_not_enabled_le`,
  `Load.avg_not_static_le'` at the inputs `(block A l, 0)` with load two);
* `Heavy A π f`: enabled, with a capacity cell of load two. For **every** permutation it holds for
  at most `2^-70` of the keys (`avg_heavy_le`): at distinct masked rates the middle key `k'` adds
  independent uniform masks to the capacities (`Load.avg_not_capLoad_le'` with load one).
* `capLoad A π f`: two on heavy keys, one otherwise; it bounds the load of every capacity cell of
  an enabled key (`card_capZ_le`).

A hidden capacity cell therefore costs `capLoad · 2^-160`, which is `2^-160` but on `2^-70` of the
keys: its average is `wtU = (1 + 2^-70) 2^-160` for every permutation (`Mass.SourcesW`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

section cells

variable [Params] (A : PublicParameter) (π : Equiv.Perm (X × Z)) (f : JointKey)

/-- **The enabling condition**: injective masked rates and masked-capacity load at most two. -/
def Enabled : Prop :=
  Function.Injective ((masks A π).rateX f) ∧ CapLoad 2 ((masks A π).capZ f)

/-- An enabled key with two labels at one masked capacity. -/
def Heavy : Prop :=
  Enabled A π f ∧ ¬Function.Injective ((masks A π).capZ f)

/-- The load bound of the masked capacities: two on heavy keys, one otherwise. -/
noncomputable def capLoad : ℕ :=
  if Heavy A π f then 2 else 1

theorem one_le_capLoad : 1 ≤ capLoad A π f := by
  unfold capLoad
  split <;> omega

theorem capLoad_cast : (capLoad A π f : ℝ≥0∞) = 1 + flag (Heavy A π f) := by
  unfold capLoad
  by_cases h : Heavy A π f
  · rw [flag_true h]
    simp only [h, ↓reduceIte]
    norm_num
  · rw [flag_false h]
    simp only [h, ↓reduceIte, Nat.cast_one, add_zero]

variable {A π f}

/-- **On an enabled key every capacity cell has at most `capLoad` labels.** -/
theorem card_capZ_le (h : Enabled A π f) (z : Z) :
    (Finset.univ.filter fun l ↦ (masks A π).capZ f l = z).card ≤ capLoad A π f := by
  unfold capLoad
  by_cases hH : Heavy A π f
  · simp only [hH, ↓reduceIte]
    exact h.2 z
  · simp only [hH, ↓reduceIte]
    have hi : Function.Injective ((masks A π).capZ f) :=
      Classical.byContradiction fun hn ↦ hH ⟨h, hn⟩
    exact Mass.card_filter_le_one_of_injective hi z

variable (A)

/-- The entering state of a label before the entering key: its block at zero capacity. -/
noncomputable def input (l : Single) : X × Z := (block A l, 0)

theorem input_injective : Function.Injective (input A) :=
  fun _ _ h ↦ block_injective A (congrArg Prod.fst h)

variable {A}

theorem rateX_keys (k k' : X → Z) :
    (masks A π).rateX (keys.symm (k, k')) = fun l ↦ rateOut k π (input A l) := by
  have hk : keys (keys.symm (k, k')) = (k, k') := keys.apply_symm_apply _
  funext l
  simp only [masks, hk, rateOut, input, zero_add]

theorem capZ_keys (k k' : X → Z) :
    (masks A π).capZ (keys.symm (k, k')) = fun l ↦ capCell k k' π (input A l) := by
  have hk : keys (keys.symm (k, k')) = (k, k') := keys.apply_symm_apply _
  funext l
  simp only [masks, hk, capCell, rateOut, gcap, input, zero_add]

/-- **The static condition at the inputs is `Enabled`.** -/
theorem enabled_of_static {k k' : X → Z} (hs : Static 2 k k' π (input A)) :
    Enabled A π (keys.symm (k, k')) := by
  refine ⟨?_, ?_⟩
  · rw [rateX_keys]
    exact hs.1
  · rw [capZ_keys]
    exact hs.2

omit [Params] in
/-- Load one is injectivity. -/
theorem injective_of_capLoad_one {L C : Type} [Fintype L] [DecidableEq C] {c : L → C}
    (h : CapLoad 1 c) : Function.Injective c := by
  intro a b hab
  exact Finset.card_le_one.mp (h (c a)) a (by simp) b (by simp [hab])

end cells

section bounds

/-- **The averaged single-source weight** `u' = (1 + 2^-70) 2^-160` of a hidden cell: `2^-160`,
twice that on the heavy keys (`avg_heavy_le`). -/
noncomputable def wtU : ℝ≥0∞ := (1 + ((2 : ℝ≥0∞) ^ 70)⁻¹) * ((2 : ℝ≥0∞) ^ 160)⁻¹

theorem le_wtU : ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ wtU :=
  le_mul_of_one_le_left zero_le le_self_add

variable (p : Profile)

/-- **The single masks are enabled** for all but `2^-646 + 2^-361` of the permutations and keys,
for every public parameter. -/
theorem avg_not_enabled_le (A : @PublicParameter p.params) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
      flag (¬@Enabled p.params A π f)) ≤ ((2 : ℝ≥0∞) ^ 646)⁻¹ + ((2 : ℝ≥0∞) ^ 361)⁻¹ := by
  let _ := p.params
  have hS : (Fintype.card Single : ℝ≥0∞) ≤ 2 ^ 221 := card_single p
  have hSn : Fintype.card Single ≤ 2 ^ 221 := by exact_mod_cast hS
  rw [avg_comm]
  have he (f : JointKey) : avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Enabled A π f)) =
      (fun k k' ↦ avg fun π : Equiv.Perm (X × Z) ↦
        flag (¬Enabled A π (keys.symm (k, k')))) (keys f).1 (keys f).2 := by
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  refine ((avg_congr he).trans (Paths.avg_keys fun k k' ↦ avg fun π : Equiv.Perm (X × Z) ↦
    flag (¬Enabled A π (keys.symm (k, k'))))).trans_le (avg_le fun k ↦ ?_)
  rw [avg_comm]
  have h1 := avg_not_static_le' (input A) (input_injective A) k 2
  rw [card_rate, card_capacity] at h1
  have hch : ((Fintype.card Single).choose (2 + 1) : ℝ≥0∞) ≤ (2 ^ 221 : ℝ≥0∞) ^ 3 := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hSn 3)
  refine (avg_mono fun π ↦ avg_mono fun k' ↦ flag_mono fun hE hs ↦
    hE (enabled_of_static hs)).trans (h1.trans ?_)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc (Fintype.card Single : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        ((Fintype.card Single).choose (2 + 1) : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 512) ^ 2)⁻¹
      ≤ (2 ^ 221) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ + (2 ^ 221) ^ 3 * (((2 : ℝ≥0∞) ^ 512) ^ 2)⁻¹ := by
        gcongr
    _ = ((2 : ℝ≥0∞) ^ 646)⁻¹ + ((2 : ℝ≥0∞) ^ 361)⁻¹ := by
        rw [← pow_mul, ← pow_mul, ← pow_mul,
          show (2 : ℝ≥0∞) ^ (221 * 2) * (2 ^ 1088)⁻¹ = (2 ^ 646)⁻¹ from two_pow_mul_inv 442 646,
          show (2 : ℝ≥0∞) ^ (221 * 3) * (2 ^ (512 * 2))⁻¹ = (2 ^ 361)⁻¹ from
            two_pow_mul_inv 663 361]

/-- `avg_not_enabled_le`, rounded: `2^-646 + 2^-361 ≤ 2^-360`. -/
theorem avg_not_enabled_le' (A : @PublicParameter p.params) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
      flag (¬@Enabled p.params A π f)) ≤ ((2 : ℝ≥0∞) ^ 360)⁻¹ := by
  refine (avg_not_enabled_le p A).trans ?_
  calc _ ≤ ((2 : ℝ≥0∞) ^ (360 + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (360 + 1))⁻¹ :=
        add_le_add (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))) le_rfl
    _ = _ := by
        rw [← two_mul]
        have e := two_pow_mul_inv 1 360
        rwa [pow_one, add_comm] at e

/-- **Heavy keys are rare for every permutation**: at most `2^-70` of the keys. On a key with
distinct masked rates the middle key `k'` masks the capacities independently and uniformly. -/
theorem avg_heavy_le (A : @PublicParameter p.params) (π : Equiv.Perm (X × Z)) :
    avg (fun f : JointKey ↦ flag (@Heavy p.params A π f)) ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
  let _ := p.params
  have hS : (Fintype.card Single : ℝ≥0∞) ≤ 2 ^ 221 := card_single p
  have hSn : Fintype.card Single ≤ 2 ^ 221 := by exact_mod_cast hS
  have he (f : JointKey) : flag (Heavy A π f) =
      (fun k k' ↦ flag (Heavy A π (keys.symm (k, k')))) (keys f).1 (keys f).2 := by
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  refine ((avg_congr he).trans (Paths.avg_keys fun k k' ↦
    flag (Heavy A π (keys.symm (k, k'))))).trans_le (avg_le fun k ↦ ?_)
  by_cases hR : RateInj k π (input A)
  · have h1 := avg_not_capLoad_le' (input A) hR 1
    rw [card_capacity] at h1
    have hch : ((Fintype.card Single).choose (1 + 1) : ℝ≥0∞) ≤ (2 ^ 221 : ℝ≥0∞) ^ 2 := by
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hSn 2)
    refine (avg_mono fun k' ↦ flag_mono fun hH hl ↦ hH.2 ?_).trans (h1.trans ?_)
    · simp only [Nat.cast_pow, Nat.cast_ofNat, pow_one]
      calc ((Fintype.card Single).choose (1 + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹
          ≤ (2 ^ 221) ^ 2 * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by gcongr
        _ = ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
          rw [← pow_mul, show (2 : ℝ≥0∞) ^ (221 * 2) * (2 ^ 512)⁻¹ = (2 ^ 70)⁻¹ from
            two_pow_mul_inv 442 70]
    · rw [capZ_keys]
      exact injective_of_capLoad_one hl
  · refine (avg_le fun k' ↦ ?_).trans zero_le
    rw [flag_false fun hH ↦ hR (by
      have h := hH.1.1
      rw [rateX_keys] at h
      exact h)]

end bounds

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

end
