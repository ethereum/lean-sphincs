module

public import Proof.Qrpm.Multi.StructuralPair

@[expose] public section

/-!
# The joint load certificate of the physical cut

The cut is supported on one joint good event `CutGood` of the common world `(A, T, y, π, f)`:

* `loc`: every user's scalar static loads `Pruning.Good` on its own projection `(A i, T i, y i)`
  with the shared `(π, f)` (`HStatic8`, `SelfLoad16`, local `HwLoad2`);
* `digest`: global rate injection and cap load sixteen of the digest labels of all users
  (`DigestLoad16`), on the reference coordinates;
* `hw`: the eligible load of the structural rows of **all** users (`HwLoad2J`).

The global exclusion sets are `cutH`, `cutK`, `cutK'`: the structural `h` cells, entering rates
and middle rates of all users. On `CutGood`, every request of every user has at most two bases
incident to them (`CutGood.hload`), every user's labels self-alias at most sixteen times
(`CutGood.selfLoad`), and the global weights are at most sixteen (`DigestLoad16`): `CutGood.ready`.

`avg_not_cutGood_le`: with injective public words the event fails for at most

`E_cut = n 2^-148 + hwCost n R + digestCost n`,  `R = n · #Round`,

by the marginals `Pruning.bad_le` (the roots fixed by `y` before averaging `π, f`), the global
structural union `avg_not_hwLoad2J_users_le` and the global digest load
`avg_not_digestLoad16_users_le`. `cutCost_le`: at most `n 2^-148 + n 2^-67 + 2^-144 + 2^-168` for
`n ≤ 2^40`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Model Spec Private QuantumBridge Keccak Paths GraphLabels
open GraphRuntime.Staged.Pruning (Good bad_le)

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (π : Equiv.Perm (X × Z)) (f : JointKey)

/-- The structural `h` cells of all users. -/
noncomputable def cutH : Finset Z :=
  letI := p.params; gHwH (mats p A T) π (keys f).1 (keys f).2 y

/-- The structural entering rates of all users. -/
noncomputable def cutK : Finset X := letI := p.params; gHwK (mats p A T) y

/-- The structural middle rates of all users. -/
noncomputable def cutK' : Finset X :=
  letI := p.params; gHwK' (mats p A T) π (keys f).1 (keys f).2 y

/-- The users' public words as bytes. -/
def cutP : Fin n → Bytes := fun i ↦ (A i).toList

/-- The users' roots, fixed by their round outputs. -/
noncomputable def cutRoot : Fin n → Bytes := fun i ↦ rootBytes p (y i)

/-- **The joint good event of the physical cut.** -/
structure CutGood : Prop where
  /-- Every user's scalar static loads on its own projection. -/
  loc : ∀ i, Good π p (A i) (T i) (y i) f
  /-- Global rate injection and cap load sixteen of all digest labels. -/
  digest : DigestLoad16 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π
  /-- The eligible load of the structural rows of all users. -/
  hw : letI := p.params; HwLoad2J (mats p A T) π (keys f).1 (keys f).2 y

theorem cutP_length (i : Fin n) : (cutP A i).length = N := Vector.length_toList

theorem cutRoot_length (i : Fin n) : (cutRoot p y i).length = N :=
  GraphRuntime.Staged.Pruning.root_length p (y i)

theorem gWord_mats (i : Fin n) : (letI := p.params; gWord (mats p A T) i) = cutP A i :=
  StaticWave.GraphSigner.par_bytes p (A i) (T i)

variable {p A T y π f}

/-- User `i`'s labels self-alias at most sixteen times per request. -/
theorem CutGood.selfLoad (h : CutGood p A T y π f) (i : Fin n) :
    SelfLoad16 (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π :=
  (h.loc i).2.1

/-- **Two incident bases per request** of every user, for the global structural sets. -/
theorem CutGood.hload (h : CutGood p A T y π f) (i : Fin n) (m : Req) :
    ∃ S : Finset Stopped.Base, #S ≤ 2 ∧ ∀ b, Hit (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π
      (cutH p A T y π f) (cutK p A T y) (cutK' p A T y π f) (m, b) → b ∈ S := by
  let _ := p.params
  have e := gWord_mats p A T i
  have := hload_of_hwLoad2J (mats p A T) h.hw i (cutRoot_length p y i) m
  rw [e] at this
  exact this

/-- **The hypotheses of the keyed retirement and the growth**: the global digest load, two
incident bases per request and sixteen self-aliases per user. -/
theorem CutGood.ready (h : CutGood p A T y π f) :
    DigestLoad16 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π ∧
      (∀ i m, ∃ S : Finset Stopped.Base, #S ≤ 2 ∧
        ∀ b, Hit (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π
          (cutH p A T y π f) (cutK p A T y) (cutK' p A T y π f) (m, b) → b ∈ S) ∧
      ∀ i, SelfLoad16 (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π :=
  ⟨h.digest, h.hload, h.selfLoad⟩

/-- **The cost of the joint cut**: `n 2^-148 + hwCost n R + digestCost n`. -/
noncomputable def cutCost (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 148)⁻¹ + hwCost n (Fintype.card (Fin n × @Round p.params)) + digestCost n

variable (p T) in
/-- **The joint load certificate fails** for at most `E_cut` of the common world, with injective
public words. -/
theorem avg_not_cutGood_le :
    avg (fun A : Fin n → Word ↦ avg fun y : Fin n → @Round p.params → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (Function.Injective A ∧ ¬CutGood p A T y π f)) ≤ cutCost p n := by
  let _ := p.params
  have hpt (A : Fin n → Word) (y : Fin n → Round → X) (π : Equiv.Perm (X × Z)) (f : JointKey) :
      flag (Function.Injective A ∧ ¬CutGood p A T y π f) ≤
        ∑ i : Fin n, flag (¬Good π p (A i) (T i) (y i) f) +
          flag (Function.Injective A ∧ ¬HwLoad2J (mats p A T) π (keys f).1 (keys f).2 y) +
          flag (Function.Injective A ∧ ¬DigestLoad16 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π) := by
    refine (flag_mono fun h ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add
      ((flag_or_le _ _).trans (add_le_add (flag_exists_le_sum _) le_rfl)) le_rfl))
    obtain ⟨hA, hc⟩ := h
    by_cases hl : ∀ i, Good π p (A i) (T i) (y i) f
    · by_cases hw : HwLoad2J (mats p A T) π (keys f).1 (keys f).2 y
      · exact Or.inr ⟨hA, fun hd ↦ hc ⟨hl, hd, hw⟩⟩
      · exact Or.inl (Or.inr ⟨hA, hw⟩)
    · exact Or.inl (Or.inl (not_forall.mp hl))
  -- the marginals
  have hloc (A : Fin n → Word) (i : Fin n) : avg (fun y : Fin n → Round → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (¬Good π p (A i) (T i) (y i) f)) ≤ ((2 : ℝ≥0∞) ^ 148)⁻¹ := by
    rw [avg_comm]
    refine le_of_eq_of_le (avg_congr fun π ↦ avg_coord i fun y₀ : Round → X ↦
      avg fun f : JointKey ↦ flag (¬Good π p (A i) (T i) y₀ f)) (bad_le p (A i) (T i))
  -- the global structural union
  have hhw : avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (Function.Injective A ∧ ¬HwLoad2J (mats p A T) π (keys f).1 (keys f).2 y)) ≤
      hwCost n (Fintype.card (Fin n × Round)) := by
    refine le_of_eq_of_le (avg_congr fun A ↦ avg_congr fun y ↦ avg_congr fun π ↦ ?_)
      (avg_not_hwLoad2J_users_le p T)
    rw [avg_keys fun k k' ↦ flag (Function.Injective A ∧ ¬HwLoad2J (mats p A T) π k k' y)]
    exact avg_comm _
  -- the global digest load
  have hdg (A : Fin n → Word) (y : Fin n → Round → X) : avg (fun π : Equiv.Perm (X × Z) ↦
      avg fun f : JointKey ↦ flag (Function.Injective A ∧
        ¬DigestLoad16 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π)) ≤ digestCost n := by
    by_cases hA : Function.Injective A
    · exact (avg_mono fun π ↦ avg_mono fun f ↦ flag_mono fun h ↦ h.2).trans
        (avg_not_digestLoad16_users_le p hA y)
    · exact (avg_le fun π ↦ avg_le fun f ↦ by rw [flag_false fun h ↦ hA h.1]).trans zero_le
  calc _ ≤ avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
        avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
          ∑ i : Fin n, flag (¬Good π p (A i) (T i) (y i) f) +
            flag (Function.Injective A ∧ ¬HwLoad2J (mats p A T) π (keys f).1 (keys f).2 y) +
            flag (Function.Injective A ∧
              ¬DigestLoad16 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π)) :=
        avg_mono fun A ↦ avg_mono fun y ↦ avg_mono fun π ↦ avg_mono fun f ↦ hpt A y π f
    _ = avg (fun A : Fin n → Word ↦ ∑ i : Fin n, avg fun y : Fin n → Round → X ↦
          avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
            flag (¬Good π p (A i) (T i) (y i) f)) +
        avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
          avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
            flag (Function.Injective A ∧ ¬HwLoad2J (mats p A T) π (keys f).1 (keys f).2 y)) +
        avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
          avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ flag (Function.Injective A ∧
            ¬DigestLoad16 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π)) := by
        simp only [avg_add, avg_finset_sum]
    _ ≤ avg (fun _ : Fin n → Word ↦ ∑ _i : Fin n, ((2 : ℝ≥0∞) ^ 148)⁻¹) +
        hwCost n (Fintype.card (Fin n × Round)) +
        avg (fun _ : Fin n → Word ↦ avg fun _ : Fin n → Round → X ↦ digestCost n) := by
        exact add_le_add (add_le_add (avg_mono fun A ↦ sum_le_sum fun i _ ↦ hloc A i) hhw)
          (avg_mono fun A ↦ avg_mono fun y ↦ hdg A y)
    _ = _ := by
        rw [avg_const, avg_const, avg_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          cutCost]

/-- **At most `2^40` users**: `E_cut ≤ n 2^-148 + n 2^-67 + 2^-144 + 2^-168`. -/
theorem cutCost_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    cutCost p n ≤ n * ((2 : ℝ≥0∞) ^ 148)⁻¹ + n * ((2 : ℝ≥0∞) ^ 67)⁻¹ +
      (((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 168)⁻¹) := by
  unfold cutCost
  gcongr
  · exact hwCost_le hn (card_rows_le p n)
  · exact digestCost_le hn

end leanSphincs.QuantumGame.Multi.Qrpm

end
