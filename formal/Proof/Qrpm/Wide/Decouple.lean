module

public import Proof.Qrpm.Parallel.Private
public import Proof.Quantum.Wide.Basic
public import Proof.Quantum.Wide.Compare
public import Proof.Qrpm.Parallel.Ledger

@[expose] public section

/-!
# Both P1 hops against a wide adversary

The hops of `Parallel.Qrpm.decouple` for rounds of any width. A round of `w` slots is one basis
tuple of `reg w Ports`; its action changes only if one of its lanes does, so its density is
`w * δ` (`support_round`). With `d` rounds and `W` slots in all, the charged comparison
(`Compare.compare_games_charged`) costs `√(d · 4 W δ) = 2 √(d W δ)`, which is the layer term
`2 q √(P δ)` of `cost` at `q = 1` and `P = d W` (`compare_histories_wide`). Each hop therefore costs
`cost (d * W) 1 s δ + √β`, both hops `loss (d * W) 1 s ≤ (8 √(d W) + 2^34) / 2^128`.

After both hops the wide adversary is serialized: at fixed unitaries the private game of `a` is the
scalar private game of `Wide.serial W a`, since `a` has at most `W` slots on every path
(`wide_privateWin_eq`).
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumBridge QuantumGame.Qrpm StaticWave _root_.Quantum IPFunctor
open scoped ENNReal

/-- A wide adversary has at most `d` direct calls and `s` signing requests. -/
theorem Wide.bounded_rounds {I : Type} {R : I → QReg} {a : Wide.Adversary R} {d W s : ℕ}
    (ha : Wide.Bounded a d W s) : QuantumGame.Bounded a d s :=
  fun pk ↦ ⟨(ha pk).1, (ha pk).2.2⟩

theorem Wide.onDirect_slots {I : Type} :
    Compare.onDirect (fun x : Wide.Port I ↦ x.1) = Wide.slots :=
  funext fun i ↦ by cases i <;> rfl

/-- The charge of the slots, as a charge on the direct ports. -/
theorem Wide.slots_charged {I : Type} {R : I → QReg} {a : Wide.Adversary R} {d W s : ℕ}
    (ha : Wide.Bounded a d W s) (pk : PK) :
    IFreeM.IsChargeBound (a pk) (charge (Compare.onDirect fun x : Wide.Port I ↦ x.1)) W := by
  rw [Wide.onDirect_slots]
  exact (ha pk).2.1

/-! ## The comparison of one round -/

variable {Θ : Type} [Fintype Θ] [Nonempty Θ]

omit [Nonempty Θ] in
/-- A lane density `δ` of the basis answers bounds the density of every basis tuple of a round of
`w` slots by `w * δ`. -/
theorem support_round (π : Permutation) (τ : Θ → Permutation) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    ∀ (x : Wide.Port Bool) v,
      avg (fun θ ↦ flag (Wide.act (rpmAction π) x v ≠ Wide.act (rpmAction (τ θ)) x v)) ≤
        (x.1 : ℝ≥0∞) * δ :=
  fun x v ↦ support_layer (P := x.1) π τ hc x.2 v

/-- The charged layer term is the layer term of `cost` at one layer of width `d W`. -/
theorem charged_term (d W : ℕ) (δ : ℝ≥0∞) :
    ((d : ℝ≥0∞) * (4 * ((W : ℝ≥0∞) * δ))) ^ (2⁻¹ : ℝ) =
      2 * ((1 : ℕ) : ℝ≥0∞) * (((d * W : ℕ) : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) := by
  have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, Stopped.Grades.rpow_inv_two_sq]
  rw [show (d : ℝ≥0∞) * (4 * ((W : ℝ≥0∞) * δ)) = 4 * (((d * W : ℕ) : ℝ≥0∞) * δ) by
      push_cast; ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4, Nat.cast_one, mul_one]

theorem compare_histories_wide (π : Permutation) (τ : Θ → Permutation)
    (g : Permutation → Honest) (c : Histories π g)
    {a : Wide.Adversary Ports} {d W s : ℕ} (ha : Wide.Bounded a d W s) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    avg (fun θ ↦ win (Wide.act (rpmAction (τ θ))) (g (τ θ)) a) ^ (2⁻¹ : ℝ) ≤
      win (Wide.act (rpmAction π)) (g π) a ^ (2⁻¹ : ℝ) + cost (d * W) 1 s δ := by
  classical
  let bad (θ : Θ) := ¬ Preserves π (τ θ) c.key
  have hk : avg (fun θ ↦ flag (bad θ)) ≤ 2^30 * δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using prob_history π τ hc c.key_length
      (P := bad) (fun _ h hn ↦ hn h)
  have hs (m : Req) : avg (fun θ ↦ flag (¬bad θ ∧ (g π).sign m ≠ (g (τ θ)).sign m)) ≤
      2^35 * δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using prob_history π τ hc (c.sign_length m)
      (P := fun θ ↦ ¬bad θ ∧ (g π).sign m ≠ (g (τ θ)).sign m)
      (fun θ h hn ↦ hn.2 (c.signed m (τ θ) (not_not.mp hn.1) h))
  have hv (f : F) : avg (fun θ ↦ flag (¬bad θ ∧ (g π).verify f ≠ (g (τ θ)).verify f)) ≤
      920 * δ := by
    simpa only [Nat.cast_ofNat] using prob_history π τ hc (c.verify_length f)
      (P := fun θ ↦ ¬bad θ ∧ (g π).verify f ≠ (g (τ θ)).verify f)
      (fun θ h hn ↦ hn.2 (c.checked f (τ θ) (not_not.mp hn.1) h))
  have h := compare_games_charged (Wide.act (rpmAction π))
    (fun θ ↦ Wide.act (rpmAction (τ θ))) (g π) (g ∘ τ) (Wide.bounded_rounds ha)
    (fun x : Wide.Port Bool ↦ x.1) (Wide.slots_charged ha) (support_round π τ hc) bad hk
    (fun θ h ↦ c.pk (τ θ) (not_not.mp h)) hs hv
  rw [charged_term] at h
  simpa only [cost, add_assoc, Function.comp_apply] using h

/-! ## The exact coupling -/

variable {J A B : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

theorem reprogram_wide (e : KeccakState ≃ A × B)
    (u : Seed → (J → KeccakState) → J → KeccakState)
    (f : Seed → Permutation → Honest) (g : (J → A) → Permutation → Honest)
    {a : Wide.Adversary Ports} {d W s : ℕ} (ha : Wide.Bounded a d W s) {β δ : ℝ≥0∞}
    (unique : ∀ k, UniqueFit (u k))
    (agree : ∀ k v π, Fits (u k v) v π → f k π = g (project e v) π)
    (collision : ∀ k, avg (fun v ↦ flag (¬Good (u k v) v)) ≤ β)
    (support : ∀ r π t,
      avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (swapAt e u r π θ) t)) ≤ δ)
    (hist : ∀ r π, Histories π (g r)) :
    (avg fun k ↦ avg fun π ↦ win (Wide.act (rpmAction π)) (f k π) a) ^ (2⁻¹ : ℝ) ≤
    (avg fun r ↦ avg fun π ↦ win (Wide.act (rpmAction π)) (g r π) a) ^ (2⁻¹ : ℝ) +
      cost (d * W) 1 s δ + β ^ (2⁻¹ : ℝ) := by
  let Wn (r : J → A) (π : Permutation) := win (Wide.act (rpmAction π)) (g r π) a
  have hsw (k : Seed) : (avg fun π ↦ win (Wide.act (rpmAction π)) (f k π) a) ≤
      (avg fun v ↦ avg fun π ↦ Wn (project e v) (force (u k v) v π)) + β := by
    refine le_trans (avg_switch (u k) (unique k) _ (fun v ↦ Wn (project e v))
      (fun π ↦ win_le_one ..) (fun v π ↦ win_le_one ..) ?_) (add_le_add le_rfl (collision k))
    intro v π _ hv
    rw [agree k v π hv]
  have h := avg_mono hsw
  rw [avg_add, avg_const (T := Seed) β, avg_expose e] at h
  refine (root_add h).trans (add_le_add ?_ le_rfl)
  refine avg_shift _ _ _ fun r ↦ avg_shift _ _ _ fun π ↦ ?_
  have he (θ : Seed × (J → B)) : project e (reassemble e r θ.2) = r := by
    funext j; simp [project, reassemble]
  let τ := swapAt e u r π
  change avg (fun θ : Seed × (J → B) ↦ Wn (project e (reassemble e r θ.2)) (τ θ)) ^ (2⁻¹ : ℝ) ≤ _
  simp only [he]
  exact compare_histories_wide π τ (g r) (hist r π) ha (support r π)

/-! ## Both hops -/

/-- The real game of a wide adversary, averaged over the original permutation and then the seed. -/
noncomputable def wideOriginalWin (p : Profile) (a : Wide.Adversary Ports) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (Wide.act (rpmAction σ)) (rpmHonest p s σ) a

noncomputable def wideMiddleWin (p : Profile) (a : Wide.Adversary Ports) : ℝ≥0∞ :=
  avg fun w ↦ avg fun T ↦ avg fun k ↦ avg fun π ↦
    win (Wide.act (rpmAction π)) (middle p (publicH π) w k T) a

noncomputable def widePrivateWin (p : Profile) (a : Wide.Adversary Ports) : ℝ≥0∞ :=
  avg fun w ↦ avg fun T ↦ avg fun R ↦ avg fun π ↦
    win (Wide.act (rpmAction π)) (detached p (publicH π) w T R) a

theorem wide_sampledWin_eq (p : Profile) (a : Wide.Adversary Ports) :
    QuantumGame.sampledWin (uniform PermWorld) (fun w ↦ Wide.oracle (rpmAction w.1)) (permHonest p) a =
      wideOriginalWin p a := by
  rw [sampledWin_uniform, avg_prod]
  simp only [permHonest, schemeAt_eq, wideOriginalWin, win, Wide.oracle]

theorem wideMiddleWin_eq (p : Profile) (a : Wide.Adversary Ports) :
    wideMiddleWin p a = avg fun r ↦ avg fun π ↦ win (Wide.act (rpmAction π)) (extracted p r π) a := by
  refine Eq.symm ((avg_material (fun w k T ↦ avg fun π ↦
    win (Wide.act (rpmAction π)) (middle p (publicH π) w k T) a)).trans ?_)
  exact avg_congr fun w ↦ avg_comm _

variable (p : Profile) {d W s : ℕ} {a : Wide.Adversary Ports}

theorem wide_shake (ha : Wide.Bounded a d W s) :
    wideOriginalWin p a ^ (2⁻¹ : ℝ) ≤ wideMiddleWin p a ^ (2⁻¹ : ℝ) + cost (d * W) 1 s shakeHit +
      shakeBad ^ (2⁻¹ : ℝ) := by
  rw [wideOriginalWin, avg_comm, wideMiddleWin_eq]
  exact reprogram_wide rateEquiv (shakeSource p) (rpmHonest p) (extracted p) ha
    (β := shakeBad) (δ := shakeHit) (shake_unique p) (shake_agree p) (shake_collision p)
    (shake_support p) (fun r ↦ histories p (keyP (r none)) (keyK (r none)) (streams r) none)

theorem wide_prf (ha : Wide.Bounded a d W s) :
    wideMiddleWin p a ^ (2⁻¹ : ℝ) ≤ widePrivateWin p a ^ (2⁻¹ : ℝ) +
      (cost (d * W) 1 s prfHit + prfBad ^ (2⁻¹ : ℝ)) := by
  refine avg_shift _ _ _ fun w ↦ avg_shift _ _ _ fun T ↦ ?_
  rw [← add_assoc]
  exact reprogram_wide headEquiv (prfSource w) (fun k π ↦ middle p (publicH π) w k T)
    (fun R π ↦ detached p (publicH π) w T R) ha (β := prfBad) (δ := prfHit)
    (prf_unique w) (prf_agree p w T) (prf_collision w) (prf_support w)
    (fun R ↦ histories p w zeros T (some R))

/-- **Both hops.** The public wide game at the original permutation, against the detached private
game with the same wide adversary. -/
theorem wide_decouple (ha : Wide.Bounded a d W s) :
    QuantumGame.sampledWin (uniform PermWorld) (fun w ↦ Wide.oracle (rpmAction w.1)) (permHonest p) a ^
        (2⁻¹ : ℝ) ≤ widePrivateWin p a ^ (2⁻¹ : ℝ) + loss (d * W) 1 s := by
  rw [wide_sampledWin_eq, loss, ← add_assoc, ← add_assoc]
  exact (wide_shake p ha).trans (add_le_add (add_le_add (wide_prf p ha) le_rfl) le_rfl)

/-! ## The private game at the serial expansion -/

/-- At fixed unitaries the wide private game is the scalar private game of the serial expansion. -/
theorem wide_privateWin_eq (ha : Wide.Bounded a d W s) :
    widePrivateWin p a = QuantumGame.Qrpm.privateWin p (Wide.serial W a) := by
  simp only [widePrivateWin, QuantumGame.Qrpm.privateWin,
    Wide.win_serial W _ _ fun pk ↦ (ha pk).2.1]

theorem wide_bounded_forget {R' : Bool → QReg} {a : Wide.Adversary R'} (ha : Wide.Bounded a d W s) :
    Wide.Bounded (Surrogates.forget p a) d W s :=
  fun _ ↦ ha _

/-- **P1 for a wide adversary.** The public wide game is bounded in square-root win by the static
frozen game of `Wide.serial W (Surrogates.forget p a)` and the explicit loss of both hops. -/
theorem wide_sampledWin_root_le (ha : Wide.Bounded a d W p.limit) :
    QuantumGame.sampledWin (uniform PermWorld) (fun w ↦ Wide.oracle (rpmAction w.1)) (permHonest p) a ^
        (2⁻¹ : ℝ) ≤
      frozenRest p (Wide.serial W (Surrogates.forget p a)) ^ (2⁻¹ : ℝ) +
        comparisonRow (d * W) 1 := by
  refine (wide_decouple p ha).trans (add_le_add (root_mono ?_) ((loss_le p (d * W) 1).trans_eq ?_))
  · rw [wide_privateWin_eq p ha, frozenRest]
    exact Load.private_le_frozenWin p (Wide.serial W a)
  · rw [comparisonRow, Nat.cast_one, mul_one]

/-- The serial witness of a wide adversary. -/
theorem wide_sampledWin_to_frozenWin (ha : Wide.Bounded a d W p.limit) :
    ∃ b : Wide.Adversary Ports, Wide.Bounded b d W p.limit ∧
      QuantumGame.sampledWin (uniform PermWorld) (fun w ↦ Wide.oracle (rpmAction w.1)) (permHonest p) a ≤
        (frozenRest p (Wide.serial W b) ^ (2⁻¹ : ℝ) + comparisonRow (d * W) 1) ^ 2 :=
  ⟨_, wide_bounded_forget p ha, Curves.le_sq_of_root_le (wide_sampledWin_root_le p ha)⟩

end leanSphincs.QuantumGame.Parallel.Qrpm
