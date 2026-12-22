module

public import Proof.Qrpm.Multi.Issue
public import Proof.Qrpm.Multi.Policy
public import Proof.Quantum.Multi.Within

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths GraphRuntime.Staged Spec Private QuantumBridge
open scoped ENNReal

/-- The two budget policies apply to the same joint machine, at every verifier coefficient. In
particular no averaging or guessing of a target user intervenes between the physical scan and the
forecast. -/
theorem issues_of_usable {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (us : Req → Mark M) (m₀ : Fin n → M) {π : Equiv.Perm (X × Z)} {p : Profile}
    {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X}
    {f : JointKey} {t : _root_.Quantum.SpongeKeys X Z} (hA : Function.Injective A)
    (hn : n ≤ 2^40) (hu : UsableAll π p A T y f t) :
    Issues us m₀ π p A (worldOf p T y f) t := by
  let _ := p.params
  let w := worldOf p T y f
  have h : UsableAll π p A (table w) (ys w) (fs w) t := by
    simp only [w, worldOf, table_assign, ys_assign, fs_assign]
    exact hu
  exact ⟨fun c ↦ request_ruleₙ_pool π p 1 A w t us m₀ c h hA hn,
    fun c ↦ request_ruleₙ_sep π p 1 A w t us m₀ c h hA hn⟩

/-- **Direct permutation access with rounds of any width** at the tighter adaptive forecast price,
for an adversary with at most `d` rounds, `W` slots, `B ≤ n 2^27` signing requests overall and
`p.limit` for the forged user on every path. -/
theorem secure_forecast (p : Profile) {n B d W : ℕ} (ht : B ≤ n * 2^27)
    {a : Wide.Adversary n Parallel.Rpm} (ha : Wide.Bounded a d W B p.limit) :
    wideRpmWin p a ≤ min 1 (wamendedRaw p n B d W (forecastPrice p n B)) :=
  public_forecast p ⟨ha, ht⟩ fun h₀ hn hw b hb ↦ by
    let us : Req → Mark Unit := fun _ _ _ u _ ↦ u
    let m₀ : Fin n → Unit := fun _ ↦ ()
    refine monitored_of_split p us m₀ hb (split_of_pays p us m₀ (Wide.serial W b) ?_)
    intro T A y π f hA _ t hu he
    exact pays_of_issues us m₀ hb hA h₀ hn hw hu he (issues_of_usable us m₀ hA hn hu)

/-- **Direct strong unforgeability with rounds of any width** for a total signing cap at most
`n * p.limit`, at the public certified price. -/
theorem secure (p : Profile) {n B d W : ℕ} (ht : B ≤ n * p.limit)
    {a : Wide.Adversary n Parallel.Rpm} (ha : Wide.Bounded a d W B p.limit) :
    wideRpmWin p a ≤ wcurve p n B d W := by
  have h := secure_forecast p (ht.trans (Nat.mul_le_mul_left n (limit_le_room p))) ha
  have hw : wamendedRaw p n B d W (forecastPrice p n B) =
      wrawAt p n B d W (forecastPrice p n B) := by
    simp only [wamendedRaw, wrawAt, extraFee, ite_eq_left ht, add_zero]
  rw [hw] at h
  exact h.trans (wforecast_le_wcurve p n B d W)

end leanSphincs.QuantumGame.Multi.Qrpm
