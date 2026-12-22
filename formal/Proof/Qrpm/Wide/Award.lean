module

public import Proof.Qrpm.Parallel.Play
public import Proof.Qrpm.Wide.Backward

@[expose] public section

/-!
# The Book award of a wide adversary

The Book rules of the parallel proof (`Qrpm.rules`) hold for every width at once: the compiled
bank step `CompiledBank N` is proved for each `N` (`compiled_bank`), and a round of `w` slots pays
`increment w = 6 √w`. With the potential `6 √(k r)` of `Cut.wide_backward`, a prepared sector of a
wide adversary with `d` rounds and `W` slots pays the Book row at `q = 1` and width `d W`:

  `wideBookRow p d W = bookRow p (d * W) 1 = 6 √(d W) √(6 (u + price + 2^-168)) + 2^-33`,

instead of `6 q √P …` for `q` rounds of width `P`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

/-- The Book row of a wide adversary with `d` rounds and `W` slots. -/
noncomputable def wideBookRow (p : Profile) (d W : ℕ) : ℝ≥0∞ := bookRow p (d * W) 1

/-- The Book price of a wide adversary. -/
noncomputable def wideBookPrice (p : Profile) (d W : ℕ) : ℝ≥0∞ := wideBookRow p d W ^ 2

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- A round of `w` slots pays `increment w = 6 √w`. -/
theorem increment_eq (w : ℕ) : increment w = 6 * ((w : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) :=
  rfl

theorem wide_rules (hu : SplitUsable π p P T y f t) (W : ℕ) :
    letI := p.params
    Cut.WideBlockRules id (Pruning.oracle p ()) (world p T y f) (Pruning.issue π p P T keepUs)
      (FixedSplit.clearOff Unit π p P y f (DeployTrial.reg π p P T y t))
      (bookR6 π p P T y f t (2^12) id ())
      (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) ())
      (simCompiler π) W 6 6 := by
  let _ := p.params
  refine ⟨paid_payoff π p P T y f _ (), ?_, ?_, ?_, ?_⟩
  · intro o j mo k r s ρ hv
    exact Book.leaf6 π p P T y f t () hu.1.1 hu.2 hu.1.2
      (v := 2^12 + Cut.potential 6 k r) le_self_add (fun q ↦ 6*r + q) o j mo 0 s ρ hv
  · intro A o j l mo q s ρ hv
    change Book.ValidAt π p P T y f t ceiling q j l mo s ρ at hv
    exact ⟨fun b ↦ Book.valid_primAt o hv b,
      Cut.predicted_frame (Short.bad7 π p P T y f t j) j.seen s ρ o⟩
  · intro A w _ i E e j l mo q s ρ hv
    change Book.ValidAt π p P T y f t ceiling (q+6*w) j l mo s ρ at hv
    refine ⟨Book.valid_macro6 () i E e ρ hv, ?_⟩
    obtain ⟨_, _, ⟨_, n, hn, hg⟩, _⟩ := hv.live
    exact compiled_bank (N := w) hu i E e j s ρ n (by omega) hg
  · intro k r
    apply Cut.IssueRule.issueAt_room
    exact issue_rule7 π p P T y f t keepUs () (2^12 + Cut.potential 6 k r) (fun q ↦ 6*r + q)
      hu.1.1 hu.2

/-- Transfer the entry invariant at room `6 W`. -/
theorem start_valid_wide (hu : SplitUsable π p P T y f t) {W : ℕ} (hw : W ≤ 2^151) :
    Book.ValidAt π p P T y f t ceiling (6 * W) (@Journal.start p.params) [] (fun _ ↦ none)
      p.limit (Book.start π p P T y f t ()) := by
  have h := Book.start_valid6 (N := W) (q := 1) () hu.1.1 (by omega)
  rwa [Nat.mul_one] at h

/-- **A prepared sector of a wide adversary** pays the wide Book row once against its actual
subnormalised weight. -/
theorem wide_sector_award (hu : SplitUsable π p P T y f t) {a : Wide.Adversary Rpm} {d W : ℕ}
    (hw : W ≤ 2^151) (ha : Wide.Bounded a d W p.limit) :
    letI := p.params
    Cut.award id (Pruning.oracle p ()) (world p T y f) (Pruning.issue π p P T keepUs)
      (FixedSplit.clearOff Unit π p P y f (DeployTrial.reg π p P T y t))
      (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) ())
      (user π p P T y (Wide.serial W a)) (fun _ ↦ none) (Book.start π p P T y f t ()) ≤
        wideBookPrice p d W * Cut.wt (Book.start π p P T y f t ()) := by
  let _ := p.params
  let pk := (P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten
  refine Cut.wide_award (wide_rules π p P T y f t hu W) ha pk Journal.start
    (fun _ ↦ none) (Book.start π p P T y f t ()) (start_valid_wide π p P T y f t hu hw)
    (e := wideBookRow p d W) ?_
  erw [Cut.Account.shift_bound_zero (A := U)]
  refine (Cut.reserve_mono (Book.start_bank6 () hu.1.1 Journal.start 0 p.limit).le
    le_rfl le_rfl ?_ le_rfl).trans (Book.initial6 p (d * W) 1 _)
  change 2 ^ 12 + Cut.potential 6 d W ≤ 2 ^ 12 + ((1 : ℕ) : ℝ≥0∞) * (6 * _)
  rw [Nat.cast_one, one_mul]
  rfl

/-- The wide Book play at every usable static projection. -/
theorem wide_split_play {a : Wide.Adversary Rpm} {d W : ℕ} (hw : W ≤ 2^151)
    (ha : Wide.Bounded a d W p.limit) : SplitPlay p (Wide.serial W a) (wideBookPrice p d W) :=
  fun π P T y f t hu ↦ wide_sector_award π p P T y f t hu hw ha

end leanSphincs.QuantumGame.Parallel.Qrpm
