module

public import Proof.Qrom.Assembly.PrunedBound
public import Proof.Quantum.StaticWave.VerifiedBudget

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Spec StaticWave Curves QuantumBridge Compare _root_.Quantum
open scoped ENNReal

variable (p : Profile) {q : ℕ}

/-- The remaining game uses only runtime 2 with initially empty databases. -/
noncomputable def afterCut (q : ℕ) (b : Adversary OnlyH) : ℝ≥0∞ :=
  (prunedWin p b ^ (2⁻¹ : ℝ) + scanAmp p q + 2 * q / 2^80 + (2^42)⁻¹)^2

theorem rankedWin_le_afterCut {b : Adversary OnlyH} (hb : Bounded b q p.limit) :
    Graph.rankedWin p b ≤ afterCut p q b :=
  (rankedWin_le_emptyWin p hb).trans
    (pow_le_pow_left' (add_le_add (add_le_add (empty_bound p hb) le_rfl) le_rfl) 2)

theorem reduction_le_afterCut {b : Adversary OnlyH} (hb : Bounded b q p.limit) :
    romReduction p q (Graph.rankedWin p b) ≤ romReduction p q (afterCut p q b) := by
  unfold romReduction
  exact pow_le_pow_left' (add_le_add (root_mono (add_le_add (add_le_add
    (rankedWin_le_afterCut p hb) le_rfl) le_rfl)) le_rfl) 2

theorem romWin_to_pruned {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧ romWin p a ≤ romReduction p q (afterCut p q b) := by
  obtain ⟨b,hb,h⟩ := romWin_to_rankedWin p ha
  exact ⟨b,hb,h.trans (reduction_le_afterCut p hb)⟩

section encoding
variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})
include hinj

theorem romAt_to_pruned {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧ romAt enc p a ≤ romReduction p q (afterCut p q b) := by
  obtain ⟨b,hb,h⟩ := romAt_to_rankedWin p enc hinj ha
  exact ⟨b,hb,h.trans (reduction_le_afterCut p hb)⟩

theorem romChoiceAt_to_pruned {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b (2*q) p.limit ∧ Choice.romChoiceAt enc p a ≤
      romReduction p (2*q) (afterCut p (2*q) b) := by
  obtain ⟨b,hb,h⟩ := romChoiceAt_to_rankedWin p enc hinj ha
  exact ⟨b,hb,h.trans (reduction_le_afterCut p hb)⟩

end encoding

/-- Once a register-event estimate holds in the projected experiment, the prior
window and structural hiding comparisons fit the original scalar ledger. -/
theorem ranked_of_pruned (h : ∀ q ≤ 2^65, ∀ b : Adversary OnlyH, Bounded b q p.limit →
    prunedWin p b ≤ (Curves.Qrom.budget p q).event) : RankedEstimate p := by
  intro q hq b hb
  let l := Curves.Qrom.budget p q
  have hh : 2 * (q : ℝ≥0∞) / 2^80 ≤ l.hidden := by
    change _ ≤ 3 * (q : ℝ≥0∞) / 2^80
    gcongr; norm_num
  refine (rankedWin_le_afterCut p hb).trans (le_trans ?_ le_self_add)
  apply pow_le_pow_left'
  calc
    _ ≤ l.event ^ (2⁻¹ : ℝ) + l.scan + l.hidden + l.reads :=
      add_le_add (add_le_add (add_le_add (root_mono (h q hq b hb)) (scanAmp_le p q)) hh) le_rfl
    _ = l.event ^ (2⁻¹ : ℝ) + l.hidden + l.reads + l.scan := by ac_rfl
    _ ≤ _ := le_self_add

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
