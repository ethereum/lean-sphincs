module

public import Proof.Qrom.Assembly.Closed

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom

open Spec QuantumBridge StaticWave _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) {D : Type} [Fintype D] [DecidableEq D]
  (enc : Bytes → D) (hinj : Set.InjOn enc {m | m.length ≤ 688})

include hinj in
theorem secure :
    Secure (uniform (HashWorld D)) quantumHashes (hashHonest enc p) p.limit (Curves.Qrom.curve p) :=
  secure_of_ranked p enc hinj (Assembly.Staged.ranked p)

include hinj in
theorem romAt_le {q : ℕ} {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    romAt enc p a ≤ Curves.Qrom.curve p q := by
  have h := (secure p enc hinj).apply_bounded q a ha
  rwa [sampledWin_qrom] at h

theorem romWin_le {q : ℕ} {a : Adversary Ports} (ha : Bounded a q p.limit) :
    romWin p a ≤ Curves.Qrom.curve p q :=
  romAt_le p address (fun _ hx _ hy ↦ address_inj hx hy) ha

include hinj in
theorem romChoiceAt_le {q : ℕ} {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) : Choice.romChoiceAt enc p a ≤ Curves.Qrom.curve p (2*q) := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact romAt_le p enc hinj (Choice.bounded_compile _ _ ha)

theorem romChoiceWin_le {q : ℕ} {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)}
    (ha : Bounded a q p.limit) : Choice.romChoiceWin p a ≤ Curves.Qrom.curve p (2*q) :=
  romChoiceAt_le p address (fun _ hx _ hy ↦ address_inj hx hy) ha

include hinj in
theorem romAt_half {q : ℕ} (hq : q ≤ 2^64) {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    romAt enc p a ≤ 2⁻¹ :=
  (romAt_le p enc hinj ha).trans (Curves.Qrom.curve_le_half p (hq.trans (by decide)))

theorem romWin_half {q : ℕ} (hq : q ≤ 2^64) {a : Adversary Ports} (ha : Bounded a q p.limit) :
    romWin p a ≤ 2⁻¹ :=
  (romWin_le p ha).trans (Curves.Qrom.curve_le_half p (hq.trans (by decide)))

include hinj in
theorem romChoiceAt_half {q : ℕ} (hq : q ≤ 2^64)
    {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)} (ha : Bounded a q p.limit) :
    Choice.romChoiceAt enc p a ≤ 2⁻¹ :=
  (romChoiceAt_le p enc hinj ha).trans (Curves.Qrom.curve_le_half p (by omega))

theorem romChoiceWin_half {q : ℕ} (hq : q ≤ 2^64)
    {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)} (ha : Bounded a q p.limit) :
    Choice.romChoiceWin p a ≤ 2⁻¹ :=
  romChoiceAt_half p address (fun _ hx _ hy ↦ address_inj hx hy) hq ha

include hinj in
theorem secure_standard :
    Secure (uniform (HashWorld D)) quantumHashes (hashHonest enc .standard) 340_000
      (Curves.Qrom.curve .standard) := secure .standard enc hinj

include hinj in
theorem secure_automated :
    Secure (uniform (HashWorld D)) quantumHashes (hashHonest enc .automated) 32_610_000
      (Curves.Qrom.curve .automated) := secure .automated enc hinj

end leanSphincs.QuantumGame.Qrom
