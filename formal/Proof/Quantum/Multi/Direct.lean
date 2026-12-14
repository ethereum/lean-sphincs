module

public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Parallel.DirectToChoice

@[expose] public section

/-!
# Multi-user direct layers as coherently chosen slots

`Parallel.toChoice e` replaces each direct layer with classical port vector `b` by one
coherent-choice layer through the slotwise basis injection into the summands of
`e : C ≃ R false ⊕ R true` (`Proof.Quantum.Parallel.DirectToChoice`). Lifted to the tagged game,
it keeps every tagged signing request and every local instrument: the compiled adversary
`directToChoice e a` has the same fixed-world law of forgery and tagged log
(`lawOf_directToChoice`), the same depth and the same total and per-user signing caps
(`bounded_directToChoice`) and the same sampled winning mass (`sampledWin_directToChoice`).
Hence a coherent-choice bound holds for direct layers with the same `(n, P, B, s)` and the same
curve (`secure_of_choice`), at every width including `P = 0`, and for every number of users.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

variable {Ω : Type} {R : Bool → QReg} {C : QReg} {n P : ℕ}

/-- The coherent-choice adversary that makes each direct layer as one coherent layer. -/
noncomputable def directToChoice (e : C ≃ R false ⊕ R true) (a : Adversary n P R) :
    Adversary n P (Parallel.choiceFam C) :=
  compile (Parallel.toChoice e) a

/-- **Fixed-world law**: forgery, selected user and chronological tagged signing log. -/
theorem lawOf_directToChoice (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R)
    (h : Honest n) (a : Adversary n P R) :
    lawOf (Parallel.oracle P (Choice.choiceAct e A)) h (directToChoice e a) =
      lawOf (Parallel.oracle P A) h a := by
  rw [directToChoice, lawOf_compile, Parallel.oracle_toChoice]

theorem winOf_directToChoice (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R)
    (h : Honest n) (a : Adversary n P R) :
    winOf (Parallel.oracle P (Choice.choiceAct e A)) h (directToChoice e a) =
      winOf (Parallel.oracle P A) h a := by
  rw [winOf, winOf, lawOf_directToChoice]

/-- One coherent layer per direct layer; the total and per-user signing requests are unchanged. -/
theorem bounded_directToChoice (e : C ≃ R false ⊕ R true) {a : Adversary n P R} {q B s : ℕ}
    (ha : Bounded a q B s) : Bounded (directToChoice e a) q B s := by
  have hb := bounded_compile (Parallel.toChoice e) ha
  rwa [one_mul] at hb

/-- The same equality after sampling the actions and the honest vector. -/
theorem sampledWin_directToChoice (e : C ≃ R false ⊕ R true) (μ : Distribution Ω)
    (A : Ω → QuantumGame.Action R) (h : Ω → Honest n) (a : Adversary n P R) :
    sampledWin μ (fun w ↦ Parallel.oracle P (Choice.choiceAct e (A w))) h
        (directToChoice e a) =
      sampledWin μ (fun w ↦ Parallel.oracle P (A w)) h a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_directToChoice e (A w) (h w) a)

/-- **Direct from coherent choice.** A multi-user bound for coherently chosen slots holds for
every classical port vector, with the same users, width, depth, total and per-user signing caps
and bound. -/
theorem secure_of_choice (e : C ≃ R false ⊕ R true) {μ : Distribution Ω}
    {A : Ω → QuantumGame.Action R} {h : Ω → Honest n} {B s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure n P (Parallel.choiceFam C) μ
      (fun w ↦ Parallel.oracle P (Choice.choiceAct e (A w))) h B s bound) :
    Secure n P R μ (fun w ↦ Parallel.oracle P (A w)) h B s bound :=
  Secure.of_bounded fun q a ha ↦ (sampledWin_directToChoice e μ A h a).symm.trans_le
    (hs.apply_bounded q (directToChoice e a) (bounded_directToChoice e ha))

end leanSphincs.QuantumGame.Multi
