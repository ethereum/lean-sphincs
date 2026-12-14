module

public import Proof.Qrom.Multi.BookRequest

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open Private QuantumBridge Spec _root_.Quantum _root_.Quantum.Qrom
open scoped ENNReal

namespace Shared

variable (p : Profile) {n P q B : ℕ} {A : Fin n → Word}

/-- At every joint assignment, split the single physical trial sector once and use the
better of the two forecasts on its committed part. -/
theorem pruned_bound (hA : Function.Injective A) {b : Adversary n P Qrom.OnlyH}
    (hb : Bounded b q (min B (n * p.limit)) p.limit) :
    prunedWin p A (serial P (regroup b)) ≤
      eventAmp P q (forecastPrice p n B) ^ 2 + n * Parallel.commitment p :=
  pruned_of_request p hA (fun _ _ hc ↦ bookRequest hA hc) hb

end Shared

variable {D : Type} [Fintype D] [DecidableEq D]
    (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842}) (p : Profile)
    {n B P q : ℕ}
include hi

/-- Arbitrary finite address encodings and coherent per-slot choice. -/
theorem choice_forecast (_hn : 0 < n) {a : Adversary n P (Parallel.choiceReg D)}
    (ha : Bounded a q B p.limit) :
    romChoiceAt enc p a ≤ min 1 (rawAt p n B P q (forecastPrice p n B)) := by
  refine choice_of_ranked p enc hi ?_ ha
  intro A hA b hb
  exact (Shared.ranked_pruned p hA hb).trans
    (add_le_add (add_le_add (Compare.root_mono (Shared.pruned_bound p hA hb)) le_rfl) le_rfl)

/-- A classical direction vector embeds into the coherent register in one layer. -/
theorem direct_forecast (hn : 0 < n) {a : Adversary n P (romReg D)} (ha : Bounded a q B p.limit) :
    romAt enc p a ≤ min 1 (rawAt p n B P q (forecastPrice p n B)) :=
  (sampledWin_directToChoice (Choice.romSplit D) (uniform (HashWorld n D))
    (fun w ↦ romAct w.1.1 w.1.2) (hashHonest enc p) a).symm.trans_le
    (choice_forecast enc hi p hn (bounded_directToChoice (Choice.romSplit D) ha))

theorem choice_secure (hn : 0 < n) (B P : ℕ) :
    Secure n P (Parallel.choiceReg D) (uniform (HashWorld n D)) (choiceHashes P)
      (hashHonest enc p) B p.limit (curve p n B P) :=
  Secure.of_bounded fun q _ ha ↦ (choice_forecast enc hi p hn ha).trans (forecast_le_curve p n B P q)

theorem direct_secure (hn : 0 < n) (B P : ℕ) :
    Secure n P (romReg D) (uniform (HashWorld n D)) (hashes P) (hashHonest enc p) B p.limit
      (curve p n B P) :=
  secure_of_choiceHashes enc p (choice_secure enc hi p hn B P)

end leanSphincs.QuantumGame.Multi
