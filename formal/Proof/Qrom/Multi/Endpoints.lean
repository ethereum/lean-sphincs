module

public import Proof.Qrom.Multi.RankedAt
public import Proof.Qrom.Multi.Decouple
public import Proof.Qrom.Multi.Transport
public import Proof.Qrom.Multi.Ledger

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open Private QuantumBridge Spec QuantumGame.Qrom _root_.Quantum _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) {n P q B : ℕ}

namespace Shared

noncomputable abbrev scalar (H : Digests) := unitaryOracle (hAct H)

/-- Regroup the address/response wires, serialize them and then reveal all surrogate strings.
Neither of the wire changes acts on signing ports. -/
theorem private_ranked {A : Fin n → Word} (hA : Function.Injective A)
    (b : Adversary n P OnlyH) :
    privateAt p A b ≤ Ranked.rankedWin p hA scalar (serial P (regroup (Ranked.forgetₙ p b))) +
      n * Parallel.truncation p := by
  have he : privateAt p A b = Ranked.privateWin p A scalar (serial P (regroup b)) := by
    unfold Ranked.privateWin scalar
    simp only [winOf_serial_regroup]
    rfl
  rw [he]
  exact Ranked.private_le_ranked p hA scalar (serial P (regroup b))

end Shared

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)

/-- It suffices to bound the fixed-field ranked game; the private-oracle and static losses
are added outside this estimate and the same price is used for the whole sampled game. -/
theorem choice_of_ranked (hi : Set.InjOn enc {m | m.length ≤ 842}) {d : ℝ≥0∞}
    (inner : ∀ {A : Fin n → Word} (hA : Function.Injective A) {b : Adversary n P OnlyH},
      Bounded b q (min B (n*p.limit)) p.limit →
        Ranked.rankedWin p hA Shared.scalar (serial P (Shared.regroup b)) ^ (2⁻¹ : ℝ) ≤
          (eventAmp P q d ^ 2 + n * Parallel.commitment p) ^ (2⁻¹ : ℝ) + scanAmp p P q +
            hiddenAmp p n B P q)
    {a : Adversary n P (Parallel.choiceReg D)} (ha : Bounded a q B p.limit) :
    romChoiceAt enc p a ≤ min 1 (rawAt p n B P q d) := by
  apply win_le_rawAt p n B P q d (romChoiceAt_le_one enc p a)
  refine Curves.root_le_of_le_sq ((choiceDecouple p enc hi ha ?_).trans (min_le_right ..))
  intro A hA b hb
  refine (Shared.private_ranked p hA b).trans (add_le_add ?_ le_rfl)
  exact Curves.le_sq_of_root_le (inner hA (Ranked.bounded_forgetₙ p hb))

end leanSphincs.QuantumGame.Multi
