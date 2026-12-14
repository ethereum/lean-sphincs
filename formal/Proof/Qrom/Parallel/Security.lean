module

public import Proof.Qrom.Parallel.Bank
public import Proof.Qrom.Parallel.Hidden
public import Proof.Qrom.Parallel.Public
public import Proof.Qrom.Parallel.Scan

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrom

open QuantumBridge Spec QuantumGame.Qrom _root_.Quantum.Qrom
open scoped ENNReal

variable {P q : ℕ} (p : Profile)

/-- The extra local changes of coordinates in the grouped template do not alter
any sampled game, including the transcript of unsuccessful signing requests. -/
theorem private_regroup (b : Adversary P OnlyH) :
    privateWin p (QuantumGame.Qrom.Parallel.regroup b) = privateWin p b :=
  avg_congr fun _ ↦ avg_congr fun _ ↦ avg_congr fun _ ↦ avg_congr fun _ ↦
    QuantumGame.Qrom.Parallel.win_regroup _ b _

theorem private_bound (b : Adversary P OnlyH) (hb : Bounded b q p.limit) :
    privateWin p b ≤ privateBound p P q := by
  rw [← private_regroup]
  have hs := Surrogates.bounded_forget p hb
  have hg := QuantumGame.Qrom.Parallel.bounded_regroup _ hs
  exact private_le p P q (private_ranked p _) (QuantumGame.Qrom.Parallel.hidden_bound p hs)
    (QuantumGame.Qrom.Parallel.empty_bound_live p (bounded_serial hg))
    (QuantumGame.Qrom.Parallel.pruned_bound p P hg)

/-- One shared pair of XOR tables. Each of the `P` slots can select a table coherently. -/
theorem secure {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) (p : Profile) :
    Secure P (choiceReg D) (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc p)
      p.limit (curve p P) :=
  QuantumGame.Secure.of_bounded fun _ _ ha ↦ public_bound p enc hi (private_bound p) ha

end leanSphincs.QuantumGame.Parallel.Qrom
