module

public import Proof.Quantum.Compat.MultiSufCma

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open IPFunctor _root_.Quantum

variable {J : Type} {T : J → QReg} {P n : ℕ}

def localLog (u : Fin n) (l : Log n) : QuantumGame.Log :=
  l.filterMap fun p ↦ if p.1 = u then some p.2 else none

theorem mem_localLog (u : Fin n) (l : Log n) (x : Req × Resp) :
    x ∈ localLog u l ↔ (u, x) ∈ l := by
  simp only [localLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v,y⟩,h,e⟩
    dsimp at e
    split at e
    · cases Option.some.inj e
      subst v
      exact h
    · contradiction
  · exact fun h ↦ ⟨(u,x),h,ite_eq_left rfl⟩

theorem wins_iff (h : Honest n) (o : Output n) :
    wins h o ↔ QuantumGame.wins (h o.1.1) (o.1.2, localLog o.1.1 o.2) := by
  simp only [wins, QuantumGame.wins, QuantumGame.fresh, mem_localLog]

end leanSphincs.QuantumGame.Multi
