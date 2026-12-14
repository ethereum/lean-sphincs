module

public import Model.Quantum.SufCma

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {I Ω : Type}

abbrev Port (P : ℕ) (I : Type) := QuantumGame.Port (Fin P → I)

/-- One register for the whole layer. The caller retains a joint workspace, but has
no continuation between the slots. An empty layer has the singleton register. -/
abbrev reg (P : ℕ) (R : I → QReg) (b : Fin P → I) : QReg :=
  QReg.of ((j : Fin P) → R (b j))

abbrev spec (P : ℕ) (R : I → QReg) := QuantumGame.spec (reg P R)
abbrev Adversary (P : ℕ) (R : I → QReg) := QuantumGame.Adversary (reg P R)
abbrev Honest := QuantumGame.Honest

variable {P : ℕ} {R : I → QReg}

/-- Each direct command costs one layer; signing retains its separate scalar charge. -/
abbrev Bounded (a : Adversary P R) (q s : ℕ) : Prop := QuantumGame.Bounded a q s

def act (P : ℕ) (A : QuantumGame.Action R) : QuantumGame.Action (reg P R) :=
  fun b => Equiv.piCongrRight fun j => A (b j)

noncomputable def oracle (P : ℕ) (A : QuantumGame.Action R) :
    QuantumRuntime (directSpec (reg P R)) := unitaryOracle (act P A)

noncomputable def sampledWin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R)))
    (h : Ω → Honest) (a : Adversary P R) : ℝ≥0∞ :=
  QuantumGame.sampledWin μ O h a

/-- The winning mass within `q` direct layers and `s` signing requests. -/
noncomputable def sampledWinWithin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R)))
    (h : Ω → Honest) (q s : ℕ) (a : Adversary P R) : ℝ≥0∞ :=
  QuantumGame.sampledWinWithin μ O h q s a

def Secure (P : ℕ) (R : I → QReg) (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R)))
    (h : Ω → Honest) (s : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  QuantumGame.Secure μ O h s bound

end leanSphincs.QuantumGame.Parallel
