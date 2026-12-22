module

public import Model.Quantum.SufCma
public import Proof.Quantum.Compat.MultiRpmSecurity

/-! # Relabelling a transcript without changing its order or dropping failed requests -/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

abbrev RawLog (n : ℕ) := Model.Quantum.SigningLog n Req Spec.Bytes
/-- A run of the adversary's phase: the forgery, the signing log, the depth, the number of slots of
all rounds and the signer's calls of `π`. -/
abbrev Run (n : ℕ) := Multi.Forgery n × RawLog n × ℕ × ℕ × ℕ

/-- Reassociate the signing entries and expose the depth and the number of slots. The signer's
calls of `π` are dropped. -/
def pack (r : Run n) : Multi.GameResult n :=
  ((r.1, r.2.1.map fun e ↦ (e.1.1, e.1.2, e.2)), r.2.2.1, r.2.2.2.1)

end leanSphincs.QuantumGame.ModelBridge
