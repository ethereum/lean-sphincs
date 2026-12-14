module

public import Proof.Quantum.Reverse.Strategy
public import Proof.Quantum.RomClassical.Game

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.NoDirect

/-- Interpret a signing-only strategy at any fixed instance. A direct node is
unreachable under `Fits 0 s`; its subtree is never evaluated. -/
def run : Reverse.Tree → Honest → Log → Output
  | .done f, _, l => (f, l)
  | .sign m k, h, l => run (k (h.sign m)) h (l ++ [(m, h.sign m)])
  | .direct .., _, l => ((Vector.replicate 40 0, []), l)

end leanSphincs.QuantumGame.Qrom.NoDirect
