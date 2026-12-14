module

public import Proof.Qrom.Multi.Stable
public import Proof.Qrom.Multi.Terminal

@[expose] public section

/-!
# The terminal bound on a stable register

A stable register (`Stableₙ`: global hardware, no empty decompressed cell, the fixed global trial
sector, every page's reported scan) has the decompressed support of the terminal bound
(`stable_support`): the global sector restricts to every user's trial set. Hence the selected
user's verifier obeys `terminalₙ` on every stable state of a record fitting the tagged log and
memo (`terminal_stable`), the global terminal property for `Stableₙ` (`terminalₙ_stable`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Assembly Qrom.Assembly.Staged
  StaticWave.Cut
open scoped ENNReal

attribute [local instance] labelsDec

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  {H : Qrom.Digests} {j : Fin n → @Journal p.params}

/-- **A stable register has the support of the terminal bound.** -/
theorem stable_support (hA : Function.Injective A) {B : QReg}
    {ρ : SubState (B × (@oracleₙ p.params n).D)} (hs : Stableₙ p A w H j ρ) :
    Trial.DSupp {s | NoBotDb s.1 ∧ Hardwareₙ p A w j s.2.1 ∧ LeafBookₙ p A w H j s} ρ.matrix := by
  let _ := p.params
  refine leaf_supportₙ hA hs.total hs.hw_dsupp (fun u i k h ↦ ?_) (fun u r hr ↦ hs.reads u r hr)
  obtain ⟨h1, h2⟩ := hs.fixed i k h
  exact ⟨fun z hz ↦ h1 z (trialsAt_subset u hz), fun z hz ↦ h2 z (trialsAt_subset u hz)⟩

variable (p A w H)

/-- **The global terminal property on stable registers**, under committed trials. -/
theorem terminalₙ_stable (hA : Function.Injective A) (hc : Committed p A w H) :
    Terminalₙ p A w H fun j ρ ↦ Stableₙ p A w H j ρ :=
  terminalₙ_holds p A w H hA hc _ fun _ _ hs ↦ stable_support hA hs

end leanSphincs.QuantumGame.Multi.Shared

end
