module

public import Proof.Qrom.Assembly.CommitTrials
public import Proof.Quantum.Fibers.Rate
public import Proof.Quantum.Sponge.Typed

@[expose] public section

/-!
# The committed-table bound for other uniform inputs (QRPM rates)

`prob_not_committed_le` holds for any uniform table whose digest is a projection with constant
fibers. Here the QRPM instances, where the digest of an input is the first `256` bits of a uniform
value:

* **Rates** (`prob_not_committed_rate`): `G : α → Rate`, the digest of a cell its first `256` rate bits
  (`Fibers.rateOutput`, `2^832` rates per digest).
* **States** (`prob_not_committed_state`): `G : α → KeccakState`, the digest its low `256` output bits
  (`readState`, `2^1344` states per digest). The one-block absorbed state separates the trials
  (`separates_absorbOne`).
* **Through an equivalence** (`prob_not_committed_equiv`): any uniform `Ω ≃ (α → β)`, e.g. a rate
  table indexed by a larger edge type split off by an equivalence.

Each is at most `2^-73` for at most `2^31` active keys (`keyBound_profile_le`).
-/

open Finset ENNReal

namespace leanSphincs.QuantumGame.Qrom.Assembly.Commit

open Security Security.GraphView Concrete leanSphincs.Quantum.Selection QuantumBridge Model

variable [Params] (P : PublicParameter) (data : PublicData)

/-- **Rates.** A uniform rate table read at the cells of the inputs, the digest the first `256` rate
bits, is not committed with probability at most `2^-73`. -/
theorem prob_not_committed_rate {α : Type} [Fintype α] [DecidableEq α]
    [SampleableType (α → Quantum.Fibers.Rate)] (cell : HashInput → α) (hcell : SeparatesTrials cell)
    (hkeys : keyBound ≤ 2 ^ 31) :
    Pr{let G ← $ᵗ (α → Quantum.Fibers.Rate)}[¬Committed P data
        (tableOf cell fun z => Quantum.Fibers.rateOutput (G z))] ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  prob_not_committed_le P data cell hcell _ _ Quantum.Fibers.card_rateOutput_fiber hkeys

/-- The one-block absorbed state separates the `66`-byte trials. -/
theorem separates_absorbOne : SeparatesTrials absorbOne :=
  fun _ _ _ _ hx hy h => absorbOne_inj (by rw [hx, encLength_eq]; decide)
    (by rw [hy, encLength_eq]; decide) h

/-- **States.** A uniform state table read at the cells of the inputs, the digest the low `256`
output bits, is not committed with probability at most `2^-73`. -/
theorem prob_not_committed_state {α : Type} [Fintype α] [DecidableEq α]
    [SampleableType (α → KeccakState)] (cell : HashInput → α) (hcell : SeparatesTrials cell)
    (hkeys : keyBound ≤ 2 ^ 31) :
    Pr{let G ← $ᵗ (α → KeccakState)}[¬Committed P data
        (tableOf cell fun z => readState (G z))] ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  prob_not_committed_le P data cell hcell readState _ card_readState_fiber hkeys

/-- **Through an equivalence.** A uniform `ω : Ω` whose table is `tableOf cell (proj ∘ e ω)` for an
equivalence `e : Ω ≃ (α → β)` is not committed with probability at most `2^-73`. -/
theorem prob_not_committed_equiv {Ω α β : Type} [SampleableType Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β] [SampleableType (α → β)] (e : Ω ≃ (α → β))
    (cell : HashInput → α) (hcell : SeparatesTrials cell) (proj : β → HashOutput) (F : ℕ)
    (hfib : ∀ y, #{s | proj s = y} = F) (T : Ω → QueryImpl HashSpec Id)
    (hT : ∀ ω, T ω = tableOf cell fun z => proj (e ω z)) (hkeys : keyBound ≤ 2 ^ 31) :
    Pr{let ω ← $ᵗ Ω}[¬Committed P data (T ω)] ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
  simp only [hT]
  rw [SampleableType.prEvent_uniformSample_equiv e
    (fun G => ¬Committed P data (tableOf cell fun z => proj (G z)))]
  exact prob_not_committed_le P data cell hcell proj F hfib hkeys

end leanSphincs.QuantumGame.Qrom.Assembly.Commit

end
