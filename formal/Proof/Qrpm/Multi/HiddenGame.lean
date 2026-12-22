module

public import Proof.Qrpm.Multi.HiddenSupport
public import Proof.Qrpm.Multi.GraphLaw
public import Proof.Quantum.Multi.Budgets

@[expose] public section

/-!
# The grouped hidden comparison and the contact mass of the multi-user game

On the actual linked tagged program `programmedₙ π p A R us b` of a scalar tagged adversary `b` with
`W` direct calls and total signing cap `B` (target cap `p.limit`), on the **uncut, unprojected**
reference game:

* `hidden_programmedₙ`: for the serial expansion `b = Wide.serial W a` of a wide adversary with `d`
  rounds and `W` slots, `E restrictedₙ ≤ (√(E bareₙ) + groupedRow p n B (d W) 1)²`, the `6 d`
  graded structural hybrid `12 √2 √(d W) / 2^80 + √(2 Kp u)` with `Kp = reads p n B`;
* `contact_programmedₙ`: `E w(contactSetₙ) ≤ (6 W + Kp) 2u`; `contact_programmedₙ_root`: its root
  is at most the ledger row `contactRow p n B W 1`;
* `monitoredJ_le_hidden`: from the monitored joint game (one frozen forest of all users, outer flag
  of injective words) through real-to-restricted, the disabled layer and the grouped hybrid,
  `monitoredJ ≤ (√compressedJ + groupedRow)² + projectionCost p n (singleBound n)`.

The reads count every request of every user (rejected trials and repeats included) at the total
`min B (n * 2^27)` and the one selected verifier; recording and structural programming are not
reads.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged _root_.leanSphincs.QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  Spec Private Stopped
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (R : Fin n → Bases) (us : Req → Mark M) (m₀ : Fin n → M)
  {b : TaggedAdversary n Parallel.Rpm} {a : Wide.Adversary n Parallel.Rpm} {d W B : ℕ}

/-- The read budget of the linked program is `Kp = reads p n B`. -/
theorem readBound_reads (hb : TaggedCapped b W B p.limit) :
    ReadBound p (programmedₙ π p A R us b) (reads p n B) := by
  intro w
  have h := readBound_programmedₙ (M := M) π p A (hb.tighten) R us w
  have hL : scanCutoff p + @numLayers p.params * 2 ^ 19 = limit p + 3 * 2 ^ 19 := by
    cases p <;> rfl
  rw [hL] at h
  exact h

/-- **The grouped hidden comparison of the multi-user game**: `6 d` quantum sublayers at total
lane mass `12 W u` and read mass `2 Kp u`, on the uncut linked program of the serial expansion of
a wide adversary. -/
theorem hidden_programmedₙ (ha : Wide.Capped a d W B p.limit) :
    avg (restrictedₙ π p A m₀ (programmedₙ π p A R us (Wide.serial W a))) ≤
      (avg (bareₙ p m₀ (programmedₙ π p A R us (Wide.serial W a))) ^ (2⁻¹ : ℝ) +
        groupedRow p n B (d * W) 1) ^ 2 := by
  rw [← hiddenAmpₙ_eq_groupedRow]
  exact hiddenₙ_of (programmedₙ_legal π p A R us _).disc (programmedₙ_support π p A R us m₀)
    (spongeBound_programmedₙ π p A (ha.serial W).bound R us)
    (readBound_reads π p A R us (ha.serial W)) (grouped_programₙ π p A ha.bound R us m₀)

/-- **The global contact mass of the multi-user game**: `E w(Contact) ≤ (6 W + Kp) 2u` with the
same uncut scalar weights. -/
theorem contact_programmedₙ (hb : TaggedCapped b W B p.limit) :
    avg (contactWeightₙ π p A m₀ (programmedₙ π p A R us b)) ≤
      (6 * ((W * 1 : ℕ) : ℝ≥0∞) + reads p n B) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
  contactₙ_of (programmedₙ_legal π p A R us b).disc (programmedₙ_support π p A R us m₀)
    (spongeBound_programmedₙ π p A hb.bound R us) (readBound_reads π p A R us hb)

/-- **The contact row**: `√(E w(Contact)) ≤ √((6 W + Kp) 2u)`. -/
theorem contact_programmedₙ_root (hb : TaggedCapped b W B p.limit) :
    avg (contactWeightₙ π p A m₀ (programmedₙ π p A R us b)) ^ (2⁻¹ : ℝ) ≤
      contactRow p n B W 1 :=
  contact_le_row p n B W 1 (contact_programmedₙ π p A R us m₀ hb)

/-- **Projection through hiding.** The monitored joint game of the serial expansion of a wide
adversary is at most the compressed joint game of the linked programs, plus the grouped row in
amplitude and the projection cost. -/
theorem monitoredJ_le_hidden (ha : Wide.Capped a d W B p.limit) :
    monitoredJ p (Wide.serial W a) ≤
      (compressedJ p m₀ (fun A π R ↦ programmedₙ π p A R us (Wide.serial W a)) ^ (2⁻¹ : ℝ) +
        groupedRow p n B (d * W) 1) ^ 2 + projectionCost p n (singleBound n) :=
  monitoredJ_le_proj p m₀ (Wide.serial W a) _
    (fun A _ π R w hi ↦ (graphRead_eq_runtime1 π p A R w us (Wide.serial W a) m₀ hi).le)
    (fun A _ π R ↦ hidden_programmedₙ π p A R us m₀ ha)

end leanSphincs.QuantumGame.Multi.Qrpm

end
