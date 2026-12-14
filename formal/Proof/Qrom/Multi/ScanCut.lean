module

public import Proof.Qrom.Multi.LiveCells

@[expose] public section

/-!
# The amortized scan cut of a tagged scalar expansion on the shared digest oracle

On the hardwired record runtime `runtimeR m₀` with digest cells `Address`, for any record
coordinates `S` and memory `M` (in particular the tagged coordinates and the vector of users'
selector memories), the uncut eager play of a tagged scalar expansion with at most `j` direct
calls on every path exceeds the pruned game by at most `√(j L / 2^160)` in amplitude, where the
pruned game projects onto the clear `L`-window at the first request of each key `(u, m)`:

`√E play ≤ √pruned + √(j L / 2^160)`  (`scan_cut`, `scan_cut_entry`).

The potential is the keyed live prior grade (`liveG`). It vanishes at entry whenever the setup is
free (`entry_live`), grows by at most the weight at each direct call (`PriorGrade.growth`), never
grows at a signing block that is free for the live prior cost at its requested key (hypothesis
`hc`), and pays the window mass of each first request by the retired fiber (`window_live`). The
square root is taken once; there is no factor of the number of users or signing requests.
-/

namespace leanSphincs.QuantumGame.Multi.Scan

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.GraphView
  Concrete Qrom.Assembly
  Qrom.Assembly.PriorGrade _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Stopped (Answer wires)
open Keyed (Memo Key load excl)
open scoped ENNReal

variable [Params] {n : ℕ} (P : Fin n → PublicParameter) (d : Fin n → PublicData)
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg DigestResponse Address S D → Prop} {I : Type} (ports : I → SpongePort)
  (m₀ : Finset S × M)

/-- Every direct sponge port costs at most one unit of every prior grade. -/
theorem priorCost_sponge_le (E : Finset Address) (sp : SpongePort) :
    priorCost (X := DigestResponse) (S := S) (M := M) E (.inl (.inl (.inl sp))) ≤ 1 := by
  cases sp <;> simp [priorCost]

/-- **The live potential of the entry state is zero** when the setup is free for the live prior
cost of the empty memo. -/
theorem entry_live {setup : QComp (recHwSpec DigestResponse Address S M) U U Unit}
    (hs : IFreeM.IsChargeBound setup (portCharge (priorCost (excl (loc P d) fun _ ↦ none))) 0) :
    load (liveG P d) (fun _ ↦ none)
      (Cut.after (runtimeR m₀) setup ((SubState.basis ()).prod (runtimeR m₀).init)) = 0 := by
  have h := Cut.growth_run (growth (excl (loc P d) fun _ ↦ none) m₀) hs
    (ρ := (SubState.basis ()).prod (runtimeR m₀).init)
    (supportedOn_init (excl (loc P d) fun _ ↦ none) m₀ (SubState.basis ()).matrix) ()
  exact Parallel.Amortized.mean_eq_zero_of_supp h

variable (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec DigestResponse Address S D M good))
  {A B C : QReg} {α β : Type} (suffix : α → QComp (recHwSpec DigestResponse Address S M) B C β)
  [MeasurableSpace β] (W : Set β) (hW : MeasurableSet W)
include hW

/-- **The amortized scan cut** from any state of zero live potential. -/
theorem scan_cut (hP : Function.Injective P) (L : ℕ)
    (hc : ∀ (t : Memo (Key n)) u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (priorCost (excl (loc P d) t))) 0)
    (x : QComp (taggedSpec n (wires ports DigestResponse Address)) A B α) {j : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) j)
    (ρ : SubState (A × (runtimeR m₀).D)) (h0 : load (liveG P d) (fun _ ↦ none) ρ = 0) :
    avg (fun r ↦ (Keyed.play ports (runtimeR m₀) v sg suffix r x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      Keyed.pruned ports (runtimeR m₀) v sg suffix W (fun B k w ↦ clear P d L B (Finset S × M) k w)
        x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) + ((j : ℝ≥0∞) * L / 2 ^ 160) ^ (2⁻¹ : ℝ) := by
  have h := Keyed.amortized ports (runtimeR m₀) v sg (fun B k w ↦ clear P d L B (Finset S × M) k w)
    (liveG P d) (fun t ↦ priorCost (excl (loc P d) t)) ((L : ℝ≥0∞) / 2 ^ 160) suffix W hW
    (fun t ↦ growth (excl (loc P d) t) m₀) (fun _ i ↦ priorCost_sponge_le _ (ports i)) hc
    (fun B t k hk ρ ↦ window_live P d hP L B hk ρ) x hq ρ
  refine h.trans (add_le_add le_rfl (Compare.root_mono ?_))
  erw [h0]
  rw [zero_add, mul_div_assoc, mul_comm (j : ℝ≥0∞) (_ / _)]
  gcongr
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)

/-- **The amortized scan cut after a free setup.** -/
theorem scan_cut_entry (hP : Function.Injective P) (L : ℕ)
    {setup : QComp (recHwSpec DigestResponse Address S M) U U Unit}
    (hs : IFreeM.IsChargeBound setup (portCharge (priorCost (excl (loc P d) fun _ ↦ none))) 0)
    (hc : ∀ (t : Memo (Key n)) u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (priorCost (excl (loc P d) t))) 0)
    (x : QComp (taggedSpec n (wires ports DigestResponse Address)) U B α) {j : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) j) :
    avg (fun r ↦ (Keyed.play ports (runtimeR m₀) v sg suffix r x).outcomeMeasure
      (Cut.after (runtimeR m₀) setup ((SubState.basis ()).prod (runtimeR m₀).init)) W) ^ (2⁻¹ : ℝ) ≤
      Keyed.pruned ports (runtimeR m₀) v sg suffix W (fun B k w ↦ clear P d L B (Finset S × M) k w)
        x (fun _ ↦ none)
        (Cut.after (runtimeR m₀) setup ((SubState.basis ()).prod (runtimeR m₀).init)) ^ (2⁻¹ : ℝ) +
        ((j : ℝ≥0∞) * L / 2 ^ 160) ^ (2⁻¹ : ℝ) :=
  scan_cut P d ports m₀ v sg suffix W hW hP L hc x hq _ (entry_live P d m₀ hs)

end leanSphincs.QuantumGame.Multi.Scan
