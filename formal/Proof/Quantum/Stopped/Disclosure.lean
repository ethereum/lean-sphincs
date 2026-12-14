module

public import Proof.Quantum.Stopped.Bridge
public import Proof.Quantum.Stopped.Pruned
public import Proof.Quantum.Stopped.Mask

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open Spec Private leanSphincs.Security leanSphincs.Quantum.Fibers leanSphincs.Quantum.Expectation
open scoped ENNReal

namespace Digest

noncomputable def bound : Profile → ℝ≥0∞
  | .standard => ENNReal.ofReal (4242 / 10000 / 2 ^ 160)
  | .automated => ENNReal.ofReal (15668 / 10000 / 2 ^ 160)

theorem bound_stream (p : Profile) : @streamPrice p.params p.limit ≤ bound p := by
  cases p
  · exact streamPrice_standard_le_of_le le_rfl
  · exact streamPrice_automated_le_of_le le_rfl

variable {M E W : Type} [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
  (p : Profile) (H : Hash) (P : Word) (T : Table)

/-- Coverage bound for any payoff bounded by the coverage price *on valid histories*.
The residual matrices can depend on the whole prefix. Bad mass is dropped, never
conditioned away. The prior comparison charges it outside this inequality. -/
theorem disclosure {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (proj : Y → HashOutput) {c : ℕ} (hc : Balanced proj c)
    (a : Instrument.Cut Y Cell (View p) M E W) (f : Cell → Y) (w : W)
    (k : State Cell Y (View p) → W → ℝ≥0∞)
    (hk : ∀ s x, (engine p H P T proj).Valid s → k s x ≤ @ForsPrice.price p.params s.seen)
    {n : ℕ} (hn : n ≤ p.limit) :
    Instrument.play (engine p H P T proj) a k n (start f) w ≤ bound p :=
  (Instrument.play_le _ (injective p H P T proj) (separate p H P T proj) a k
    (fun s _ ↦ @ForsPrice.price p.params s.seen) hk n _ w ((engine p H P T proj).valid_start f)).trans
    ((price p H P T proj f hc a.policy w n hn).trans (bound_stream p))

abbrev OutputBits := Fin 256 → ZMod 2

theorem xor_balanced : Balanced (QuantumBridge.bitsEquiv 256).symm 1 := fun y ↦ by
  rw [Nat.card_eq_one_iff_unique]
  let e := QuantumBridge.bitsEquiv 256
  exact ⟨⟨fun a b ↦ Subtype.ext (e.symm.injective (a.2.trans b.2.symm))⟩,
    ⟨⟨e y, e.symm_apply_apply y⟩⟩⟩

theorem xor_price (a : Instrument.Cut OutputBits Cell (View p) M E W)
    (f : Cell → OutputBits) (w : W) {n : ℕ} (hn : n ≤ p.limit) :
    Instrument.play (engine p H P T (QuantumBridge.bitsEquiv 256).symm) a
      (fun s _ ↦ @ForsPrice.price p.params s.seen) n (start f) w ≤ bound p :=
  disclosure p H P T _ xor_balanced a f w _ (fun _ _ _ ↦ le_rfl) hn

theorem rate_price (a : Instrument.Cut Rate Cell (View p) M E W)
    (f : Cell → Rate) (w : W) {n : ℕ} (hn : n ≤ p.limit) :
    Instrument.play (engine p H P T rateOutput) a (fun s _ ↦ @ForsPrice.price p.params s.seen)
      n (start f) w ≤ bound p :=
  disclosure p H P T _ (@balanced_rateOutput p.params) a f w _ (fun _ _ _ ↦ le_rfl) hn

end Digest

namespace Instrument

open _root_.Quantum.Xmss.Hybrid Matrix
open scoped ComplexOrder

/-- The projector in the charged comparison is the one used in the fresh cut. -/
theorem prune_eq {X Z M E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] (ds : List Z) (ρ : Op X Z M E) :
    prune ds ρ = _root_.Quantum.MatrixMap.conj
      (setProj {a : Reg X Z M E | ∃ z ∈ records a, z ∈ ds}ᶜ) ρ := by
  have hs : {a : Reg X Z M E | ∃ z ∈ records a, z ∈ ds} = (safe ds)ᶜ :=
    Set.ext fun a ↦ (unsafe_iff a ds).symm
  rw [hs, compl_compl]; rfl

theorem removed_le {X Z M E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] (addr : Base → Z)
    (inj : Function.Injective addr) (p : Profile) {ρ : Op X Z M E} (hρ : ρ.PosSemidef)
    {t : ℕ} (ht : ∀ a, 0 < (ρ a a).re → (records a).card ≤ t) :
    weight ρ ≤ (avg fun b ↦ weight (prune (window addr b (limit p)) ρ)) +
      Grades.priorRate t (limit p) * weight ρ := by
  refine le_trans ?_ (add_le_add le_rfl (avg_diagMass_window_le_adaptive (fun _ ↦ addr)
    (fun _ ↦ inj) records (limit p) hρ ht))
  rw [← avg_add]
  simp only [weight_split _ hρ, avg_const, le_refl]

end Instrument
end leanSphincs.QuantumGame.Stopped
