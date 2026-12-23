module

public import Proof.Qrpm.Multi.Paid
public import Proof.Qrpm.Multi.BookPlayStart

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths GraphRuntime.Staged Spec Private QuantumBridge Shared
  _root_.Quantum _root_.Quantum.Sponge leanSphincs.Security StaticWave.Cut
open Parallel.Qrpm (increment)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n B d W : ℕ} {π : Equiv.Perm (X × Z)}
  {p : Profile} {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X}
  {f : JointKey} {t : SpongeKeys X Z} (us : Req → Mark M) (m₀ : Fin n → M)

/-- Logged leaves only choose the user and the forgery. All remaining charge is for the
single selected deterministic verification, independent of the widths and the policy. -/
theorem paid_leaf (hA : Function.Injective A) (hn : n ≤ 2^40)
    (hu : UsableAll π p A T y f t) (he : enabledₙ π p A (worldOf p T y f))
    {Q : Type} (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)
    (G : ∀ D : QReg, Keyed.Key n → Word → Set (D × @Storeₙ p.params M n)) :
    letI := p.params
    let w := worldOf p T y f
    BookLeaf (wawardValue (oracleₙ p m₀) w (issueAt π p A w us) G
      (paidₙ π p A w (∅,m₀)) π W) (bookₙ π p A T y f (startHwJ (mats p A T) y π f t)
        t (regJ π p A T y t) 1 Tp res) 0 (fun cap ↦ Tp.Eligible (res cap)) := by
  let _ := p.params
  intro w D x g cl h r cap ρ eligible hv
  obtain ⟨rfl,o⟩ := x
  have hu' : UsableAll π p A (table (worldOf p T y f)) (ys (worldOf p T y f))
      (fs (worldOf p T y f)) t := by
    simp only [worldOf, table_assign, ys_assign, fs_assign]
    exact hu
  have hl := paidₙ_le_bookₙ (Tp := Tp) (res := res) (P := 1) hA hn hu' he (∅,m₀)
    (o,cl.1) 0 (j := g) (mo := cl.2) (h := h) (r := r) (cap := cap) (ρ := ρ)
  simp only [worldOf, table_assign, ys_assign, fs_assign] at hl
  exact hl eligible hv

/-- Inside a prepared sector the actual keyed game is dominated by the forecast bank
and the contact residual, without dividing by the sector probability. -/
theorem sector_award {a : Wide.Adversary n Parallel.Rpm} (ha : Wide.Capped a d W B p.limit)
    (hA : Function.Injective A) (h₀ : 0 < n) (hn : n ≤ 2^40) (hW : W ≤ wcap p)
    (hu : UsableAll π p A T y f t) (he : enabledₙ π p A (worldOf p T y f))
    (G : ∀ D : QReg, Keyed.Key n → Word → Set (D × @Storeₙ p.params M n))
    (hp : letI := p.params; let w := worldOf p T y f
          ∀ c, BookRequest (keyedIss (oracleₙ p m₀) w (issueAt π p A w us) G)
            (poolBookₙ π p A T y f (startHwJ (mats p A T) y π f t) t (regJ π p A T y t) 1)
            c (pooledCost (J := QuantumGame.Wide.Port Bool)) (fun cap _ ↦ 0 < cap ()))
    (hs : letI := p.params; let w := worldOf p T y f
          ∀ c, BookRequest (keyedIss (oracleₙ p m₀) w (issueAt π p A w us) G)
            (sepBookₙ π p A T y f (startHwJ (mats p A T) y π f t) t (regJ π p A T y t) 1)
            c (separateCost (J := QuantumGame.Wide.Port Bool)) (fun _ _ ↦ True)) :
    letI := p.params
    let w := worldOf p T y f
    let ρ := startJ π p A T y f t m₀
    prunedWithₙ π p A w us m₀ (Wide.serial W a) G ρ ≤
      bankAmp (d * W) 1 (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2 * wt ρ +
        contactWithₙ π p A w us m₀ (Wide.serial W a) (contactSetₙ π p A w) G ρ := by
  let _ := p.params
  let w := worldOf p T y f
  let ρ := startJ π p A T y f t m₀
  have hv := wawardValue_unfolds (oracleₙ p m₀) w (issueAt π p A w us) G
    (paidₙ π p A w (∅,m₀)) (paid_payoffₙ π p A w m₀) π W
  refine (prunedWithₙ_le_paid_add π p A w us m₀ W a G ρ).trans (add_le_add ?_ le_rfl)
  exact book_award_start p hA hu h₀ hn (∅,m₀) m₀ hv
    (paid_leaf (W := W) us m₀ hA hn hu he (Tapes.pooled n _) pooledRes G) hp
    (paid_leaf (W := W) us m₀ hA hn hu he (Tapes.separate n _) separateRes G) hs ha hW
    (exposedKeys p A w)

end leanSphincs.QuantumGame.Multi.Qrpm
