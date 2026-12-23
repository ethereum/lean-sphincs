module

public import Proof.Qrpm.Multi.BookPlay
public import Proof.Qrpm.Multi.Entry
public import Proof.Qrpm.Multi.PreparedHardware

@[expose] public section

/-!
# The sector award at the joint entry

`book_award` at the actual entry `startJ` of the joint book (the joint setup state cut by the one
static trial sector of the global registry): on a prepared world the entry is valid with all `W`
slots of a wide adversary (`W ≤ wcap p`: `2^126` standard, `2^151` automated) and all `attempts p n B` attempts (`validJ_startJ_budget`), and
its live databases lie on the global registry (`startJ_onRegistry`), so the bank starts at zero.
What remains are the terminal and signing laws of both forecast books.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge StaticWave.Cut Spec Private StaticWave
  leanSphincs.Security
open leanSphincs.QuantumGame.Qrpm.Paths (Round JointKey)
open leanSphincs.QuantumGame.Parallel.Qrpm (increment)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n P : ℕ}

/-- **The sector award at the entry.** For a capped adversary of `0 < n ≤ 2^40` users with
distinct public words on a prepared world, with `d` rounds and `W ≤ wcap p` slots in all, a
valuation unfolding along the direct layer `wsimLayer m₀ π` with the terminal law and the signing
law at every coefficient of both forecast books is at most `bankAmp (d W) 1 t d★ fSign ² · wt` at
the entry `startJ`. -/
theorem book_award_start (p : Profile) {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}
    {f : JointKey} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}
    (hA : Function.Injective A) (hU : UsableAll π p A T y f t) (hn : 0 < n) (hn40 : n ≤ 2 ^ 40)
    (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (m₁ : Fin n → M) {W : ℕ}
    {val : ∀ {A : QReg}, WRpmTree n A → CtxJ n → SubState (A × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    {iss : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n)}
    (hv : WideUnfolds W val (wsimLayer m₀ π) iss)
    (leafP : BookLeaf val (poolBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) 1) 0 (fun _ _ ↦ True))
    (reqP : ∀ c, BookRequest iss (poolBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) 1) c
      (pooledCost (J := QuantumGame.Wide.Port Bool)) (fun cap _ ↦ 0 < cap ()))
    (leafS : BookLeaf val (sepBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) 1) 0
      (fun cap u ↦ 0 < cap u))
    (reqS : ∀ c, BookRequest iss (sepBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) 1) c
      (separateCost (J := QuantumGame.Wide.Port Bool)) (fun _ _ ↦ True))
    {a : Wide.Adversary n (rpmReg (QuantumBridge.X × QuantumBridge.Z))} {d B : ℕ}
    (ha : Wide.Capped a d W B p.limit) (hW : W ≤ wcap p) (pk : Fin n → PK) :
    val (a pk) ([], fun _ ↦ none) (startJ π p A T y f t m₁) ≤
      bankAmp (d * W) 1 (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2 *
        wt (startJ π p A T y f t m₁) :=
  book_award p hA hU hn hn40 m₀ hv leafP reqP leafS reqS ha pk _
    (validJ_startJ_budget hU.capJ_injective hU.offW_fullJ hn40 (P := 1) (q := W) (by omega))
    (fun a ha ↦ startJ_onRegistry hU.capJ_injective a ha)

end leanSphincs.QuantumGame.Multi.Qrpm

end
