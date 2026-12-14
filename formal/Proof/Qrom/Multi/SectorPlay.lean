module

public import Proof.Qrom.Multi.Sector
public import Proof.Quantum.Multi.Award

@[expose] public section

/-!
# The keyed pruned game splits over the one global sector

The pruned game of the tagged expansion (`Keyed.pruned`, memo keyed by `(u, m)`) is additive
over any partition of the store compatible with its steps (`KeyedCompatible`,
`pruned_partition`): local primitives, direct calls, every user's signing block at every key,
the clear projection of every key and the terminal suffix. The sector partition of a trial set
`T` is compatible (`keyed_compatible`) when signing blocks and suffixes have zero sector charge
and every clear test is invariant off `T`; for the global trials and digest windows of all users
this is `clearAt_location_secInvariant`.

Hence the keyed pruned game at the start splits into its global sectors (`keyed_split`), and
integrates to `e² + n · commitment` over the committed sectors (`keyed_integrate`): the static
failure of all users is paid once, outside the squared event bound.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Multi.Keyed _root_.Quantum.Qrom Spec QuantumBridge Qrom.Assembly
open StaticWave.Cut (retain Payoff)
open scoped ENNReal

section partition

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β ι : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Key n → Word → Set (A × R.D))
  (parts : Cut.Partition R.D ι)

/-- **A partition compatible with the keyed pruned game.** -/
structure KeyedCompatible : Prop where
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) i (ρ : SubState (A × R.D)) b,
    let d := (LocalSig.Interp.instruments o).frame R.D
    d.post (parts.cut i ρ) b = parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b)
  direct : ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E),
    parts.preserves (A := A) (B := QReg.of (wires ports X Z i × E))
      (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
  sign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) w,
    parts.preserves (A := A) (B := QReg.of (U × E)) (Keyed.request R v sg u m E e w)
  clear : ∀ {A : QReg} (k : Key n) w i (ρ : SubState (A × R.D)),
    retain (G A k w) (parts.cut i ρ) = parts.cut i (retain (G A k w) ρ)
  final : ∀ a, parts.preserves (A := B) (B := C) (R.run₂ .instruments (suffix a))

variable {ports R v sg suffix G parts}

/-- **The keyed pruned game is additive over a compatible partition.** -/
theorem pruned_partition (hc : KeyedCompatible ports R v sg suffix G parts)
    (hW : MeasurableSet W) (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Memo (Key n))
    (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x t (parts.cut none ρ) =
      ∑' i, Keyed.pruned ports R v sg suffix W G x t (parts.cut (some i) ρ) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact parts.terminal _ (hc.final a) hW ρ
  | primBind A B o k ih =>
    let d := (LocalSig.Interp.instruments o).frame R.D
    let f := fun b ↦ Keyed.pruned ports R v sg suffix W G (k b) t
    change (∑' b, f b (d.post (parts.cut none ρ) b)) =
      ∑' i, ∑' b, f b (d.post (parts.cut (some i) ρ) b)
    rw [tsum_comm]
    simp_rw [show ∀ i b, d.post (parts.cut i ρ) b =
      parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b) from fun i b ↦ hc.prim o i ρ b]
    exact tsum_congr fun b ↦ ih b hc t (d.post ρ b)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact parts.across (A := A) (B := QReg.of (wires ports X Z i × E)) _
        (hc.direct i E e) (fun r ↦ Keyed.pruned ports R v sg suffix W G (k r) t)
        (fun r ↦ ih r hc t) ρ
    | sign u m =>
      have split (w : Word) (t' : Memo (Key n)) (σ : SubState (A × R.D)) :
          (∑' r, Keyed.pruned ports R v sg suffix W G (k r) t'
            ((Keyed.request R v sg u m E e w).post (parts.cut none σ) r)) =
          ∑' i, ∑' r, Keyed.pruned ports R v sg suffix W G (k r) t'
            ((Keyed.request R v sg u m E e w).post (parts.cut (some i) σ) r) :=
        parts.across (A := A) (B := QReg.of (U × E)) _ (hc.sign u m E e w)
          (fun r ↦ Keyed.pruned ports R v sg suffix W G (k r) t') (fun r ↦ ih r hc t') σ
      let pay := fun (w : Word) (t' : Memo (Key n)) (σ : SubState (A × R.D)) ↦
        ∑' r, Keyed.pruned ports R v sg suffix W G (k r) t'
          ((Keyed.request R v sg u m E e w).post σ r)
      let next := fun σ ↦ match t (u, m) with
        | some w => pay w t σ
        | none => avg fun w ↦ pay w (Function.update t (u, m) (some w)) (retain (G A (u, m) w) σ)
      have he (σ : SubState (A × R.D)) : Keyed.pruned ports R v sg suffix W G
          (QuantumComp₂.queryBind (.sign u m) E e k) t σ = next σ := by
        erw [Keyed.pruned.eq_4 ports R v sg suffix W G A t σ u m E e (fun b ↦ k b.down)]
        unfold next
        cases t (u, m) <;> rfl
      refine (he _).trans (Eq.trans ?_ (tsum_congr fun i ↦ (he (parts.cut (some i) ρ)).symm))
      unfold next
      cases t (u, m) with
      | some w => exact split w t ρ
      | none =>
        dsimp only
        rw [← Cut.avg_tsum]
        simp_rw [hc.clear]
        exact avg_congr fun w ↦ split w _ _

include W in
/-- The keyed pruned game carries its own probability bound. -/
theorem pruned_le (hW : MeasurableSet W) (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Memo (Key n)) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x t ρ ≤ Cut.wt ρ := by
  rw [pruned_award]
  exact (award_payoff ports R v sg G _ (fun a ↦ Payoff.outcome (R.run₂ .instruments (suffix a)) hW)
    x t).le ρ

end partition

section sector

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  {D : S → Type} {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Fin n → Answer (tmplSpec X Z S D M good)) {B C : QReg}
  {α β : Type} (suffix : α → QComp (recHwSpec X Z S M) B C β)
  (m₀ : Finset S × M) (T : Finset Z) (κ : (recHwSpec X Z S M).Port → ℕ)
  (hκ : ∀ i, κ i = 0 → Sector.OffSector (Finset S × M) T i)
  (G : ∀ A' : QReg, Key n → Word → Set (A' × (runtimeR (X := X) (Z := Z) m₀).D))

include hκ in
/-- **The sector partition is compatible with the keyed pruned game**: every user's signing
blocks and the suffix have zero sector charge, and every key's clear test is invariant off the
trials. -/
theorem keyed_compatible
    (hsign : ∀ {A' : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A' ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w u) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A' : QReg) k w, Sector.SecInvariant T (G A' k w)) :
    KeyedCompatible ports (runtimeR m₀) v sg suffix G (Sector.secPartition (Finset S × M) T) where
  prim o i ρ b := Sector.compat_prim T o i ρ b
  direct i E e :=
    Sector.secPartition_preserves_queryStep m₀ T (i := .inl (.inl (.inl (ports i)))) trivial E e
  sign u m E e w := Sector.secPartition_preserves_run₂ m₀ T κ hκ _ (hsign u m E e w)
  clear k w i ρ := Sector.retain_ecut _ (Sector.onA_partEvent T i) (fun _ ↦ Iff.rfl) (hG _ k w) ρ
  final a := Sector.secPartition_preserves_run₂ m₀ T κ hκ _ (hfinal a)

end sector

/-! ## The keyed pruned game at the start, on the shared `H` -/

section start

variable {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  {D : S → Type} {good : LazyProg DigestResponse Address S D → Prop} {I : Type} {n : ℕ}
  (ports : I → SpongePort) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec DigestResponse Address S D M good)) {C : QReg}
  {α β : Type} (suffix : α → QComp (recHwSpec DigestResponse Address S M) U C β)
  [MeasurableSpace β] (W : Set β) (m₀ : Finset S × M) (T : Finset Address)
  (pre : QComp (recHwSpec DigestResponse Address S M) U U Unit)
  (G : ∀ A' : QReg, Key n → Word →
    Set (A' × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))

/-- **The keyed pruned game at the start splits into the sectors of `T`**, after a setup, signing
blocks and suffix of zero sector charge, with clear tests invariant off `T`. -/
theorem keyed_split (hW : MeasurableSet W)
    (hp : IFreeM.IsChargeBound pre (portCharge (sectorCharge S M T)) 0)
    (hsign : ∀ {A' : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A' ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w u) m E e)) (portCharge (sectorCharge S M T)) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge (sectorCharge S M T)) 0)
    (hG : ∀ (A' : QReg) k w, Sector.SecInvariant T (G A' k w))
    (x : QComp (taggedSpec n (wires ports DigestResponse Address)) U U α) (t : Memo (Key n)) :
    Keyed.pruned ports (runtimeR m₀) v sg suffix W G x t (Sector.start m₀ pre) =
      ∑' i, Keyed.pruned ports (runtimeR m₀) v sg suffix W G x t
        (Sector.cut T (Sector.extendFn T i) (Sector.start m₀ pre)) :=
  split_start m₀ T pre hp _ fun ρ ↦ pruned_partition W
    (keyed_compatible ports v sg suffix m₀ T _ (off_sector T) G hsign hfinal hG) hW x t ρ

/-- **Integration of the keyed pruned game over the global sector of all users.** If every
sector committed for all users has root win at most `e` times its root weight, the total win is
at most `e² + n · commitment`. -/
theorem keyed_integrate {p : Profile} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
    (hW : MeasurableSet W)
    (hp : IFreeM.IsChargeBound pre (portCharge (sectorCharge S M (trials p A w))) 0)
    (hsign : ∀ {A' : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A' ≃ U × E) (w' : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w' u) m E e))
        (portCharge (sectorCharge S M (trials p A w))) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a)
      (portCharge (sectorCharge S M (trials p A w))) 0)
    (hG : ∀ (A' : QReg) k w', Sector.SecInvariant (trials p A w) (G A' k w'))
    (x : QComp (taggedSpec n (wires ports DigestResponse Address)) U U α) (t : Memo (Key n))
    (e : ℝ≥0∞)
    (h : ∀ H, Committed p A w H →
      let ρ := Sector.cut (trials p A w) H (Sector.start m₀ pre)
      Keyed.pruned ports (runtimeR m₀) v sg suffix W G x t ρ ^ (2⁻¹ : ℝ) ≤
        e * Cut.wt ρ ^ (2⁻¹ : ℝ)) :
    Keyed.pruned ports (runtimeR m₀) v sg suffix W G x t (Sector.start m₀ pre) ≤
      e ^ 2 + n * Parallel.commitment p :=
  integrate_committed m₀ pre hp _ (pruned_le W hW x t)
    (fun ρ ↦ pruned_partition W (keyed_compatible ports v sg suffix m₀ (trials p A w) _
      (off_sector (trials p A w)) G hsign hfinal hG) hW x t ρ) e h

end start

end leanSphincs.QuantumGame.Multi.Shared

end
