module

public import Proof.Qrom.Multi.Store

@[expose] public section

/-!
# Support transport of the global hardware invariant

On the global comparison runtime (`runtimeR m₀` over tagged coordinates, any start labels `m₀`),
every subinstrument that moves the label `(database, hardwired cells)` by a stamp transports the
diagonal support of the global invariant `Hardwareₙ`:

* `hardwareₙ_after_stamp`: a stamp of a batch newly issued at `u` keeps the invariant with `u`'s
  journal advanced, every other journal fixed; `hardwareₙ_after_page` for a page pushed onto `u`.
* `hardwareₙ_after_id`: a label-preserving step keeps it.
* `entry_suppₙ`, `entry_hardwareₙ`: from the initial register, a step moving the label by the
  setup stamps of all users (`stampSetups`, any order listing every user) is supported on the empty
  databases with hardware `initWₙ`, hence on the start invariant. Each user's local projection is
  then the local entry register (`localStore_init`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime
  Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged Qrom.Assembly.Deploy
open scoped ComplexOrder

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  {j : Fin n → @Journal p.params} {S M : Type} [Fintype S] [DecidableEq S] [Fintype M]
  [DecidableEq M] (m₀ : Finset S × M)

section moves

variable {B B' : QReg} {α : Type}
  (d : SubInstrument (B × HwReg DigestResponse Address (Finset S × M))
    (B' × HwReg DigestResponse Address (Finset S × M)) α)
  {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
    (B × HwReg DigestResponse Address (Finset S × M)) ℂ} (hρ : ρ.PosSemidef) (a : α)
include hρ

/-- The support of the global invariant at the journals `j`. -/
def HwSupp (j : Fin n → @Journal p.params) {E : Type} : Set (E × HwReg DigestResponse Address (Finset S × M)) :=
  {x | Hardwareₙ p A w j x.2.2.1}

/-- **A stamp of `u`'s newly issued batch keeps the global invariant on the support.** -/
theorem hardwareₙ_after_stamp (hA : Function.Injective A) {j' : Fin n → @Journal p.params}
    (u : Fin n) (g : @Batch p.params)
    (hd : MovesR (X := DigestResponse) (Z := Address) m₀ d
      (stamp (cells p (A u) (w u) g) (table p (A u) (w u))))
    (hu : ∀ b, b ∈ (@Journal.batches p.params (j' u)) ↔ b = g ∨ b ∈ (@Journal.batches p.params (j u)))
    (hv : ∀ v ≠ u, ∀ b, b ∈ (@Journal.batches p.params (j' v)) ↔ b ∈ (@Journal.batches p.params (j v)))
    (hS : diagMass (HwSupp (A := A) (w := w) j)ᶜ ρ = 0) :
    diagMass (HwSupp (A := A) (w := w) j')ᶜ (d.branch a ρ) = 0 :=
  nonpos_iff_eq_zero.mp ((hd.mass_le hρ a hS (HwSupp (A := A) (w := w) j')ᶜ (Bp := ∅)
    fun _ hx _ he hy ↦ hy (hardwareₙ_moved hA u g hx hu hv he)).trans_eq (diagMass_empty' ρ))

/-- **A page pushed onto `u`'s journal**, its batch stamped. -/
theorem hardwareₙ_after_page (hA : Function.Injective A) (u : Fin n) (r : @Page p.params)
    (hd : MovesR (X := DigestResponse) (Z := Address) m₀ d
      (stamp (cells p (A u) (w u) (@Page.batch p.params r)) (table p (A u) (w u))))
    (hS : diagMass (HwSupp (A := A) (w := w) j)ᶜ ρ = 0) :
    diagMass (HwSupp (A := A) (w := w) (Function.update j u (@Journal.push p.params (j u) r)))ᶜ
      (d.branch a ρ) = 0 :=
  hardwareₙ_after_stamp m₀ d hρ a hA (j' := Function.update j u (@Journal.push p.params (j u) r)) u _ hd
    (fun b ↦ by
      let _ := p.params
      rw [Function.update_self, Journal.batches_push, List.mem_cons])
    (fun v hv b ↦ by rw [Function.update_of_ne hv]) hS

/-- **A label-preserving step keeps the global invariant.** -/
theorem hardwareₙ_after_id (hd : MovesR (X := DigestResponse) (Z := Address) m₀ d id)
    (hS : diagMass (HwSupp (A := A) (w := w) j)ᶜ ρ = 0) :
    diagMass (HwSupp (A := A) (w := w) j)ᶜ (d.branch a ρ) = 0 :=
  nonpos_iff_eq_zero.mp ((hd.mass_le hρ a hS (HwSupp (A := A) (w := w) j)ᶜ (Bp := ∅)
    fun x hx y he hy ↦ hy (by
      change Hardwareₙ _ _ _ _ y.2.2.1
      rw [show y.2.2.1 = x.2.2.1 from congrArg Prod.snd he]; exact hx)).trans_eq
      (diagMass_empty' ρ))

/-- **The entry support**: from the empty register, a step moving the label by every user's
setup stamp is supported on the empty databases with hardware `initWₙ`. -/
theorem entry_suppₙ (hA : Function.Injective A) {l : List (Fin n)} (hl : ∀ u, u ∈ l)
    (hd : MovesR (X := DigestResponse) (Z := Address) m₀ d (stampSetups (p := p) (A := A) (w := w) l))
    (hS : diagMass {x : B × HwReg DigestResponse Address (Finset S × M) | dw x.2 = (emptyDb, hwEmpty _ _)}ᶜ ρ = 0) :
    diagMass {x : B' × HwReg DigestResponse Address (Finset S × M) | x.2.1 = emptyDb ∧ x.2.2.1 = initWₙ p A w}ᶜ
      (d.branch a ρ) = 0 := by
  refine nonpos_iff_eq_zero.mp ((hd.mass_le hρ a (Sp := {x | dw x.2 = (emptyDb, hwEmpty _ _)})
    hS {x : B' × HwReg DigestResponse Address (Finset S × M) |
      x.2.1 = emptyDb ∧ x.2.2.1 = initWₙ p A w}ᶜ (Bp := ∅) fun x hx y he hy ↦ hy ?_).trans_eq
      (diagMass_empty' ρ))
  have h : dw y.2 = (emptyDb, initWₙ p A w) := by
    rw [he, show dw x.2 = (emptyDb, hwEmpty _ _) from hx, stampSetups_eq hA hl]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **The entry invariant**: after every user's setup the global invariant holds for the empty
journals. -/
theorem entry_hardwareₙ (hA : Function.Injective A) {l : List (Fin n)} (hl : ∀ u, u ∈ l)
    (hd : MovesR (X := DigestResponse) (Z := Address) m₀ d (stampSetups (p := p) (A := A) (w := w) l))
    (hS : diagMass {x : B × HwReg DigestResponse Address (Finset S × M) | dw x.2 = (emptyDb, hwEmpty _ _)}ᶜ ρ = 0) :
    diagMass (HwSupp (A := A) (w := w) (fun _ ↦ @Journal.start p.params))ᶜ (d.branch a ρ) = 0 :=
  nonpos_iff_eq_zero.mp ((diagMass_mono (S := (HwSupp (A := A) (w := w) _)ᶜ)
    (T := {x : B' × HwReg DigestResponse Address (Finset S × M) | x.2.1 = emptyDb ∧ x.2.2.1 = initWₙ p A w}ᶜ)
    (fun x hx hb ↦ hx (by
      change Hardwareₙ _ _ _ _ x.2.2.1
      rw [hb.2]; exact hardwareₙ_start hA)) _).trans_eq (entry_suppₙ m₀ d hρ a hA hl hd hS))

end moves

end leanSphincs.QuantumGame.Multi.Shared

end
