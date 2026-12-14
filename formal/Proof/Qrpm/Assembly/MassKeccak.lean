module

public import Proof.Qrpm.Assembly.MassMismatch
public import Proof.Qrpm.Assembly.LoadKeccak

@[expose] public section

/-!
# The `H_msg` cells of P2 at Keccak's sizes, with capacity load eighteen

The concrete cells of the `H_msg` call of label `a = (m, b)` (`Load.Lab = Req × Base`) under the
public pair `(P, root)` and the transformed coordinates `g = (k, k', π)` of
`spongePerm (h, k, k') π` (`Load.spongePerm_cell`):

* `h`-cell `capCell k k' π (hmIn P root a)`, load at most eighteen on `HStatic18`
  (`Load.HCapLoad18`);
* `k`-cell `(hmIn P root a).1`, injective (`Load.hmIn_fst_injective`);
* `k'`-cell `rateOut k π (hmIn P root a)`, injective on `HStatic18` (`Load.HRateInj`).

`hmSourcesKeccak` is Sources' data for the hidden `H_msg` cells with per-cell weight `18 β`, for
any label sources of weight `β`. For hidden private bases `Req → Base` and the stopped windows of
length `L` (`baseSrcs`, `baseBad`), `β = L / 2^160` (`baseBad_weight_le`), so the `H_msg` weight
is `18 L / 2^160` (`hmSourcesWindow`). Both profiles are stated; with structural weight
`u = 2^-160`:

* automated (`Stopped.limit .automated = 1`): `κ = u + 18u`, hidden term at most `53 q / 2^80`
  (`hybTermS_automated`);
* standard (`Stopped.limit .standard = 2^20`): the window weight is `18 · 2^20 / 2^160`, so the
  joint hidden term is `12 q √((1 + 18 · 2^20) u)` (`hybTermS_standard`), the joint estimate
  `12 √((1 + 18 L) u)` per query. This is the window ("interval") charge: these modules prove the
  per-cell mass with whole-window incidence and do **not** prove the smaller per-trial weight `u`
  for the standard profile, and this estimate is not the headline rate.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Model Spec Private QuantumBridge Keccak Load
open Quantum.Xmss.Assembly (recHwSpec)
open Quantum.Sponge (HwReg)

/-- The transformed coordinates read by `H_msg`: `(k, k', π)`. -/
abbrev HmCoords : Type := (X → Z) × (X → Z) × Equiv.Perm (X × Z)

/-- **The `H_msg` cells of P2** at the public pair `(P, root)`. -/
def hmCells (P root : Bytes) : LabCells X Z Lab HmCoords where
  capZ g a := capCell g.1 g.2.1 g.2.2 (hmIn P root a)
  blkX _ a := (hmIn P root a).1
  rateX g a := rateOut g.1 g.2.2 (hmIn P root a)

/-- The static good condition: `HStatic18`. -/
def hmGood (P root : Bytes) (g : HmCoords) : Prop :=
  HStatic18 P root g.1 g.2.1 g.2.2

theorem hmCells_load (P root : Bytes) (g : HmCoords) (hg : hmGood P root g) (z : Z) :
    (Finset.univ.filter fun a ↦ (hmCells P root).capZ g a = z).card ≤ 18 :=
  hg.2 z

theorem hmCells_blk_injective {P root : Bytes} (hP : P.length = N) (hr : root.length = N)
    (g : HmCoords) : Function.Injective ((hmCells P root).blkX g) :=
  hmIn_fst_injective hP hr

theorem hmCells_rate_injective (P root : Bytes) (g : HmCoords) (hg : hmGood P root g) :
    Function.Injective ((hmCells P root).rateX g) :=
  hg.1

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)]

open scoped Classical in
/-- **The `H_msg` sources of P2 with capacity load eighteen**: per cell `18 β` for label sources of
weight `β`, on any invariant under which a disclosed source of a hidden label has its cells
hardwired. -/
noncomputable def hmSourcesKeccak {P root : Bytes} (hP : P.length = N) (hr : root.length = N)
    (srcs : Lab → Finset Sv) (bad : Lab → (s : Sv) → Finset (Dv s))
    (ctx : ((s : Sv) → Dv s) → HmCoords)
    (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hctx : ∀ ℓ s v (d : Dv s), s ∈ srcs ℓ → ctx (Function.update v s d) = ctx v)
    (hdisc : ∀ v r ℓ s, Inv v r → hmGood P root (ctx v) → s ∈ srcs ℓ → v s ∈ bad ℓ s →
      s ∈ lab r →
      r.2.1.1 ((hmCells P root).capZ (ctx v) ℓ) ≠ none ∧
        r.2.1.2.1 ((hmCells P root).blkX (ctx v) ℓ) ≠ none ∧
        r.2.1.2.2 ((hmCells P root).rateX (ctx v) ℓ) ≠ none)
    (β : ℝ≥0∞)
    (hβ : ∀ ℓ, ∑ s ∈ srcs ℓ, ((bad ℓ s).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ β) :
    Sources X Z S M' Sv Dv lab Inv (hidH (hmCells P root) srcs bad (hmGood P root) ctx)
      (hidK (hmCells P root) srcs bad (hmGood P root) ctx)
      (hidK' (hmCells P root) srcs bad (hmGood P root) ctx) ((18 : ℕ) * β) :=
  hmsgSources (hmCells P root) srcs bad (hmGood P root) ctx lab Inv hctx hdisc 18 (by norm_num)
    (hmCells_load P root) (fun g _ ↦ hmCells_blk_injective hP hr g)
    (hmCells_rate_injective P root) β hβ

/-! ## Hidden private bases and stopped windows -/

/-- The source of a label is the private base of its message. -/
def baseSrcs (a : Lab) : Finset Req := {a.1}

/-- The bad bases of a label: those whose stopped window of length `L` visits its randomizer. -/
def baseBad (L : ℕ) (a : Lab) (m : Req) : Finset Stopped.Base :=
  if m = a.1 then windowBases a.2 L else ∅

/-- **The label weight of a window**: `L / 2^160`. -/
theorem baseBad_weight_le (L : ℕ) (a : Lab) :
    ∑ m ∈ baseSrcs a, ((baseBad L a m).card : ℝ≥0∞) *
      (Fintype.card Stopped.Base : ℝ≥0∞)⁻¹ ≤ L * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  simp only [baseSrcs, Finset.sum_singleton, baseBad, ↓reduceIte]
  exact windowBases_weight_le a.2 L

/-- A label is hidden at the bases `v` exactly when the window of its message's base visits its
randomizer. -/
theorem labHidden_base_iff (L : ℕ) (a : Lab) (v : Req → Stopped.Base) :
    LabHidden baseSrcs (baseBad L) a v ↔ v a.1 ∈ windowBases a.2 L := by
  simp [LabHidden, baseSrcs, baseBad]


/-- **The `H_msg` sources at hidden private bases with windows of length `L`**: per cell
`18 L / 2^160`, at fixed transformed coordinates `g`. -/
noncomputable def hmSourcesWindow {P root : Bytes} (hP : P.length = N) (hr : root.length = N)
    (L : ℕ) (g : HmCoords) (lab : HwReg X Z (Finset S × M') → Finset Req)
    (Inv : (Req → Stopped.Base) → HwReg X Z (Finset S × M') → Prop)
    (hdisc : ∀ v r a, Inv v r → hmGood P root g → v a.1 ∈ windowBases a.2 L → a.1 ∈ lab r →
      r.2.1.1 ((hmCells P root).capZ g a) ≠ none ∧
        r.2.1.2.1 ((hmCells P root).blkX g a) ≠ none ∧
        r.2.1.2.2 ((hmCells P root).rateX g a) ≠ none) :
    Sources X Z S M' Req (fun _ ↦ Stopped.Base) lab Inv
      (hidH (hmCells P root) baseSrcs (baseBad L) (hmGood P root) fun _ ↦ g)
      (hidK (hmCells P root) baseSrcs (baseBad L) (hmGood P root) fun _ ↦ g)
      (hidK' (hmCells P root) baseSrcs (baseBad L) (hmGood P root) fun _ ↦ g)
      ((18 : ℕ) * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹)) :=
  hmSourcesKeccak hP hr baseSrcs (baseBad L) (fun _ ↦ g) lab Inv (fun _ _ _ _ _ ↦ rfl)
    (fun v r a s hI hg hs hb hl ↦ by
      have hs' : s = a.1 := Finset.mem_singleton.mp hs
      subst hs'
      have hb' : v a.1 ∈ windowBases a.2 L := by simpa [baseBad] using hb
      exact hdisc v r a hI hg hb' hl)
    _ (baseBad_weight_le L)

/-! ## Both profiles in the hybrid term -/

/-- **Automated** (`L = 1`): structural `u` plus `18 · 1 · u` gives at most `53 q / 2^80`. -/
theorem hybTermS_automated (q : ℕ) (ν : ℝ≥0∞) :
    hybTermS q (((2 : ℝ≥0∞) ^ 160)⁻¹ +
        (18 : ℕ) * ((Stopped.limit .automated : ℕ) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ν ≤
      53 * q * ((2 : ℝ≥0∞) ^ 80)⁻¹ + ν ^ (2⁻¹ : ℝ) := by
  simp only [Stopped.limit, Nat.cast_one, one_mul, Nat.cast_ofNat]
  exact hybTermS_load18_keccak q ν

/-- **Standard** (`L = 2^20`, window charge): `12 q √((1 + 18 · 2^20) u)`. -/
theorem hybTermS_standard (q : ℕ) (ν : ℝ≥0∞) :
    hybTermS q (((2 : ℝ≥0∞) ^ 160)⁻¹ +
        (18 : ℕ) * ((Stopped.limit .standard : ℕ) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ν =
      12 * q * ((1 + 18 * 2 ^ 20 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 80)⁻¹ +
        ν ^ (2⁻¹ : ℝ) := by
  have h : ((2 : ℝ≥0∞) ^ 160)⁻¹ +
      (18 : ℕ) * ((Stopped.limit .standard : ℕ) * ((2 : ℝ≥0∞) ^ 160)⁻¹) =
      ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((18 * 2 ^ 20 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    simp only [Stopped.limit]
    push_cast
    ring
  rw [h, hybTermS_load, sqrt_inv_two_pow_160]

end leanSphincs.QuantumGame.Qrpm.Mass

end
