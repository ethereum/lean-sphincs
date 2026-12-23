module

public import Proof.Qrpm.Assembly.SingleSources
public import Proof.Qrpm.Assembly.MassSourcesWeighted

@[expose] public section

/-!
# Single sources with a capacity load depending on the context

`singleSources` asks injective cells on the good condition and charges `β` per cell. Here the
capacity cells may have load up to `load g` at the context `g` (injective block and rate cells as
before), and a cell is charged `load (ctx w) · β` at the hidden values `w` (`singleSourcesW`):
`load` is one on most contexts, so the average charge stays close to `β`.

* `sum_cellSrc_le_at`: `sum_cellSrc_le` with the load asked at the context of `v` only.
-/

namespace leanSphincs.QuantumGame.Qrpm.Mass

open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

section cellSrc

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] {γ : Type}
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)]
  (srcs : Lab → Finset Sv) (bad : Lab → (s : Sv) → Finset (Dv s)) (good : γ → Prop)
  [DecidablePred good] (ctx : ((s : Sv) → Dv s) → γ) {C : Type} [DecidableEq C]
  (c : γ → Lab → C)

/-- **A cell weighs at most its load at `v` times the label weight**: `sum_cellSrc_le` with the
load asked at the context of `v` only. -/
theorem sum_cellSrc_le_at (v : (s : Sv) → Dv s) (n : ℕ)
    (hload : good (ctx v) → ∀ y, (Finset.univ.filter fun ℓ ↦ c (ctx v) ℓ = y).card ≤ n)
    (β : ℝ≥0∞)
    (hβ : ∀ ℓ, ∑ s ∈ srcs ℓ, ((bad ℓ s).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ β)
    (y : C) :
    ∑ s, ((cellSrc srcs bad good ctx c y s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤
      n * β := by
  classical
  let good' : γ → Prop := fun g ↦ good g ∧ g = ctx v
  have he : ∀ s, cellSrc srcs bad good ctx c y s v = cellSrc srcs bad good' ctx c y s v := by
    intro s
    unfold cellSrc
    by_cases hg : good (ctx v)
    · simp only [hg, good', and_self, ↓reduceIte]
    · simp only [hg, good', false_and, ↓reduceIte]
  simp only [he]
  exact sum_cellSrc_le srcs bad good' ctx c n (fun g hg ↦ hg.2 ▸ hload (hg.2 ▸ hg.1)) β hβ y v

end cellSrc

variable {X Z Lab γ S M : Type} [Fintype Lab] [DecidableEq Lab] [DecidableEq X] [DecidableEq Z]
  [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]

/-- **Single sources at a context-dependent capacity load**: as `singleSources`, with the capacity
cells of load at most `load g ≥ 1` on the good condition, charged `load (ctx w) · β`. -/
noncomputable def singleSourcesW (cells : LabCells X Z Lab γ) (src : Lab → S)
    (bad : Lab → (s : S) → Finset (D s)) (good : γ → Prop) [DecidablePred good]
    (ctx : ((s : S) → D s) → γ) (hctx : ∀ l w (x : D (src l)), ctx (Function.update w (src l) x) = ctx w)
    (load : γ → ℕ) (hload1 : ∀ g, 1 ≤ load g)
    (hcap : ∀ g, good g → ∀ z, (Finset.univ.filter fun l ↦ cells.capZ g l = z).card ≤ load g)
    (hi : ∀ g, good g → Function.Injective (cells.blkX g) ∧ Function.Injective (cells.rateX g))
    (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X)
    (hz : ∀ w z r, inv w r → z ∈ H w → r.2.1.1 z = none → good (ctx w) ∧
      ∃ l, cells.capZ (ctx w) l = z ∧ src l ∉ r.2.2.1 ∧ w (src l) ∈ bad l (src l))
    (hx : ∀ w x r, inv w r → x ∈ K w → r.2.1.2.1 x = none → good (ctx w) ∧
      ∃ l, cells.blkX (ctx w) l = x ∧ src l ∉ r.2.2.1 ∧ w (src l) ∈ bad l (src l))
    (hx' : ∀ w x r, inv w r → x ∈ K' w → r.2.1.2.2 x = none → good (ctx w) ∧
      ∃ l, cells.rateX (ctx w) l = x ∧ src l ∉ r.2.2.1 ∧ w (src l) ∈ bad l (src l))
    (β : ℝ≥0∞) (hβ : ∀ l s, ((bad l s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ β) :
    SourcesW X Z S M S D (fun r ↦ r.2.2.1) inv H K K' fun w ↦ (load (ctx w) : ℝ≥0∞) * β := by
  let tags := fun l ↦ ({src l} : Finset S)
  have hu : ∀ l s w (x : D s), s ∈ tags l → ctx (Function.update w s x) = ctx w := by
    intro l s w x hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact hctx l w x
  have hb : ∀ l, ∑ s ∈ tags l, ((bad l s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ β :=
    fun l ↦ by rw [show tags l = {src l} from rfl, Finset.sum_singleton]; exact hβ _ _
  have h1 : ∀ w, β ≤ (load (ctx w) : ℝ≥0∞) * β := fun w ↦
    le_mul_of_one_le_left zero_le (by exact_mod_cast hload1 _)
  refine { sh := fun _ _ ↦ Finset.univ, sk := fun _ _ ↦ Finset.univ, sk' := fun _ _ ↦ Finset.univ
           Fh := fun z _ ↦ cellSrc tags bad good ctx cells.capZ z
           Fk := fun x _ ↦ cellSrc tags bad good ctx cells.blkX x
           Fk' := fun x _ ↦ cellSrc tags bad good ctx cells.rateX x
           hFh := fun z _ ↦ cellSrc_update tags bad good ctx cells.capZ hu z
           hFk := fun x _ ↦ cellSrc_update tags bad good ctx cells.blkX hu x
           hFk' := fun x _ ↦ cellSrc_update tags bad good ctx cells.rateX hu x
           hh := ?_, hk := ?_, hk' := ?_, hκh := ?_, hκk := ?_, hκk' := ?_ }
  · intro w z r h hc hn
    obtain ⟨hg,l,hl,ha,hm⟩ := hz w z r h hc hn
    exact ⟨_, Finset.mem_univ _, ha, mem_cellSrc tags bad good ctx cells.capZ hg hl
      (Finset.mem_singleton_self _) hm⟩
  · intro w x r h hc hn
    obtain ⟨hg,l,hl,ha,hm⟩ := hx w x r h hc hn
    exact ⟨_, Finset.mem_univ _, ha, mem_cellSrc tags bad good ctx cells.blkX hg hl
      (Finset.mem_singleton_self _) hm⟩
  · intro w x r h hc hn
    obtain ⟨hg,l,hl,ha,hm⟩ := hx' w x r h hc hn
    exact ⟨_, Finset.mem_univ _, ha, mem_cellSrc tags bad good ctx cells.rateX hg hl
      (Finset.mem_singleton_self _) hm⟩
  · exact fun z _ w ↦ sum_cellSrc_le_at tags bad good ctx cells.capZ w (load (ctx w))
      (fun hg ↦ hcap _ hg) β hb z
  · exact fun x _ w ↦ (sum_cellSrc_le_at tags bad good ctx cells.blkX w 1
      (fun hg ↦ card_filter_le_one_of_injective (hi _ hg).1) β hb x).trans_eq
        (by simp) |>.trans (h1 w)
  · exact fun x _ w ↦ (sum_cellSrc_le_at tags bad good ctx cells.rateX w 1
      (fun hg ↦ card_filter_le_one_of_injective (hi _ hg).2) β hb x).trans_eq
        (by simp) |>.trans (h1 w)

end leanSphincs.QuantumGame.Qrpm.Mass

end
