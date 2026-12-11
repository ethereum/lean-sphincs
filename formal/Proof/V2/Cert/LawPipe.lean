module

public import Proof.V2.Cert.Law
public import Proof.V2.Cert.Round
public import Proof.V2.Lib.StochOrder

@[expose] public section

/-!
# The convolution pipeline dominates (SOUNDNESS-exactlow §6; PHASE2-v2 §2.7)

A sparse law `X : List (ℕ × ℕ)` on the grid `δ` (key `i` at position `i δ`, mass `m / 2^128`) has expectation
`lawExp δ X g = Σ (m / 2^128) g(i δ)`; `LawDom δ X μ` says `X` dominates the law `μ` (`E_μ g ≤ lawExp δ X g` for every
nondecreasing `g`; with `g = 1` this includes total mass `≥ 1`). Then:
- `add`/`mergeAdd`/`shiftScale` with `mulUp`: the partial sum dominates the partial convolution (T2, with masses
  rounded up);
- `carry`, `compact` (round keys up, merge equal keys, carry tiny masses to the next key) and `regrid`
  (`⌈i/2^(GF−G)⌉`) move mass to larger positions on key-sorted laws (T3);
- `runOps_tables`: a run of tables, each ended by `carry` or `compact`, dominates the convolution of their laws;
  `regrid_dom` moves the fine grid to the coarse one.
The glue `lawDom_ofPmf` turns a pointwise pmf bound of a `ℕ`-valued variable into domination of a scaled copy on
rounded-up shifts, and `lawOps_eq` writes the pipeline `lawOps` as such tables.
-/

open ENNReal NNReal

namespace leanSphincs.V2

open Cert

/-! ## Sparse laws -/

/-- `Σ (m / 2^128) g(i δ)` over the atoms `(i, m)` of `X`. -/
noncomputable def lawExp (δ : ℝ) (X : List (ℕ × ℕ)) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (X.map fun a => ENNReal.ofReal (fxR a.2) * g (a.1 * δ)).sum

/-- `X` dominates `μ` on the grid `δ`. -/
def LawDom (δ : ℝ) (X : List (ℕ × ℕ)) (μ : PMF ℝ) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Monotone g → expect μ g ≤ lawExp δ X g

/-- The keys of `X` are nondecreasing. -/
def KeysSorted (X : List (ℕ × ℕ)) : Prop := X.Pairwise fun a b => a.1 ≤ b.1

theorem lawExp_nil (δ : ℝ) (g : ℝ → ℝ≥0∞) : lawExp δ [] g = 0 := by simp [lawExp]

theorem lawExp_cons (δ : ℝ) (a : ℕ × ℕ) (X : List (ℕ × ℕ)) (g : ℝ → ℝ≥0∞) :
    lawExp δ (a :: X) g = ENNReal.ofReal (fxR a.2) * g (a.1 * δ) + lawExp δ X g := by
  simp [lawExp]

theorem ofReal_fxR_add (a b : ℕ) :
    ENNReal.ofReal (fxR (a + b)) = ENNReal.ofReal (fxR a) + ENNReal.ofReal (fxR b) := by
  rw [fxR_add, ENNReal.ofReal_add (fxR_nonneg a) (fxR_nonneg b)]

/-- `lawExp` is additive in the test function. -/
theorem lawExp_add_fun (δ : ℝ) (X : List (ℕ × ℕ)) (f f' : ℝ → ℝ≥0∞) :
    lawExp δ X (fun z => f z + f' z) = lawExp δ X f + lawExp δ X f' := by
  induction X with
  | nil => simp [lawExp_nil]
  | cons a X ih => simp only [lawExp_cons, ih]; ring

theorem lawExp_mono_fun (δ : ℝ) (X : List (ℕ × ℕ)) {f f' : ℝ → ℝ≥0∞} (h : ∀ z, f z ≤ f' z) :
    lawExp δ X f ≤ lawExp δ X f' := by
  induction X with
  | nil => simp [lawExp_nil]
  | cons a X ih => simp only [lawExp_cons]; gcongr; exact h _

/-- A law whose `lawExp` dominates that of a dominating law dominates too. -/
theorem LawDom.mono {δ δ' : ℝ} {X X' : List (ℕ × ℕ)} {μ : PMF ℝ} (hX : LawDom δ X μ)
    (h : ∀ g : ℝ → ℝ≥0∞, Monotone g → lawExp δ X g ≤ lawExp δ' X' g) : LawDom δ' X' μ :=
  fun g hg => (hX g hg).trans (h g hg)

theorem keysSorted_iff (X : List (ℕ × ℕ)) : KeysSorted X ↔ (X.map Prod.fst).Pairwise (· ≤ ·) := by
  simp [KeysSorted, List.pairwise_map]

/-- A list whose keys form a sublist of the keys of a key-sorted list is key-sorted. -/
theorem KeysSorted.of_keys_sublist {X Y : List (ℕ × ℕ)} (hX : KeysSorted X)
    (h : (Y.map Prod.fst).Sublist (X.map Prod.fst)) : KeysSorted Y :=
  (keysSorted_iff Y).2 (((keysSorted_iff X).1 hX).sublist h)

theorem lawExp_groupGo (δ : ℝ) (g : ℝ → ℝ≥0∞) : ∀ (k acc : ℕ) (ys : List (ℕ × ℕ)),
    lawExp δ (groupGo k acc ys) g = ENNReal.ofReal (fxR acc) * g (k * δ) + lawExp δ ys g
  | k, acc, [] => by simp [groupGo, lawExp_cons, lawExp_nil]
  | k, acc, (i, m) :: ys => by
      unfold groupGo
      split_ifs with h
      · subst h
        simp only [lawExp_groupGo, lawExp_cons, ofReal_fxR_add]
        ring
      · simp only [lawExp_cons, lawExp_groupGo]

theorem groupGo_keys_sublist : ∀ (k acc : ℕ) (ys : List (ℕ × ℕ)),
    ((groupGo k acc ys).map Prod.fst).Sublist (k :: ys.map Prod.fst)
  | k, acc, [] => by simp [groupGo]
  | k, acc, (i, m) :: ys => by
      unfold groupGo
      split_ifs with h
      · exact (groupGo_keys_sublist k (acc + m) ys).trans ((List.sublist_cons_self _ _).cons_cons k)
      · simpa using (groupGo_keys_sublist i m ys).cons_cons k

theorem groupKeys_keys_sublist (X : List (ℕ × ℕ)) : ((groupKeys X).map Prod.fst).Sublist (X.map Prod.fst) := by
  match X with
  | [] => simp [groupKeys]
  | (i, m) :: ys => simpa [groupKeys] using groupGo_keys_sublist i m ys

theorem KeysSorted.groupKeys {X : List (ℕ × ℕ)} (hX : KeysSorted X) : KeysSorted (groupKeys X) :=
  hX.of_keys_sublist (groupKeys_keys_sublist X)

theorem lawExp_groupKeys (δ : ℝ) (X : List (ℕ × ℕ)) (g : ℝ → ℝ≥0∞) :
    lawExp δ (groupKeys X) g = lawExp δ X g := by
  match X with
  | [] => rfl
  | (i, m) :: ys => simp [groupKeys, lawExp_groupGo, lawExp_cons]

/-! ## Carry, rounding of keys, compact -/

theorem carryGo_keys_sublist (tiny : ℕ) : ∀ (Y : List (ℕ × ℕ)) (c : ℕ),
    ((carryGo tiny Y c).map Prod.fst).Sublist (Y.map Prod.fst)
  | [], _ => by simp [carryGo]
  | [(i, m)], c => by simp [carryGo]
  | (i, m) :: b :: rest, c => by
      have ih := fun c' => carryGo_keys_sublist tiny (b :: rest) c'
      have hc : carryGo tiny ((i, m) :: b :: rest) c = if m + c < tiny then carryGo tiny (b :: rest) (m + c)
          else (i, m + c) :: carryGo tiny (b :: rest) 0 := rfl
      rw [hc]
      split_ifs
      · exact (ih _).trans (List.sublist_cons_self _ _)
      · exact (ih 0).cons_cons i

theorem KeysSorted.carryGo (tiny : ℕ) {Y : List (ℕ × ℕ)} (hY : KeysSorted Y) (c : ℕ) :
    KeysSorted (carryGo tiny Y c) :=
  hY.of_keys_sublist (carryGo_keys_sublist tiny Y c)

/-- Carrying moves mass to the next (not smaller) key and loses none. -/
theorem lawExp_le_carryGo_cons (tiny : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ≥0∞} (hg : Monotone g) :
    ∀ (i m : ℕ) (rest : List (ℕ × ℕ)) (c : ℕ), KeysSorted ((i, m) :: rest) →
      ENNReal.ofReal (fxR c) * g (i * δ) + lawExp δ ((i, m) :: rest) g ≤
        lawExp δ (carryGo tiny ((i, m) :: rest) c) g
  | i, m, [], c, _ => by
      simp only [carryGo, lawExp_cons, lawExp_nil, ofReal_fxR_add]
      exact le_of_eq (by ring)
  | i, m, (j, m') :: rest, c, hs => by
      have hij : i ≤ j := (List.pairwise_cons.1 hs).1 (j, m') List.mem_cons_self
      have hs' : KeysSorted ((j, m') :: rest) := (List.pairwise_cons.1 hs).2
      have hgij : g (i * δ) ≤ g (j * δ) := hg (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ)
      have hc : carryGo tiny ((i, m) :: (j, m') :: rest) c =
          if m + c < tiny then carryGo tiny ((j, m') :: rest) (m + c)
          else (i, m + c) :: carryGo tiny ((j, m') :: rest) 0 := rfl
      rw [hc]
      split_ifs
      · refine le_trans ?_ (lawExp_le_carryGo_cons tiny hδ hg j m' rest (m + c) hs')
        simp only [lawExp_cons, ofReal_fxR_add]
        have h1 : ENNReal.ofReal (fxR c) * g (i * δ) + ENNReal.ofReal (fxR m) * g (i * δ) ≤
            (ENNReal.ofReal (fxR m) + ENNReal.ofReal (fxR c)) * g (j * δ) := by
          rw [add_mul, add_comm (ENNReal.ofReal (fxR m) * _)]
          gcongr
        calc _ = (ENNReal.ofReal (fxR c) * g (i * δ) + ENNReal.ofReal (fxR m) * g (i * δ)) +
              (ENNReal.ofReal (fxR m') * g (j * δ) + lawExp δ rest g) := by ring
          _ ≤ _ := add_le_add_left h1 _
      · have ih := lawExp_le_carryGo_cons tiny hδ hg j m' rest 0 hs'
        simp only [fxR_zero, ENNReal.ofReal_zero, zero_mul, zero_add] at ih
        calc _ = ENNReal.ofReal (fxR (m + c)) * g (i * δ) + lawExp δ ((j, m') :: rest) g := by
              simp only [lawExp_cons δ (i, m), ofReal_fxR_add]; ring
          _ ≤ ENNReal.ofReal (fxR (m + c)) * g (i * δ) + lawExp δ (carryGo tiny ((j, m') :: rest) 0) g :=
              add_le_add_right ih _
          _ = _ := by rw [lawExp_cons]

theorem lawExp_le_carryGo (tiny : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ≥0∞} (hg : Monotone g)
    {Y : List (ℕ × ℕ)} (hY : KeysSorted Y) : lawExp δ Y g ≤ lawExp δ (carryGo tiny Y 0) g := by
  match Y, hY with
  | [], _ => simp [carryGo]
  | (i, m) :: rest, hY => simpa [fxR_zero] using lawExp_le_carryGo_cons tiny hδ hg i m rest 0 hY

theorem le_headD_dropWhile (i : ℕ) : ∀ L : List ℕ, i ≤ (L.dropWhile (· < i)).headD i
  | [] => by simp
  | h :: t => by
      by_cases hh : h < i
      · simpa [hh] using le_headD_dropWhile i t
      · simp [hh]; omega

theorem headD_le_headD_dropWhile {i y : ℕ} (hiy : i ≤ y) (D : List ℕ) :
    D.headD i ≤ (D.dropWhile (· < y)).headD y := by
  cases D with
  | nil => simpa
  | cons h t =>
    by_cases hh : h < y
    · simpa [hh] using hh.le.trans (le_headD_dropWhile y t)
    · simp [hh]

theorem le_roundKeys (isplit : ℕ) {b : ℕ} :
    ∀ (geo : List ℕ) (Y : List (ℕ × ℕ)), (∀ y ∈ Y, b ≤ y.1) →
      ∀ z ∈ roundKeys isplit geo Y, b ≤ z.1
  | _, [], _ => by simp [roundKeys]
  | geo, (i, m) :: ys, h => by
      have hi : b ≤ i := h (i, m) List.mem_cons_self
      have hys : ∀ y ∈ ys, b ≤ y.1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [roundKeys]
      split_ifs
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hi
        · exact le_roundKeys isplit geo ys hys z hz
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hi.trans (le_headD_dropWhile i geo)
        · exact le_roundKeys isplit _ ys hys z hz

/-- Past `isplit` the grid pointer only advances, so the rounded keys stay above an earlier rounded key `o`. -/
theorem le_roundKeys_of_ptr (isplit : ℕ) : ∀ (Y : List (ℕ × ℕ)) (D : List ℕ) (lb o : ℕ), KeysSorted Y →
    (∀ y ∈ Y, lb ≤ y.1 ∧ isplit < y.1) → (∀ y, lb ≤ y → o ≤ (D.dropWhile (· < y)).headD y) →
    ∀ z ∈ roundKeys isplit D Y, o ≤ z.1
  | [], _, _, _, _, _, _ => by simp [roundKeys]
  | (y, m) :: ys, D, lb, o, hs, hY, hD => by
      have hy := hY (y, m) List.mem_cons_self
      have hsy : ∀ y' ∈ ys, y ≤ y'.1 := (List.pairwise_cons.1 hs).1
      have hs' : KeysSorted ys := (List.pairwise_cons.1 hs).2
      have hy' : ¬ y ≤ isplit := Nat.not_le.2 hy.2
      simp only [roundKeys, hy', ↓reduceIte]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hD y hy.1
      · refine le_roundKeys_of_ptr isplit ys _ y o hs'
          (fun y' hy' => ⟨hsy y' hy', (hY y' (List.mem_cons_of_mem _ hy')).2⟩)
          (fun y' hyy' => (hD y hy.1).trans (headD_le_headD_dropWhile hyy' _)) z hz

theorem KeysSorted.roundKeys (isplit : ℕ) : ∀ (geo : List ℕ) {Y : List (ℕ × ℕ)}, KeysSorted Y →
    KeysSorted (roundKeys isplit geo Y)
  | _, [], _ => by simp [Cert.roundKeys, KeysSorted]
  | geo, (x, m) :: ys, hs => by
      have hsx : ∀ y ∈ ys, x ≤ y.1 := (List.pairwise_cons.1 hs).1
      have hs' : KeysSorted ys := (List.pairwise_cons.1 hs).2
      simp only [Cert.roundKeys]
      split_ifs with hx
      · exact List.pairwise_cons.2 ⟨le_roundKeys isplit geo ys hsx, KeysSorted.roundKeys isplit geo hs'⟩
      · refine List.pairwise_cons.2 ⟨le_roundKeys_of_ptr isplit ys _ x _ hs'
          (fun y hy => ⟨hsx y hy, lt_of_lt_of_le (Nat.lt_of_not_le hx) (hsx y hy)⟩)
          (fun y hxy => headD_le_headD_dropWhile hxy _), KeysSorted.roundKeys isplit _ hs'⟩

theorem lawExp_le_roundKeys (isplit : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ≥0∞} (hg : Monotone g) :
    ∀ (geo : List ℕ) (Y : List (ℕ × ℕ)), lawExp δ Y g ≤ lawExp δ (roundKeys isplit geo Y) g
  | _, [] => by simp [roundKeys]
  | geo, (i, m) :: ys => by
      simp only [roundKeys]
      split_ifs
      · simp only [lawExp_cons]
        gcongr
        exact lawExp_le_roundKeys isplit hδ hg geo ys
      · simp only [lawExp_cons]
        gcongr
        · exact hg (mul_le_mul_of_nonneg_right (by exact_mod_cast le_headD_dropWhile i geo) hδ)
        · exact lawExp_le_roundKeys isplit hδ hg _ ys

theorem KeysSorted.compact (e : LawEnv) {Y : List (ℕ × ℕ)} (hY : KeysSorted Y) : KeysSorted (compact e Y) :=
  ((hY.roundKeys e.isplit e.geo).groupKeys).carryGo e.tiny 0

theorem lawExp_le_compact (e : LawEnv) {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ≥0∞} (hg : Monotone g)
    {Y : List (ℕ × ℕ)} (hY : KeysSorted Y) : lawExp δ Y g ≤ lawExp δ (compact e Y) g := by
  unfold compact
  refine (lawExp_le_roundKeys e.isplit hδ hg e.geo Y).trans ?_
  rw [← lawExp_groupKeys δ (roundKeys e.isplit e.geo Y) g]
  exact lawExp_le_carryGo e.tiny hδ hg (hY.roundKeys e.isplit e.geo).groupKeys

/-! ## Merging and shifted copies -/

theorem lawExp_mergeAdd (δ : ℝ) (g : ℝ → ℝ≥0∞) (A B : List (ℕ × ℕ)) :
    lawExp δ (mergeAdd A B) g = lawExp δ A g + lawExp δ B g := by
  induction A generalizing B with
  | nil => simp [mergeAdd, lawExp_nil]
  | cons x xs ih =>
    show lawExp δ (mergeAddCons x xs (mergeAdd xs) B) g = _
    induction B with
    | nil => simp [mergeAddCons, lawExp_nil]
    | cons y ys ihB =>
      simp only [mergeAddCons]
      split_ifs with h1 h2
      · simp only [lawExp_cons, ih, add_assoc]
      · simp only [lawExp_cons, ihB]; ring
      · have hxy : y.1 = x.1 := by omega
        simp only [lawExp_cons, ih, ofReal_fxR_add, hxy]; ring

theorem le_mergeAdd {b : ℕ} (A B : List (ℕ × ℕ)) (hA : ∀ a ∈ A, b ≤ a.1) (hB : ∀ y ∈ B, b ≤ y.1) :
    ∀ z ∈ mergeAdd A B, b ≤ z.1 := by
  induction A generalizing B with
  | nil => simpa [mergeAdd] using hB
  | cons x xs ih =>
    have hx := hA x List.mem_cons_self
    have hxs : ∀ a ∈ xs, b ≤ a.1 := fun a ha => hA a (List.mem_cons_of_mem _ ha)
    show ∀ z ∈ mergeAddCons x xs (mergeAdd xs) B, b ≤ z.1
    induction B with
    | nil => simpa [mergeAddCons] using hA
    | cons y ys ihB =>
      have hy := hB y List.mem_cons_self
      have hys : ∀ a ∈ ys, b ≤ a.1 := fun a ha => hB a (List.mem_cons_of_mem _ ha)
      simp only [mergeAddCons]
      split_ifs with h1 h2
      · simpa [hx] using ih _ hxs hB
      · simpa [hy] using ihB hys
      · simpa [hx] using ih _ hxs hys

theorem KeysSorted.mergeAdd {A B : List (ℕ × ℕ)} (hA : KeysSorted A) (hB : KeysSorted B) :
    KeysSorted (mergeAdd A B) := by
  induction A generalizing B with
  | nil => simpa [Cert.mergeAdd] using hB
  | cons x xs ih =>
    have hsx : ∀ a ∈ xs, x.1 ≤ a.1 := (List.pairwise_cons.1 hA).1
    have hxs : KeysSorted xs := (List.pairwise_cons.1 hA).2
    show KeysSorted (mergeAddCons x xs (Cert.mergeAdd xs) B)
    induction B with
    | nil => simpa [mergeAddCons] using hA
    | cons y ys ihB =>
      have hsy : ∀ a ∈ ys, y.1 ≤ a.1 := (List.pairwise_cons.1 hB).1
      have hys : KeysSorted ys := (List.pairwise_cons.1 hB).2
      simp only [mergeAddCons]
      split_ifs with h1 h2
      · refine List.pairwise_cons.2 ⟨le_mergeAdd _ _ hsx ?_, ih hxs hB⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h1.le
        · exact h1.le.trans (hsy a ha)
      · refine List.pairwise_cons.2 ⟨le_mergeAdd (x :: xs) ys ?_ hsy, ihB hys⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h2.le
        · exact h2.le.trans (hsx a ha)
      · have hxy : y.1 = x.1 := by omega
        exact List.pairwise_cons.2 ⟨le_mergeAdd _ _ hsx (fun a ha => hxy ▸ hsy a ha), ih hxs hys⟩

theorem shiftScale_eq_map (sh q : ℕ) (X : List (ℕ × ℕ)) :
    shiftScale sh q X = X.map fun a => (a.1 + sh, mulUp a.2 q) := by
  induction X with
  | nil => rfl
  | cons a X ih => obtain ⟨i, p⟩ := a; simp [shiftScale, ih]

theorem KeysSorted.shiftScale (sh q : ℕ) {X : List (ℕ × ℕ)} (hX : KeysSorted X) :
    KeysSorted (shiftScale sh q X) := by
  rw [shiftScale_eq_map]
  exact List.pairwise_map.2 (hX.imp fun h => Nat.add_le_add_right h sh)

/-- The shifted copy rounds every mass up:
`Σ_x (q/2^128)(m_x/2^128) g((i_x + sh) δ) ≤ lawExp (shiftScale sh q X)`. -/
theorem lawExp_le_shiftScale (δ : ℝ) (g : ℝ → ℝ≥0∞) (sh q : ℕ) (X : List (ℕ × ℕ)) :
    lawExp δ X (fun z => ENNReal.ofReal (fxR q) * g (z + sh * δ)) ≤ lawExp δ (shiftScale sh q X) g := by
  induction X with
  | nil => simp [lawExp_nil, shiftScale]
  | cons a X ih =>
    obtain ⟨i, p⟩ := a
    simp only [shiftScale, lawExp_cons]
    refine add_le_add ?_ ih
    have hc : ((i + sh : ℕ) : ℝ) * δ = i * δ + sh * δ := by push_cast; ring
    rw [← mul_assoc, ← ENNReal.ofReal_mul (fxR_nonneg p), hc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_fxR_mulUp p q)) le_rfl

/-- The double sum of the adds of a table `T` against `X`. -/
theorem lawExp_lawExp (δ : ℝ) (X T : List (ℕ × ℕ)) (g : ℝ → ℝ≥0∞) :
    lawExp δ X (fun z => lawExp δ T fun y => g (z + y)) =
      (T.map fun t => lawExp δ X fun z => ENNReal.ofReal (fxR t.2) * g (z + t.1 * δ)).sum := by
  induction T with
  | nil => simp only [lawExp_nil, List.map_nil, List.sum_nil]; induction X with
    | nil => rfl
    | cons a X ih => simp [lawExp_cons, ih]
  | cons t T ih => simp only [lawExp_cons, List.map_cons, List.sum_cons, lawExp_add_fun, ih]

/-! ## One table and a run of tables -/

/-- The operations of one table `T` of shifts and masses, ended by `fin`. -/
def tableOps (T : List (ℕ × ℕ)) (fin : LawOp) : List LawOp := T.map (fun x => LawOp.add x.1 x.2) ++ [fin]

/-- The adds of a table `T` from `⟨X, Y⟩` keep `X`, keep `Y` key-sorted, and add to `lawExp Y` at least the double
sum `Σ_{(sh, q) ∈ T} Σ_{x ∈ X} (q/2^128)(m_x/2^128) g((i_x + sh) δ)`. -/
theorem runOps_adds (e : LawEnv) (δ : ℝ) {X : List (ℕ × ℕ)} (hXs : KeysSorted X) :
    ∀ (T Y : List (ℕ × ℕ)), KeysSorted Y →
      (runOps e (T.map fun x => LawOp.add x.1 x.2) ⟨X, Y⟩).X = X ∧
      KeysSorted (runOps e (T.map fun x => LawOp.add x.1 x.2) ⟨X, Y⟩).Y ∧
      ∀ g : ℝ → ℝ≥0∞, lawExp δ Y g +
          (T.map fun t => lawExp δ X fun z => ENNReal.ofReal (fxR t.2) * g (z + t.1 * δ)).sum ≤
        lawExp δ (runOps e (T.map fun x => LawOp.add x.1 x.2) ⟨X, Y⟩).Y g
  | [], Y, hY => ⟨rfl, hY, fun g => by simp [runOps]⟩
  | t :: T, Y, hY => by
      have h := runOps_adds e δ hXs T (mergeAdd Y (shiftScale t.1 t.2 X)) (hY.mergeAdd (hXs.shiftScale _ _))
      have hr : runOps e ((t :: T).map fun x => LawOp.add x.1 x.2) ⟨X, Y⟩ =
          runOps e (T.map fun x => LawOp.add x.1 x.2) ⟨X, mergeAdd Y (shiftScale t.1 t.2 X)⟩ := rfl
      rw [hr]
      refine ⟨h.1, h.2.1, fun g => le_trans ?_ (h.2.2 g)⟩
      rw [List.map_cons, List.sum_cons, lawExp_mergeAdd, ← add_assoc]
      gcongr
      exact lawExp_le_shiftScale δ g t.1 t.2 X

/-- **One table** (SOUNDNESS-exactlow §6): the adds build the convolution of `X` with `T` (masses `mulUp`), and the
finisher (`carry` or `compact`) moves mass up on the key-sorted result. -/
theorem runOps_table (e : LawEnv) {δ : ℝ} (hδ : 0 ≤ δ) {fin : LawOp} (hfin : fin = .carry ∨ fin = .compact)
    {X T : List (ℕ × ℕ)} {μ ν : PMF ℝ} (hX : LawDom δ X μ) (hXs : KeysSorted X) (hT : LawDom δ T ν) :
    (runOps e (tableOps T fin) ⟨X, []⟩).Y = [] ∧ KeysSorted (runOps e (tableOps T fin) ⟨X, []⟩).X ∧
      LawDom δ (runOps e (tableOps T fin) ⟨X, []⟩).X (conv μ ν) := by
  obtain ⟨-, hYs, hY⟩ := runOps_adds e δ hXs T [] List.Pairwise.nil
  have hr : runOps e (tableOps T fin) ⟨X, []⟩ =
      applyOp e (runOps e (T.map fun x => LawOp.add x.1 x.2) ⟨X, []⟩) fin := by
    rw [tableOps, runOps_append]; rfl
  set Y := (runOps e (T.map fun x => LawOp.add x.1 x.2) ⟨X, []⟩).Y
  have hdom : ∀ g : ℝ → ℝ≥0∞, Monotone g → expect (conv μ ν) g ≤ lawExp δ Y g := by
    intro g hg
    rw [expect_conv]
    refine (hX _ fun a b hab => expect_mono ν fun y => hg (add_le_add_left hab y)).trans ?_
    refine (lawExp_mono_fun δ X fun z => hT (fun y => g (z + y)) fun a b hab => hg (add_le_add_right hab z)).trans ?_
    rw [lawExp_lawExp]
    simpa [lawExp_nil] using hY g
  rw [hr]
  rcases hfin with rfl | rfl
  · exact ⟨rfl, hYs.carryGo e.tiny 0, fun g hg => (hdom g hg).trans (lawExp_le_carryGo e.tiny hδ hg hYs)⟩
  · exact ⟨rfl, hYs.compact e, fun g hg => (hdom g hg).trans (lawExp_le_compact e hδ hg hYs)⟩

/-- **A run of tables**: by induction from `runOps_table`. -/
theorem runOps_tables (e : LawEnv) {δ : ℝ} (hδ : 0 ≤ δ) {fin : LawOp} (hfin : fin = .carry ∨ fin = .compact)
    (Ts : List (List (ℕ × ℕ) × PMF ℝ)) {X : List (ℕ × ℕ)} {μ : PMF ℝ} (hX : LawDom δ X μ) (hXs : KeysSorted X)
    (hT : ∀ p ∈ Ts, LawDom δ p.1 p.2) :
    (runOps e (Ts.flatMap fun p => tableOps p.1 fin) ⟨X, []⟩).Y = [] ∧
      KeysSorted (runOps e (Ts.flatMap fun p => tableOps p.1 fin) ⟨X, []⟩).X ∧
      LawDom δ (runOps e (Ts.flatMap fun p => tableOps p.1 fin) ⟨X, []⟩).X
        (Ts.foldl (fun acc p => conv acc p.2) μ) := by
  induction Ts generalizing X μ with
  | nil => exact ⟨rfl, hXs, hX⟩
  | cons p Ts ih =>
    obtain ⟨h1, h2, h3⟩ := runOps_table e hδ hfin hX hXs (hT p List.mem_cons_self)
    have hS : runOps e (tableOps p.1 fin) ⟨X, []⟩ = ⟨(runOps e (tableOps p.1 fin) ⟨X, []⟩).X, []⟩ := by
      generalize runOps e (tableOps p.1 fin) ⟨X, []⟩ = S at h1 ⊢
      cases S; simp_all
    rw [List.flatMap_cons, runOps_append, hS, List.foldl_cons]
    exact ih h3 h2 fun q hq => hT q (List.mem_cons_of_mem _ hq)

/-- **Fine → coarse** (SOUNDNESS-exactlow §6): `regrid` then `compact` keeps domination, from the grid
`2^-(G + dG)` to `2^-G`. -/
theorem regrid_dom (e : LawEnv) (G : ℕ) {X : List (ℕ × ℕ)} {μ : PMF ℝ}
    (hX : LawDom ((2 : ℝ) ^ (G + e.dG))⁻¹ X μ) (hXs : KeysSorted X) :
    (applyOp e ⟨X, []⟩ .regrid).Y = [] ∧ KeysSorted (applyOp e ⟨X, []⟩ .regrid).X ∧
      LawDom ((2 : ℝ) ^ G)⁻¹ (applyOp e ⟨X, []⟩ .regrid).X μ := by
  have hδ : (0 : ℝ) ≤ ((2 : ℝ) ^ G)⁻¹ := by positivity
  set Xm := X.map fun (a : ℕ × ℕ) => (cdiv a.1 (2 ^ e.dG), a.2) with hXm
  have hreg : regrid e.dG X = groupKeys Xm := by
    unfold regrid; congr 1
  have hXms : KeysSorted Xm := List.pairwise_map.2 (hXs.imp fun {a b} h => by
    show (a.1 + 2 ^ e.dG - 1) / 2 ^ e.dG ≤ (b.1 + 2 ^ e.dG - 1) / 2 ^ e.dG
    exact Nat.div_le_div_right (by omega))
  have hpos : (0 : ℕ) < 2 ^ e.dG := by positivity
  have hle : ∀ g : ℝ → ℝ≥0∞, Monotone g →
      lawExp ((2 : ℝ) ^ (G + e.dG))⁻¹ X g ≤ lawExp ((2 : ℝ) ^ G)⁻¹ Xm g := by
    intro g hg
    rw [hXm]
    clear hXm hreg hXms hX hXs
    induction X with
    | nil => simp [lawExp_nil]
    | cons a X ih =>
      simp only [List.map_cons, lawExp_cons]
      gcongr
      apply hg
      have h1 := le_natCast_ceilDiv a.1 hpos
      have h2 : (a.1 : ℝ) * ((2 : ℝ) ^ (G + e.dG))⁻¹ =
          (a.1 : ℝ) / ((2 ^ e.dG : ℕ) : ℝ) * ((2 : ℝ) ^ G)⁻¹ := by
        push_cast; rw [pow_add]; field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 hδ
  refine ⟨rfl, ?_, ?_⟩
  · show KeysSorted (compact e (regrid e.dG X))
    rw [hreg]; exact hXms.groupKeys.compact e
  · show LawDom _ (compact e (regrid e.dG X)) μ
    rw [hreg]
    refine hX.mono fun g hg => (hle g hg).trans ?_
    rw [← lawExp_groupKeys _ Xm g]
    exact lawExp_le_compact e hδ hg hXms.groupKeys

/-! ## Tables from pointwise pmf bounds -/

/-- **A pointwise pmf bound dominates** (SOUNDNESS-exactlow §6, "pointwise pmf domination implies tail
domination", and shift aggregation): if `K ∼ κ` takes values in `[lo, lo + n)` with `P(K = lo + j) ≤ pm_j / 2^128`,
and `v (lo + j) ≤ sh_j δ`, then the atoms `(sh_j, pm_j)` dominate the law of `v K`. -/
theorem lawExp_zipIdx_gen (δ : ℝ) (g : ℝ → ℝ≥0∞) (sh : ℕ → ℕ) : ∀ (l : List ℕ) (k : ℕ),
    lawExp δ ((l.zipIdx k).map fun x => (sh x.2, x.1)) g =
      ∑ j ∈ Finset.range l.length, ENNReal.ofReal (fxR (l.getD j 0)) * g (sh (k + j) * δ)
  | [], _ => by simp [lawExp_nil]
  | a :: l, k => by
      rw [List.zipIdx_cons, List.map_cons, lawExp_cons, lawExp_zipIdx_gen δ g sh l (k + 1), List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = k + (j + 1) by omega]

theorem lawExp_zipIdx (δ : ℝ) (g : ℝ → ℝ≥0∞) (sh : ℕ → ℕ) (l : List ℕ) :
    lawExp δ (l.zipIdx.map fun x => (sh x.2, x.1)) g =
      ∑ j ∈ Finset.range l.length, ENNReal.ofReal (fxR (l.getD j 0)) * g (sh j * δ) := by
  simpa using lawExp_zipIdx_gen δ g sh l 0

theorem lawDom_ofPmf (κ : PMF ℕ) (lo n : ℕ) (pm : List ℕ) (hlen : pm.length = n)
    (hsupp : ∀ k ∈ κ.support, lo ≤ k ∧ k < lo + n)
    (hpm : ∀ j < n, κ (lo + j) ≤ ENNReal.ofReal (fxR (pm.getD j 0)))
    {v δ : ℝ} (hv : 0 ≤ v) (sh : ℕ → ℕ) (hsh : ∀ j < n, v * (lo + j : ℕ) ≤ sh j * δ) :
    LawDom δ (pm.zipIdx.map fun x => (sh x.2, x.1)) (κ.map fun k => v * (k : ℝ)) := by
  intro g hg
  have hE : expect (κ.map fun k => v * (k : ℝ)) g = ∑' k : ℕ, κ k * g (v * k) := by
    rw [expect_map]
    show expect (κ.bind fun a => PMF.pure (a : ℝ)) _ = _
    rw [expect_bind]
    simp only [expect_pure]
    rfl
  rw [hE, lawExp_zipIdx, hlen]
  rw [tsum_eq_sum (s := Finset.Ico lo (lo + n)) fun k hk => ?_, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j < n := Finset.mem_range.1 hj
    exact mul_le_mul' (hpm j hj') (hg (by simpa using hsh j hj'))
  · by_contra h
    exact hk (Finset.mem_Ico.2 (hsupp k ((PMF.mem_support_iff κ k).2 (left_ne_zero_of_mul h))))

/-- Dropping atoms of mass `0` does not change `lawExp`. -/
theorem lawExp_filterMap_ne_zero (δ : ℝ) (X : List (ℕ × ℕ)) (g : ℝ → ℝ≥0∞) :
    lawExp δ (X.filterMap fun x => if x.2 = 0 then none else some x) g = lawExp δ X g := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    by_cases ha : a.2 = 0
    · simp [ha, ih, lawExp_cons, fxR_zero]
    · simp [ha, ih, lawExp_cons]

/-! ## The pipeline as tables -/

/-- The shifts and masses of one high class: `(⌈prod k / 2^(44−G)⌉, pm_k)` for the nonzero entries. -/
def highTable (G : ℕ) (cl : LoadClass) (pm : List ℕ) : List (ℕ × ℕ) :=
  pm.zipIdx.filterMap fun x => if x.1 = 0 then none else some (cdiv (cl.prod * x.2) (2 ^ (44 - G)), x.1)

theorem highOps_eq (G : ℕ) (cl : LoadClass) (pm : List ℕ) :
    highOps G cl pm = tableOps (highTable G cl pm) .compact := by
  unfold highOps tableOps highTable
  rw [List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun x _ => ?_
  obtain ⟨q, k⟩ := x
  by_cases hq : q = 0 <;> simp [hq]

theorem exactOps_eq (tbl : List (ℕ × ℕ)) : exactOps tbl = tableOps tbl .carry := rfl

/-- **`lawOps` as two runs of tables around `regrid`.** -/
theorem lawOps_eq (s : Statement) (windows : List (ℕ × ℕ)) (kmax : List ℕ) :
    lawOps s windows kmax =
      ((exactClasses s (lawCoeffs s)).zip windows).flatMap (fun x =>
          tableOps (exactTable s.GF x.1 x.2.1 (windowPm x.1.mu x.2.1 x.2.2).1) .carry) ++ [.regrid] ++
        ((highClasses s (lawCoeffs s)).zip kmax).flatMap fun x =>
          tableOps (highTable s.G x.1 (poisTable x.1.mu x.2).1) .compact := by
  dsimp only [lawOps]
  simp only [exactOps_eq, highOps_eq]

end leanSphincs.V2
