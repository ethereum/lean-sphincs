module

public import Proof.Qrpm.Parallel.ShortWitness
public import Proof.Quantum.Parallel.Fresh

@[expose] public section

/-!
# Locality of the short event: `h` cells and single-row witnesses

The mixed transition of §5.3 needs two structural facts about the short event, read on the union
`union F D` of a frozen register `F` and the live databases `D` (left biased; the actual hardwired
cells and the memory are not read):

* **`h` locality** (`HCells`): with `k`, `k'` fixed the event is a union of cell events `c z`, and
  `c z` reads only `k`, `k'` and the `h` row at `z`. For `TargetBad6` take
  `cell6 z U = ¬Good6 ∨ (a short tail with final capacity z reaches its target)`
  (`hCells_targetBad6`); `Good6` does not read `h` at all. Unions of such events are such events
  (`HCells.union`).
* **single-row witnesses** (`KWit`, `K'Wit`): a member `U` lists a finite set of `k` (resp. `k'`)
  keys such that changing `U.k` at any other key keeps the member in the event. For `TargetBad6`
  the keys of the fixed witness `wit6` (at most 24, `card_kKeys_wit6_le`); unions take the witness
  of a member event (`KWit.union`).

On the hardwired register (`liveEv F S6 s ↔ union F s.1 ∈ S6`):

* `cellLocal_liveCell`: cell locality of the `h` port (`Quantum.Parallel.CellLocal` with
  `C = compressReg`, `read = hRead`), for every frozen `F`;
* `liveEv_iff_exists_liveCell`: the live event is the union of the live cell events.

A frozen row of `F` masks the live row in the union, so the event never sees a live change below a
frozen row; the actual hardwired cells only enter through the port (they suppress a database
operation), never through the event.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel _root_.Quantum.Sponge.Short

/-! ## Database triples -/

section Dbs

variable {X Z : Type}

/-- Triples with the same `k` and `k'` databases extend each other. -/
theorem extends_of_eq [AddCommGroup Z] {U U' : Dbs X Z} (hk : U.k = U'.k) (hk' : U.k' = U'.k') :
    Extends U U' :=
  ⟨fun x a h ↦ by rw [hk]; exact h, fun x b h ↦ by rw [hk']; exact h⟩

/-- A triple agreeing with `U'` off the `k` key `x` is `U'` with `k` changed at `x`. -/
theorem eq_update_k [DecidableEq X] {U U' : Dbs X Z} (hh : U.h = U'.h) (hk' : U.k' = U'.k')
    {x : X} (hk : ∀ x', x' ≠ x → U.k x' = U'.k x') :
    U = ({ U' with k := Function.update U'.k x (U.k x) } : Dbs X Z) := by
  obtain ⟨h, k, k'⟩ := U
  obtain ⟨h', k₂, k₂'⟩ := U'
  simp only at hh hk' hk ⊢
  subst hh hk'
  congr 1
  funext x'
  by_cases hx : x' = x
  · subst hx
    simp
  · rw [Function.update_of_ne hx, hk x' hx]

/-- A triple agreeing with `U'` off the `k'` key `x` is `U'` with `k'` changed at `x`. -/
theorem eq_update_k' [DecidableEq X] {U U' : Dbs X Z} (hh : U.h = U'.h) (hk : U.k = U'.k)
    {x : X} (hk' : ∀ x', x' ≠ x → U.k' x' = U'.k' x') :
    U = ({ U' with k' := Function.update U'.k' x (U.k' x) } : Dbs X Z) := by
  obtain ⟨h, k, k'⟩ := U
  obtain ⟨h', k₂, k₂'⟩ := U'
  simp only at hh hk' hk ⊢
  subst hh hk
  congr 1
  funext x'
  by_cases hx : x' = x
  · subst hx
    simp
  · rw [Function.update_of_ne hx, hk' x' hx]

/-- An event **decomposed into `h` cells**: membership is a bad cell `z`, and cell `z` reads only
`k`, `k'` and the `h` row at `z`. -/
structure HCells (S6 : Set (Dbs X Z)) (c : Z → Dbs X Z → Prop) : Prop where
  /-- Membership is a bad cell. -/
  mem_iff : ∀ U, U ∈ S6 ↔ ∃ z, c z U
  /-- A cell event reads only `k`, `k'` and its own `h` row. -/
  congr : ∀ z U U', U.k = U'.k → U.k' = U'.k' → U.h z = U'.h z → c z U → c z U'

theorem HCells.congr_iff {S6 : Set (Dbs X Z)} {c : Z → Dbs X Z → Prop} (hS : HCells S6 c) {z : Z}
    {U U' : Dbs X Z} (hk : U.k = U'.k) (hk' : U.k' = U'.k') (hh : U.h z = U'.h z) :
    c z U ↔ c z U' :=
  ⟨hS.congr z U U' hk hk' hh, hS.congr z U' U hk.symm hk'.symm hh.symm⟩

/-- **Unions of cell-decomposed events** are cell-decomposed, cell by cell. -/
theorem HCells.union {S6 S6' : Set (Dbs X Z)} {c c' : Z → Dbs X Z → Prop} (hS : HCells S6 c)
    (hS' : HCells S6' c') : HCells (S6 ∪ S6') fun z U ↦ c z U ∨ c' z U where
  mem_iff U := by
    rw [Set.mem_union, hS.mem_iff, hS'.mem_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨z, hz⟩ ↦ ⟨z, .inl hz⟩) fun ⟨z, hz⟩ ↦ ⟨z, .inr hz⟩,
      fun ⟨z, hz⟩ ↦ hz.elim (fun h ↦ .inl ⟨z, h⟩) fun h ↦ .inr ⟨z, h⟩⟩
  congr z U U' hk hk' hh := Or.imp (hS.congr z U U' hk hk' hh) (hS'.congr z U U' hk hk' hh)

/-- `k` **keys witnessing members**: changing a member at a `k` key off its witness keeps it in
the event. -/
structure KWit [DecidableEq X] (S6 : Set (Dbs X Z)) (wk : Dbs X Z → Finset X) : Prop where
  upd : ∀ U ∈ S6, ∀ x ∉ wk U, ∀ v : Option Z,
    ({ U with k := Function.update U.k x v } : Dbs X Z) ∈ S6

/-- `k'` **keys witnessing members**. -/
structure K'Wit [DecidableEq X] (S6 : Set (Dbs X Z)) (wk : Dbs X Z → Finset X) : Prop where
  upd : ∀ U ∈ S6, ∀ x ∉ wk U, ∀ v : Option Z,
    ({ U with k' := Function.update U.k' x v } : Dbs X Z) ∈ S6

open scoped Classical in
/-- The witness of a union: that of the first event when it holds, else that of the second. -/
noncomputable def witUnion (S6 : Set (Dbs X Z)) (w w' : Dbs X Z → Finset X) (U : Dbs X Z) :
    Finset X :=
  if U ∈ S6 then w U else w' U

theorem card_witUnion_le {S6 : Set (Dbs X Z)} {w w' : Dbs X Z → Finset X} {m : ℕ}
    (hw : ∀ U, (w U).card ≤ m) (hw' : ∀ U, (w' U).card ≤ m) (U : Dbs X Z) :
    (witUnion S6 w w' U).card ≤ m := by
  unfold witUnion
  split_ifs
  exacts [hw U, hw' U]

theorem KWit.union [DecidableEq X] {S6 S6' : Set (Dbs X Z)} {w w' : Dbs X Z → Finset X}
    (h : KWit S6 w) (h' : KWit S6' w') : KWit (S6 ∪ S6') (witUnion S6 w w') where
  upd U hU x hx v := by
    unfold witUnion at hx
    split_ifs at hx with h1
    · exact .inl (h.upd U h1 x hx v)
    · exact .inr (h'.upd U (hU.resolve_left h1) x hx v)

theorem K'Wit.union [DecidableEq X] {S6 S6' : Set (Dbs X Z)} {w w' : Dbs X Z → Finset X}
    (h : K'Wit S6 w) (h' : K'Wit S6' w') : K'Wit (S6 ∪ S6') (witUnion S6 w w') where
  upd U hU x hx v := by
    unfold witUnion at hx
    split_ifs at hx with h1
    · exact .inl (h.upd U h1 x hx v)
    · exact .inr (h'.upd U (hU.resolve_left h1) x hx v)

/-! ### The short target event -/

variable [AddCommGroup X] [AddCommGroup Z] {Y : Type}

/-- **Cell `z` of the short target event**: not short good, or a short tail with final capacity
`z` reaching its target through the `h` row at `z`. -/
def cell6 (π : Equiv.Perm (X × Z)) (out : X → Y) (tgt : List X → Option Y) (z : Z)
    (U : Dbs X Z) : Prop :=
  ¬Good6 π U ∨ ∃ t y xi w, tgt t = some y ∧ t.length ≤ 6 ∧ IsHeadTail π U t z xi ∧
    U.h z = some w ∧ y = out (xi + w)

variable {π : Equiv.Perm (X × Z)} {out : X → Y} {tgt : List X → Option Y}

/-- **`h` locality of the short target event.** -/
theorem hCells_targetBad6 : HCells (TargetBad6 π out tgt) (cell6 π out tgt) where
  mem_iff U := by
    constructor
    · rintro (h | ⟨t, y, ht, ⟨z, xi, w, hh, hw, rfl⟩, hl⟩)
      · exact ⟨0, .inl h⟩
      · exact ⟨z, .inr ⟨t, _, xi, w, ht, hl, hh, hw, rfl⟩⟩
    · rintro ⟨z, h | ⟨t, y, xi, w, ht, hl, hh, hw, rfl⟩⟩
      · exact .inl h
      · exact .inr ⟨t, _, ht, ⟨z, xi, w, hh, hw, rfl⟩, hl⟩
  congr z U U' hk hk' hh := by
    have hE : Extends U' U := extends_of_eq hk.symm hk'.symm
    rintro (h | ⟨t, y, xi, w, ht, hl, hht, hw, rfl⟩)
    · exact .inl fun h' ↦ h (h'.mono hE)
    · exact .inr ⟨t, _, xi, w, ht, hl, hht.mono hE, hh ▸ hw, rfl⟩

/-- The `k` keys of the fixed witness. -/
noncomputable def kWit6 [DecidableEq X] (π : Equiv.Perm (X × Z)) (out : X → Y)
    (tgt : List X → Option Y) (U : Dbs X Z) : Finset X :=
  (kKeys (wit6 π out tgt U)).toFinset

/-- The `k'` keys of the fixed witness. -/
noncomputable def k'Wit6 [DecidableEq X] (π : Equiv.Perm (X × Z)) (out : X → Y)
    (tgt : List X → Option Y) (U : Dbs X Z) : Finset X :=
  (k'Keys (wit6 π out tgt U)).toFinset

theorem card_kWit6_le [DecidableEq X] (U : Dbs X Z) : (kWit6 π out tgt U).card ≤ 24 :=
  (List.toFinset_card_le _).trans kKeys_wit6_length_le

theorem card_k'Wit6_le [DecidableEq X] (U : Dbs X Z) : (k'Wit6 π out tgt U).card ≤ 24 :=
  (List.toFinset_card_le _).trans k'Keys_wit6_length_le

/-- **The `k` rows of the short target event are witnessed by at most 24 keys.** -/
theorem kWit_targetBad6 [DecidableEq X] : KWit (TargetBad6 π out tgt) (kWit6 π out tgt) where
  upd _ hU _ hx v := mem_of_update_k hU (fun h ↦ hx (List.mem_toFinset.mpr h)) v

/-- **The `k'` rows of the short target event are witnessed by at most 24 keys.** -/
theorem k'Wit_targetBad6 [DecidableEq X] : K'Wit (TargetBad6 π out tgt) (k'Wit6 π out tgt) where
  upd _ hU _ hx v := mem_of_update_k' hU (fun h ↦ hx (List.mem_toFinset.mpr h)) v

end Dbs

/-! ## The hardwired register -/

section live

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

theorem union_h (F : Hw X Z) (D : DbReg X Z) : (union F D).h = fun z ↦ (F.1 z).or (D.1 z) := rfl

theorem union_k (F : Hw X Z) (D : DbReg X Z) : (union F D).k = fun x ↦ (F.2.1 x).or (D.2.1 x) :=
  rfl

theorem union_k' (F : Hw X Z) (D : DbReg X Z) :
    (union F D).k' = fun x ↦ (F.2.2 x).or (D.2.2 x) :=
  rfl

/-- The event of the hardwired register read on the union of the frozen register `F` and the live
databases; the actual hardwired cells and the memory are not read. -/
def liveEv (F : Hw X Z) (S6 : Set (Dbs X Z)) (s : HwReg X Z M) : Prop :=
  union F s.1 ∈ S6

/-- Cell `z` of the live event. -/
def liveCell (F : Hw X Z) (c : Z → Dbs X Z → Prop) (z : Z) (s : HwReg X Z M) : Prop :=
  c z (union F s.1)

theorem liveEv_iff_exists_liveCell {S6 : Set (Dbs X Z)} {c : Z → Dbs X Z → Prop}
    (hS : HCells S6 c) (F : Hw X Z) (s : HwReg X Z M) :
    liveEv F S6 s ↔ ∃ z, liveCell F c z s :=
  hS.mem_iff _

variable [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]

/-- **Cell locality of the hardwired `h` port for a cell-decomposed live event**, every frozen
`F`: a nonzero entry at the queried address keeps every other cell event. -/
theorem cellLocal_liveCell {S6 : Set (Dbs X Z)} {c : Z → Dbs X Z → Prop} (hS : HCells S6 c)
    (F : Hw X Z) : CellLocal (compressReg X Z M) hRead (liveCell (M := M) F c) := by
  intro q q' s s' h z hz
  rw [← spongeHardwired_U_h s.2.1 s.2.2] at h
  obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero s.2.1 s.2.2 .h q q' s s' h
  simp only [eraseCell, Prod.mk.injEq] at hD
  obtain ⟨hh, hk, hk'⟩ := hD
  have hz' : s'.1.1 z = s.1.1 z := by
    simpa [Function.update_of_ne hz] using congrFun hh z
  refine hS.congr_iff ?_ ?_ ?_
  · rw [union_k, union_k, hk]
  · rw [union_k', union_k', hk']
  · show (F.1 z).or (s'.1.1 z) = (F.1 z).or (s.1.1 z)
    rw [hz']

end live

end leanSphincs.QuantumGame.Parallel.Qrpm

end
