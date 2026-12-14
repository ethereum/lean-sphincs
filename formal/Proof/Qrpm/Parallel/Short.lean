module

public import Proof.Quantum.Sponge.Target

@[expose] public section

/-!
# The short sponge event: tails of at most six rounds

The parallel QRPM transition separates `h` from the nonlocal capacity event and charges the `k`,
`k'` groups through a small positive witness. It needs an event that only looks at short tails:

* `Tail6 π D t z`: `t` is a tail of `z` (`IsTail`) of length at most six;
* `IP6 π D`: the intermediate pairs `π (xp, zp + D.k xp)` of predecessors `zp` with a tail of length
  **less than** six;
* `Good6 π D`: equal capacities have equal short tails (the empty tail included) and `IP6` points
  of equal rate are equal;
* `Reach6 π D out t y`: `t` reaches `y` (`Reaches`: the last intermediate rate plus the `h` row at
  the last capacity) and has length at most six;
* `TargetBad6 π out tgt`: failure of `Good6` or a short reach of a tail's own target.

This is a new event, not a restatement of `Good` / `TargetBad`: it only implies them
(`targetBad6_subset`).
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge

variable {X Z Y : Type} [AddCommGroup Z]

/-- A tail of length at most six. -/
def Tail6 (π : Equiv.Perm (X × Z)) (D : Dbs X Z) (t : List X) (z : Z) : Prop :=
  IsTail π D t z ∧ t.length ≤ 6

/-- The intermediate pairs of predecessors with a tail of length less than six. -/
def IP6 (π : Equiv.Perm (X × Z)) (D : Dbs X Z) : Set (X × Z) :=
  {s | ∃ t zp xp a, IsTail π D t zp ∧ t.length < 6 ∧ D.k xp = some a ∧ π (xp, zp + a) = s}

/-- **Short good databases**: equal capacities have equal short tails, and short intermediate pairs
of equal rate are equal. -/
def Good6 (π : Equiv.Perm (X × Z)) (D : Dbs X Z) : Prop :=
  (∀ z t t', Tail6 π D t z → Tail6 π D t' z → t = t') ∧
    ∀ s ∈ IP6 π D, ∀ s' ∈ IP6 π D, s.1 = s'.1 → s = s'

section Defs

variable [AddCommGroup X]

/-- A short reach: `t` (of length at most six) outputs `y`. -/
def Reach6 (π : Equiv.Perm (X × Z)) (D : Dbs X Z) (out : X → Y) (t : List X) (y : Y) : Prop :=
  Reaches π D out t y ∧ t.length ≤ 6

/-- **The short target event**: not `Good6`, or a short tail reaching its own target. -/
def TargetBad6 (π : Equiv.Perm (X × Z)) (out : X → Y) (tgt : List X → Option Y) :
    Set (Dbs X Z) :=
  {D | ¬Good6 π D ∨ ∃ t y, tgt t = some y ∧ Reach6 π D out t y}

end Defs

/-! ## Short tails and intermediate pairs -/

section Tails

variable {π : Equiv.Perm (X × Z)} {D D' : Dbs X Z}

theorem Tail6.isTail {t : List X} {z : Z} (h : Tail6 π D t z) : IsTail π D t z := h.1

theorem Tail6.length_le {t : List X} {z : Z} (h : Tail6 π D t z) : t.length ≤ 6 := h.2

theorem tail6_nil : Tail6 π D [] 0 := ⟨.nil, by simp⟩

theorem Tail6.mono (hE : Extends D D') {t : List X} {z : Z} (h : Tail6 π D' t z) :
    Tail6 π D t z :=
  ⟨h.1.mono hE, h.2⟩

/-- A short tail reaches one capacity. -/
theorem Tail6.unique {t : List X} {z z' : Z} (h : Tail6 π D t z) (h' : Tail6 π D t z') : z = z' :=
  h.1.unique h'.1

theorem IP6_subset_IP : IP6 π D ⊆ IP π D := by
  rintro s ⟨t, zp, xp, a, ht, -, hk, rfl⟩
  exact ⟨xp, zp, a, ⟨t, ht⟩, hk, rfl⟩

theorem IP6_mono (hE : Extends D D') : IP6 π D' ⊆ IP6 π D := by
  rintro s ⟨t, zp, xp, a, ht, hl, hk, rfl⟩
  exact ⟨t, zp, xp, a, ht.mono hE, hl, hE.1 _ _ hk, rfl⟩

/-- The intermediate pair of a round from a short tail of length less than six. -/
theorem mem_IP6 {t : List X} {zp : Z} {xp : X} {a : Z} (ht : IsTail π D t zp) (hl : t.length < 6)
    (hk : D.k xp = some a) : π (xp, zp + a) ∈ IP6 π D :=
  ⟨t, zp, xp, a, ht, hl, hk, rfl⟩

/-- A short tail is empty, reaching `0`, or ends at `zi + D.k' xi` for a short intermediate pair
`(xi, zi)`. -/
theorem Tail6.eq_nil_or {t : List X} {z : Z} (h : Tail6 π D t z) :
    (t = [] ∧ z = 0) ∨ ∃ xi zi b, (xi, zi) ∈ IP6 π D ∧ D.k' xi = some b ∧ z = zi + b := by
  obtain ⟨h, hl⟩ := h
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc ht hk hπ hk' =>
    rw [List.length_append, List.length_singleton] at hl
    exact .inr ⟨_, _, _, ⟨_, _, _, _, ht, by omega, hk, hπ⟩, hk', rfl⟩

/-- A good database is short good. -/
theorem _root_.Quantum.Sponge.Good.good6 (h : Good π D) : Good6 π D :=
  ⟨fun z t t' ht ht' ↦ h.1 z t t' ht.1 ht'.1,
    fun s hs s' hs' e ↦ h.2 s (IP6_subset_IP hs) s' (IP6_subset_IP hs') e⟩

/-- A database contained in a short good database is short good. -/
theorem Good6.mono (hE : Extends D D') (h : Good6 π D) : Good6 π D' :=
  ⟨fun z t t' ht ht' ↦ h.1 z t t' (ht.mono hE) (ht'.mono hE),
    fun _ hs _ hs' e ↦ h.2 _ (IP6_mono hE hs) _ (IP6_mono hE hs') e⟩

/-- Updates of `D.h` never matter for short goodness. -/
theorem good6_update_h_iff (hdb : Database Z X) : Good6 π { D with h := hdb } ↔ Good6 π D :=
  ⟨Good6.mono ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, Good6.mono ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩⟩

theorem Good6.tail6_unique (hG : Good6 π D) {t t' : List X} {z : Z} (h : Tail6 π D t z)
    (h' : Tail6 π D t' z) : t = t' :=
  hG.1 z t t' h h'

/-- In a short good database the only short tail of `0` is the empty one. -/
theorem Good6.eq_nil_of_zero (hG : Good6 π D) {t : List X} (h : Tail6 π D t 0) : t = [] :=
  hG.tail6_unique h tail6_nil

theorem Good6.ip6_unique (hG : Good6 π D) {xi : X} {zi zi' : Z} (h : (xi, zi) ∈ IP6 π D)
    (h' : (xi, zi') ∈ IP6 π D) : zi = zi' :=
  congrArg Prod.snd (hG.2 _ h _ h' rfl)

/-- **Not short good** from two distinct short tails of one capacity. -/
theorem not_good6_of_tails {t t' : List X} {z : Z} (h : Tail6 π D t z) (h' : Tail6 π D t' z)
    (hne : t ≠ t') : ¬Good6 π D :=
  fun hG ↦ hne (hG.tail6_unique h h')

/-- **Not short good** from two distinct short intermediate pairs of one rate. -/
theorem not_good6_of_ip6 {s s' : X × Z} (h : s ∈ IP6 π D) (h' : s' ∈ IP6 π D) (he : s.1 = s'.1)
    (hne : s ≠ s') : ¬Good6 π D :=
  fun hG ↦ hne (hG.2 s h s' h' he)

end Tails

/-! ## Counting short tails and short intermediate pairs -/

section Count

open Finset

variable {π : Equiv.Perm (X × Z)} {D : Dbs X Z}

open Classical in
/-- The capacities with a short tail. -/
noncomputable def tail6Finset [Fintype Z] (π : Equiv.Perm (X × Z)) (D : Dbs X Z) : Finset Z :=
  univ.filter fun z ↦ ∃ t, Tail6 π D t z

@[simp] theorem mem_tail6Finset [Fintype Z] {z : Z} :
    z ∈ tail6Finset π D ↔ ∃ t, Tail6 π D t z := by
  simp [tail6Finset]

open Classical in
/-- The short intermediate pairs. -/
noncomputable def ip6Finset [Fintype X] [Fintype Z] (π : Equiv.Perm (X × Z)) (D : Dbs X Z) :
    Finset (X × Z) :=
  univ.filter (· ∈ IP6 π D)

@[simp] theorem mem_ip6Finset [Fintype X] [Fintype Z] {s : X × Z} :
    s ∈ ip6Finset π D ↔ s ∈ IP6 π D := by
  simp [ip6Finset]

/-- **At most `|D.k'| + 1` capacities have a short tail** in a short good database: apart from
`0`, each ends at the unique short intermediate pair of the rate of its final `k'` row. -/
theorem card_tail6Finset_le [Fintype X] [Fintype Z] (hD : Good6 π D) :
    #(tail6Finset π D) ≤ D.k'.size + 1 := by
  classical
  let g : X → Z := fun xi ↦
    if h : ∃ p : Z × Z, (xi, p.1) ∈ IP6 π D ∧ D.k' xi = some p.2 then h.choose.1 + h.choose.2
    else 0
  have hsub : tail6Finset π D ⊆ insert 0 ((univ.filter fun xi ↦ (D.k' xi).isSome).image g) := by
    intro z hz
    obtain ⟨t, ht⟩ := mem_tail6Finset.1 hz
    rcases ht.eq_nil_or with ⟨-, rfl⟩ | ⟨xi, zi, b, hip, hb, rfl⟩
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.2 ⟨xi, mem_filter.2 ⟨mem_univ _, by simp [hb]⟩, ?_⟩)
      have h : ∃ p : Z × Z, (xi, p.1) ∈ IP6 π D ∧ D.k' xi = some p.2 := ⟨(zi, b), hip, hb⟩
      have hp : h.choose = (zi, b) :=
        Prod.ext (hD.ip6_unique h.choose_spec.1 hip)
          (Option.some.inj (h.choose_spec.2.symm.trans hb))
      simp only [g, dite_eq_left h, hp]
  calc #(tail6Finset π D) ≤ #(insert 0 ((univ.filter fun xi ↦ (D.k' xi).isSome).image g)) :=
        card_le_card hsub
    _ ≤ #((univ.filter fun xi ↦ (D.k' xi).isSome).image g) + 1 := card_insert_le _ _
    _ ≤ D.k'.size + 1 := Nat.add_le_add_right card_image_le _

/-- **At most `|D.k| (|D.k'| + 1)` short intermediate pairs** in a short good database. -/
theorem card_ip6Finset_le [Fintype X] [Fintype Z] (hD : Good6 π D) :
    #(ip6Finset π D) ≤ D.k.size * (D.k'.size + 1) := by
  classical
  have hsub : ip6Finset π D ⊆ ((univ.filter fun x ↦ (D.k x).isSome) ×ˢ tail6Finset π D).image
      fun p ↦ π (p.1, p.2 + (D.k p.1).getD 0) := by
    intro s hs
    obtain ⟨t, zp, xp, a, hz, hl, hk, rfl⟩ := mem_ip6Finset.1 hs
    exact mem_image.2 ⟨(xp, zp), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by simp [hk]⟩,
      mem_tail6Finset.2 ⟨t, hz, hl.le⟩⟩, by simp [hk]⟩
  calc #(ip6Finset π D) ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = D.k.size * #(tail6Finset π D) := card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (card_tail6Finset_le hD)

end Count

/-! ## Short reaches and the short target event -/

section Event

variable [AddCommGroup X] {π : Equiv.Perm (X × Z)} {out : X → Y} {tgt : List X → Option Y}
  {D D' : Dbs X Z}

theorem Reach6.reaches {t : List X} {y : Y} (h : Reach6 π D out t y) : Reaches π D out t y := h.1

theorem Reach6.length_le {t : List X} {y : Y} (h : Reach6 π D out t y) : t.length ≤ 6 := h.2

theorem Reach6.mono (hE : ExtendsAll D D') {t : List X} {y : Y} (h : Reach6 π D' out t y) :
    Reach6 π D out t y :=
  ⟨h.1.mono hE, h.2⟩

/-- The tail of a short reach is a short tail of the capacity whose `h` row it reads. -/
theorem Reach6.tail6 {t : List X} {y : Y} (h : Reach6 π D out t y) :
    ∃ z xi w, Tail6 π D t z ∧ IsHeadTail π D t z xi ∧ D.h z = some w ∧ y = out (xi + w) := by
  obtain ⟨⟨z, xi, w, hht, hw, rfl⟩, hl⟩ := h
  exact ⟨z, xi, w, ⟨hht.isTail, hl⟩, hht, hw, rfl⟩

theorem not_mem_targetBad6_iff :
    D ∉ TargetBad6 π out tgt ↔ Good6 π D ∧ ∀ t y, tgt t = some y → ¬Reach6 π D out t y := by
  simp [TargetBad6]

theorem mem_targetBad6_of_not_good6 (h : ¬Good6 π D) : D ∈ TargetBad6 π out tgt := .inl h

theorem mem_targetBad6_of_reach6 {t : List X} {y : Y} (ht : tgt t = some y)
    (h : Reach6 π D out t y) : D ∈ TargetBad6 π out tgt :=
  .inr ⟨t, y, ht, h⟩

/-- Fewer targets, fewer members. -/
theorem targetBad6_mono {tgt' : List X → Option Y}
    (h : ∀ t y, tgt' t = some y → tgt t = some y) :
    TargetBad6 π out tgt' ⊆ TargetBad6 π out tgt :=
  fun _ hD ↦ hD.imp_right fun ⟨t, y, ht, hr⟩ ↦ ⟨t, y, h t y ht, hr⟩

/-- **Upward closure** under extension of all three databases. -/
theorem TargetBad6.mono (hE : ExtendsAll D D') (hD' : D' ∈ TargetBad6 π out tgt) :
    D ∈ TargetBad6 π out tgt :=
  hD'.imp (fun hb hg ↦ hb (hg.mono hE.1)) fun ⟨t, y, ht, hr⟩ ↦ ⟨t, y, ht, hr.mono hE⟩

/-- **The short event lies inside the unrestricted target event** (never the converse). -/
theorem targetBad6_subset : TargetBad6 π out tgt ⊆ TargetBad π out tgt :=
  fun _ hD ↦ hD.imp (fun hb hg ↦ hb hg.good6) fun ⟨t, y, ht, hr⟩ ↦ ⟨t, y, ht, hr.1⟩

theorem upClosed_targetBad6 [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] :
    UpClosed (TargetBad6 π out tgt) where
  h D hD _ u hz := TargetBad6.mono (extendsAll_update_h D hz u) hD
  k D hD _ u hx := TargetBad6.mono (extendsAll_update_k D hx u) hD
  k' D hD _ u hx := TargetBad6.mono (extendsAll_update_k' D hx u) hD

theorem not_mem_targetBad6_emptyDbs : (emptyDbs : Dbs X Z) ∉ TargetBad6 π out tgt :=
  fun h ↦ not_mem_targetBad_emptyDbs (targetBad6_subset h)

end Event

end Quantum.Sponge.Short

end
