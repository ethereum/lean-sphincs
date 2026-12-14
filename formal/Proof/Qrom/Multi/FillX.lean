module

public import Proof.Qrom.Material
public import Proof.Quantum.Private.Agreement
public import Proof.Qrom.Multi.Collision

@[expose] public section

/-! # One joint SHAKE table for all keys

For a vector `S : Fin n → Seed` of distinct seeds, the SHAKE cells of all users form one lazy
table on `Fin n × Option Slot` (`shakeTables`): the key cell `(u, none)` of user `u` comes first,
the slot cells `(u, some i)` read only `Pof (v (u, none))` of the same user. Within a user the
cells differ by `shakeInput_injective`; across users their bytes `40..72` are the distinct seeds.

`fillXs` overwrites all these cells at once, and is the identity on repeated seeds. Overwriting a
uniform table this way is uniform for every seed vector (`avg_fillXs`). At distinct seeds every
user's honest algorithms are exactly the extracted ones of its row (`honest_fillXs`), and a cell
that `fillXs` changes carries the seed of some user (`carries_of_fillXs_ne`). -/

namespace leanSphincs.QuantumGame.Multi.Qrom

open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Qrom QuantumGame.Qrom
open scoped ENNReal

variable {n : ℕ}

/-- The row of user `u` in a joint table of values. -/
def row {α β : Type} (v : Fin n × α → β) (u : Fin n) : α → β := fun a ↦ v (u, a)

/-- The SHAKE cells of all users, at distinct seeds. -/
noncomputable def shakeTables (p : Profile) (S : Fin n → Seed) (hS : Function.Injective S) :
    LazyTable (Fin n × Option Slot) Address ExpansionResponse where
  cell c v := address (shakeInput p (S c.1) (Pof (v (c.1, none))) c.2)
  pre c c' := c.1 = c'.1 ∧ c.2 = none ∧ c'.2 ≠ none
  wf := by
    have h₀ : ∀ c : Fin n × Option Slot, c.2 = none →
        Acc (fun c c' : Fin n × Option Slot ↦ c.1 = c'.1 ∧ c.2 = none ∧ c'.2 ≠ none) c :=
      fun c hc ↦ ⟨_, fun _ h ↦ absurd hc h.2.2⟩
    exact ⟨fun c ↦ ⟨_, fun c' h ↦ h₀ c' h.2.1⟩⟩
  dep := by
    rintro ⟨u, _ | i⟩ v v' h
    · exact congrArg address (shakeInput_none p (S u) _ _)
    · exact congrArg (fun P ↦ address (shakeInput p (S u) (Pof P) (some i)))
        (h (u, none) ⟨rfl, rfl, Option.some_ne_none i⟩)
  inj v := by
    rintro ⟨u, o⟩ ⟨u', o'⟩ h
    have e := address_inj (by rw [length_shakeInput]; omega) (by rw [length_shakeInput]; omega) h
    obtain rfl : u = u' := hS (Vector.toList_inj.mp ((shakeInput_seed p (S u) _ o).symm.trans
      ((congrArg (List.drop 40) e).trans (shakeInput_seed p (S u') _ o'))))
    exact Prod.ext rfl (shakeInput_injective p (S u) _ e)

theorem shakeTables_cell (p : Profile) (S : Fin n → Seed) (hS : Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (c : Fin n × Option Slot) :
    (shakeTables p S hS).cell c v = address (shakeInput p (S c.1) (Pof (v (c.1, none))) c.2) :=
  rfl

open Classical in
/-- `X` with the SHAKE cells of every user overwritten by `v`; unchanged on repeated seeds. -/
noncomputable def fillXs (p : Profile) (S : Fin n → Seed)
    (v : Fin n × Option Slot → ExpansionResponse) (X : Expansions) : Expansions :=
  if hS : Function.Injective S then (shakeTables p S hS).fill v v X else X

theorem fillXs_of_injective {p : Profile} {S : Fin n → Seed} (hS : Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (X : Expansions) :
    fillXs p S v X = (shakeTables p S hS).fill v v X :=
  dite_eq_left hS

theorem fillXs_of_not_injective {p : Profile} {S : Fin n → Seed} (hS : ¬Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (X : Expansions) : fillXs p S v X = X :=
  dite_eq_right hS

theorem fillXs_key {p : Profile} {S : Fin n → Seed} (hS : Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (X : Expansions) (u : Fin n) :
    fillXs p S v X (address (keyInput p (S u))) = v (u, none) := by
  rw [fillXs_of_injective hS]
  exact (shakeTables p S hS).fill_cell v v X (u, none)

theorem fillXs_slot {p : Profile} {S : Fin n → Seed} (hS : Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (X : Expansions) (u : Fin n) (i : Slot) :
    fillXs p S v X (address (slotInput (Pof (v (u, none))) (S u) i)) = v (u, some i) := by
  rw [fillXs_of_injective hS]
  exact (shakeTables p S hS).fill_cell v v X (u, some i)

/-- **Joint fill law**: for every seed vector, overwriting by uniform values is uniform. -/
theorem avg_fillXs (p : Profile) (S : Fin n → Seed) (f : Expansions → ℝ≥0∞) :
    avg f = avg fun v ↦ avg fun X ↦ f (fillXs p S v X) := by
  by_cases hS : Function.Injective S
  · simp only [fillXs_of_injective hS]
    exact avg_fill (shakeTables p S hS) f
  · simp only [fillXs_of_not_injective hS]
    exact (avg_const (T := Fin n × Option Slot → ExpansionResponse) (avg f)).symm

/-- A changed cell carries the seed of some user in its bytes `40..72`. -/
theorem carries_of_fillXs_ne {p : Profile} {S : Fin n → Seed}
    {v : Fin n × Option Slot → ExpansionResponse} {X : Expansions} {z : Address}
    (h : fillXs p S v X z ≠ X z) : ∃ u, Carries (List.drop 40) 72 (S u) z := by
  by_cases hS : Function.Injective S
  · rw [fillXs_of_injective hS] at h
    by_contra hc
    push Not at hc
    exact h ((shakeTables p S hS).fill_of_forall_ne fun c e ↦
      hc c.1 ⟨_, length_shakeInput p (S c.1) _ c.2, shakeInput_seed p (S c.1) _ c.2, e⟩)
  · exact absurd (by rw [fillXs_of_not_injective hS]) h

/-- At distinct seeds every user's material is read from its own row. -/
theorem matchXs (p : Profile) {S : Fin n → Seed} (hS : Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (H : Digests) (X : Expansions) (u : Fin n) :
    Matches p (S u) (romHashes address H (fillXs p S v X)) (publicH H)
      (Pof (v (u, none))) (Kof (v (u, none))) (Kof (v (u, none))) (Tof (row v u)) := by
  refine matches_expansion ?_ ?_ (fun _ ↦ rfl) (publicH_length H)
  · simp only [romHashes, Id.run, fillXs_key hS]; exact keys_bytes _
  · intro i m _
    simp only [romHashes, Id.run, fillXs_slot hS, Tof_toList, row]

/-- The extracted honest vector: user `u` signs from the material of its row. -/
noncomputable def extractedAll (p : Profile) (v : Fin n × Option Slot → ExpansionResponse)
    (H : Digests) : Fin n → QuantumGame.Honest :=
  fun u ↦ extracted p (row v u) H

/-- **Exact honest vector at distinct seeds.** -/
theorem honest_fillXs (p : Profile) {S : Fin n → Seed} (hS : Function.Injective S)
    (v : Fin n × Option Slot → ExpansionResponse) (H : Digests) (X : Expansions) :
    (fun u ↦ honest p (S u) (romHashes address H (fillXs p S v X))) = extractedAll p v H :=
  funext fun u ↦ (matchXs p hS v H X u).honest_eq

end leanSphincs.QuantumGame.Multi.Qrom
