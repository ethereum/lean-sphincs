module

public import Proof.Qrom.Multi.FillX

@[expose] public section

/-! # One joint PRF table for all keys

For distinct public fields `A : Fin n → Word` and any keys `k : Fin n → Seed`, the PRF cells of
all users form one lazy table on `Fin n × Req` (`prfTables`): the cell of `(u, m)` is the
128-byte input `k u ‖ A u ‖ FRAME ‖ m`. Bytes `32..50` are the public field and identify the user,
bytes `92..128` the request. Equal keys of distinct users are allowed.

`fillHs` overwrites all these cells at once, and is the identity on repeated public fields. The
fill law holds for every `A` and `k` (`avg_fillHs`). A changed cell is a PRF input of some user
(`fillHs_of_ne`). -/

namespace leanSphincs.QuantumGame.Multi.Qrom

open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Qrom QuantumGame.Qrom
open scoped ENNReal

variable {n : ℕ}

theorem prfInput_word (P : Word) (k : Seed) (m : Req) :
    ((prfInput P k m).drop 32).take 18 = P.toList := by
  rw [prfInput, List.append_assoc, List.append_assoc, List.drop_left' (Vector.length_toList ..),
    List.take_left' (Vector.length_toList ..)]

/-- Two PRF inputs with the same address are the same input. -/
theorem prfInput_eq_of_address {P P' : Word} {k k' : Seed} {m m' : Req}
    (h : address (prfInput P k m) = address (prfInput P' k' m')) :
    prfInput P k m = prfInput P' k' m' :=
  address_inj (by rw [length_prfInput]; omega) (by rw [length_prfInput]; omega) h

/-- A PRF input determines its public field, key and request. -/
theorem prfInput_inj {P P' : Word} {k k' : Seed} {m m' : Req}
    (h : prfInput P k m = prfInput P' k' m') : P = P' ∧ k = k' ∧ m = m' :=
  ⟨Vector.toList_inj.mp ((prfInput_word P k m).symm.trans
      ((congrArg (fun l ↦ (l.drop 32).take 18) h).trans (prfInput_word P' k' m'))),
    Vector.toList_inj.mp ((prfInput_key P k m).symm.trans
      ((congrArg (List.take 32) h).trans (prfInput_key P' k' m'))),
    Vector.toList_inj.mp ((prfInput_req P k m).symm.trans
      ((congrArg (List.drop 92) h).trans (prfInput_req P' k' m')))⟩

/-- The PRF cells of all users, at distinct public fields. -/
def prfTables (A : Fin n → Word) (hA : Function.Injective A) (k : Fin n → Seed) :
    LazyTable (Fin n × Req) Address DigestResponse where
  cell c _ := address (prfInput (A c.1) (k c.1) c.2)
  pre _ _ := False
  wf := ⟨fun _ ↦ ⟨_, fun _ h ↦ h.elim⟩⟩
  dep _ _ _ _ := rfl
  inj _ c c' h := by
    obtain ⟨hP, -, hm⟩ := prfInput_inj (prfInput_eq_of_address h)
    exact Prod.ext (hA hP) hm

open Classical in
/-- `H` with the PRF cells of every user overwritten by `w`; unchanged on repeated public
fields. -/
noncomputable def fillHs (A : Fin n → Word) (k : Fin n → Seed) (w : Fin n × Req → DigestResponse)
    (H : Digests) : Digests :=
  if hA : Function.Injective A then (prfTables A hA k).fill w w H else H

theorem fillHs_of_injective {A : Fin n → Word} (hA : Function.Injective A) (k : Fin n → Seed)
    (w : Fin n × Req → DigestResponse) (H : Digests) :
    fillHs A k w H = (prfTables A hA k).fill w w H :=
  dite_eq_left hA

theorem fillHs_of_not_injective {A : Fin n → Word} (hA : ¬Function.Injective A)
    (k : Fin n → Seed) (w : Fin n × Req → DigestResponse) (H : Digests) : fillHs A k w H = H :=
  dite_eq_right hA

theorem fillHs_prf {A : Fin n → Word} (hA : Function.Injective A) (k : Fin n → Seed)
    (w : Fin n × Req → DigestResponse) (H : Digests) (u : Fin n) (m : Req) :
    fillHs A k w H (address (prfInput (A u) (k u) m)) = w (u, m) := by
  rw [fillHs_of_injective hA]
  exact (prfTables A hA k).fill_cell w w H (u, m)

theorem fillHs_of_ne {A : Fin n → Word} {k : Fin n → Seed} {w : Fin n × Req → DigestResponse}
    {H : Digests} {z : Address} (h : ∀ u m, z ≠ address (prfInput (A u) (k u) m)) :
    fillHs A k w H z = H z := by
  by_cases hA : Function.Injective A
  · rw [fillHs_of_injective hA]
    exact (prfTables A hA k).fill_of_forall_ne fun c ↦ (h c.1 c.2).symm
  · rw [fillHs_of_not_injective hA]

/-- **Joint fill law**: for all public fields and keys, overwriting by uniform values is
uniform. -/
theorem avg_fillHs (A : Fin n → Word) (k : Fin n → Seed) (f : Digests → ℝ≥0∞) :
    avg f = avg fun w ↦ avg fun H ↦ f (fillHs A k w H) := by
  by_cases hA : Function.Injective A
  · simp only [fillHs_of_injective hA]
    exact avg_fill (prfTables A hA k) f
  · simp only [fillHs_of_not_injective hA]
    exact (avg_const (T := Fin n × Req → DigestResponse) (avg f)).symm

end leanSphincs.QuantumGame.Multi.Qrom
