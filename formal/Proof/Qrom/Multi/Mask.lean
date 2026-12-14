module

public import Proof.Qrom.Multi.FillH

@[expose] public section

/-! # Masking the joint PRF fill

The short address is not injective on unbounded byte lists, so `fillHs` is extended off the
reachable set by `maskedAll`: the filled public hash on 112-byte inputs, the original one
elsewhere. Every user's honest algorithms agree on both (`middle_maskedAll`), since no reachable
input of another length is a PRF cell. At distinct public fields user `u` then reads its bases
from its own row `row w u` (`matchHs`), with all non-PRF calls on the public `H`: the whole
honest vector is the detached one (`middle_fillHs`). Neither step uses distinct keys. -/

namespace leanSphincs.QuantumGame.Multi.Qrom

open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Qrom QuantumGame.Qrom
open scoped ENNReal

variable {n : ℕ}

/-- The joint fill on 112-byte inputs, the public hash elsewhere. -/
noncomputable def maskedAll (A : Fin n → Word) (k : Fin n → Seed)
    (w : Fin n × Req → DigestResponse) (H : Digests) : Hash := fun x ↦
  if x.length = 112 then publicH (fillHs A k w H) x else publicH H x

theorem middle_maskedAll (p : Profile) (A : Fin n → Word) (k : Fin n → Seed)
    (w : Fin n × Req → DigestResponse) (H : Digests) (T : Fin n → Table) (u : Fin n) :
    middle p (publicH (fillHs A k w H)) (A u) (k u) (T u) =
      middle p (maskedAll A k w H) (A u) (k u) (T u) := by
  apply honest_agree p zeros (fun _ _ ↦ (length_resize ..).le)
  refine ⟨?_, fun _ _ _ _ ↦ rfl⟩
  intro x hx
  change publicH (fillHs A k w H) x = maskedAll A k w H x
  unfold maskedAll
  split
  · rfl
  · rename_i hn
    have h : ∀ u m, address x ≠ address (prfInput (A u) (k u) m) := fun u m e ↦
      hn ((congrArg List.length (address_inj hx (by rw [length_prfInput]; decide) e)).trans
        (length_prfInput ..))
    rw [publicH, fillHs_of_ne h]; rfl

theorem matchHs (p : Profile) {A : Fin n → Word} (hA : Function.Injective A) (k : Fin n → Seed)
    (w : Fin n × Req → DigestResponse) (H : Digests) (T : Fin n → Table) (u : Fin n) :
    Matches p zeros (hashes (maskedAll A k w H) (A u) (k u) (T u))
      (withBases (publicH H) (Rof (row w u))) (A u) (k u) zeros (T u) := by
  refine matches_bases p (A u) (k u) (T u) _ (publicH_length H) (fun x hx ↦ ite_eq_right hx) ?_
  intro m
  rw [maskedAll, ite_eq_left (length_prfInput ..), publicH, fillHs_prf hA, Rof_toList]
  rfl

/-- The detached honest vector: public `H`, user `u` on its fields, table and bases. -/
noncomputable def detachedAll (p : Profile) (H : Digests) (A : Fin n → Word) (T : Fin n → Table)
    (R : Fin n → Bases) : Fin n → QuantumGame.Honest :=
  fun u ↦ detached p (publicH H) (A u) (T u) (R u)

/-- **Exact honest vector at distinct public fields**, for any keys. -/
theorem middle_fillHs (p : Profile) {A : Fin n → Word} (hA : Function.Injective A)
    (k : Fin n → Seed) (w : Fin n × Req → DigestResponse) (H : Digests) (T : Fin n → Table) :
    (fun u ↦ middle p (publicH (fillHs A k w H)) (A u) (k u) (T u)) =
      detachedAll p H A T fun u ↦ Rof (row w u) :=
  funext fun u ↦ (middle_maskedAll p A k w H T u).trans (matchHs p hA k w H T u).honest_eq

end leanSphincs.QuantumGame.Multi.Qrom
