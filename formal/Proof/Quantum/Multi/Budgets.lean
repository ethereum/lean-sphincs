module

public import Model.Quantum.Multi.SufCma

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open IPFunctor _root_.Quantum

variable {J : Type} {T : J → QReg} {P n : ℕ}

def localLog (u : Fin n) (l : Log n) : QuantumGame.Log :=
  l.filterMap fun p ↦ if p.1 = u then some p.2 else none

theorem mem_localLog (u : Fin n) (l : Log n) (x : Req × Resp) :
    x ∈ localLog u l ↔ (u, x) ∈ l := by
  simp only [localLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v,y⟩,h,e⟩
    dsimp at e
    split at e
    · cases Option.some.inj e
      subst v
      exact h
    · contradiction
  · exact fun h ↦ ⟨(u,x),h,ite_eq_left rfl⟩

theorem wins_iff (h : Honest n) (o : Output n) :
    wins h o ↔ QuantumGame.wins (h o.1.1) (o.1.2, localLog o.1.1 o.2) := by
  simp only [wins, QuantumGame.wins, QuantumGame.fresh, mem_localLog]

section Charges

variable {ι : Type*} {Y : IPFunctor.Endo ι} {X : ι → Type*} {i : ι}
    {x : IFreeM Y X i} {c : (i : ι) → Y.A i → ℕ}

theorem charge_min {b k : ℕ} (h : x.IsChargeBound c b) (g : x.IsChargeBound c k) :
    x.IsChargeBound c (min b k) := by
  rcases le_total b k with hbk | hkb
  · rwa [min_eq_left hbk]
  · rwa [min_eq_right hkb]

theorem charge_sum {U : Type} [Fintype U] (cost : U → (i : ι) → Y.A i → ℕ)
    (k : U → ℕ) (h : ∀ u, x.IsChargeBound (cost u) (k u)) :
    x.IsChargeBound (fun i a ↦ ∑ u, cost u i a) (∑ u, k u) := by
  induction x using IFreeM.inductionOn generalizing k with
  | pure => trivial
  | liftBind i a f ih =>
    simp only [IFreeM.isChargeBound_liftBind_iff] at h ⊢
    refine ⟨Finset.sum_le_sum fun u _ ↦ (h u).1, fun y ↦ ?_⟩
    have e : (∑ u, (k u - cost u i a)) + (∑ u, cost u i a) = ∑ u, k u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (h u).1
    exact (ih y (fun u ↦ k u - cost u i a) fun u ↦ (h u).2 y).mono (by omega)

end Charges

theorem signing_of_users {X : QReg → Type} {A : QReg}
    {x : IFreeM (QuantumComp.toIPFunctor .instruments (taggedSpec n T)) X A}
    (k : Fin n → ℕ) (h : ∀ u, x.IsChargeBound (charge (atUser u)) (k u)) :
    x.IsChargeBound (charge signing) (∑ u, k u) := by
  have e : charge (n := n) (T := T) signing =
      fun A c ↦ ∑ u : Fin n, charge (T := T) (atUser u) A c := by
    funext A c
    rcases c with o | ⟨b | ⟨v,m⟩, E, l⟩ <;> simp [charge, signing, atUser]
  rw [e]
  exact charge_sum _ k h

theorem Bounded.tighten {a : Adversary n P T} {q B s : ℕ} (ha : Bounded a q B s) :
    Bounded a q (min B (n*s)) s := by
  intro pk
  obtain ⟨d,b,k⟩ := ha pk
  refine ⟨d,charge_min b ?_,k⟩
  simpa using signing_of_users (fun _ ↦ s) k

theorem Bounded.mono {a : Adversary n P T} {q B s q' B' s' : ℕ} (ha : Bounded a q B s)
    (hq : q ≤ q') (hB : B ≤ B') (hs : s ≤ s') : Bounded a q' B' s' := fun pk ↦
  ⟨(ha pk).1.mono hq, (ha pk).2.1.mono hB, fun u ↦ ((ha pk).2.2 u).mono hs⟩

end leanSphincs.QuantumGame.Multi
