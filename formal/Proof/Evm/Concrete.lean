module

public import Proof.Evm.Blocks

@[expose] public section

namespace leanSphincs.Evm
open OracleComp OracleSpec Spec Model

def concrete : Hashes Id where
  keccak256 x := Keccak.digestBytes (Keccak.keccak256 x)
  shake256 x n := (Id.run (Keccak.shake256With (fun s => pure (Keccak.keccakF1600 s)) x n)).toList

theorem concrete_sized : Sized concrete := by
  intro x
  simp [concrete, Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]

/-- Only forward queries are made by verification. Neither an inverse nor a
bijectivity assumption about the implementation of Keccak-f is required. -/
def keccakOracle : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n+1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

namespace Concrete

private def Agrees {α : Type} (x : Perm α) (y : Id α) := simulateQ keccakOracle x = y

variable {α β γ : Type}

private theorem Agrees.pure (x : α) : Agrees (Pure.pure x) (Pure.pure x) := by
  exact simulateQ_pure _ _

private theorem Agrees.bind {x : Perm α} {y : Id α} {f : α → Perm β} {g : α → Id β}
    (h : Agrees x y) (k : ∀ a, Agrees (f a) (g a)) : Agrees (x >>= f) (y >>= g) := by
  unfold Agrees at *
  rw [simulateQ_bind, h, funext k]

private theorem Agrees.map {x : Perm α} {y : Id α} (h : Agrees x y) (f : α → β) :
    Agrees (f <$> x) (f <$> y) := by
  unfold Agrees at *
  rw [simulateQ_map, h]

private theorem Agrees.ite {b : Prop} [Decidable b] {x x' : Perm α} {y y' : Id α}
    (h : Agrees x y) (h' : Agrees x' y') : Agrees (if b then x else x') (if b then y else y') := by
  split <;> assumption

private theorem Agrees.mapM {f : γ → Perm β} {g : γ → Id β} (h : ∀ a, Agrees (f a) (g a))
    (l : List γ) : Agrees (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact Agrees.pure _
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (h x).bind fun _ => ih.bind fun _ => Agrees.pure _

private theorem Agrees.foldlM {f : β → γ → Perm β} {g : β → γ → Id β}
    (h : ∀ s a, Agrees (f s a) (g s a)) (l : List γ) (s : β) :
    Agrees (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil => simp only [List.foldlM_nil]; exact Agrees.pure _
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (h s x).bind ih

private theorem forward (s : KeccakState) :
    Agrees (queryPermutation s) (Pure.pure (Keccak.keccakF1600 s)) := by
  simp only [Agrees, queryPermutation, simulateQ_spec_query]
  rfl

private theorem absorb : ∀ (n : ℕ) (s : KeccakState) (d : Bytes),
    Agrees (Keccak.absorbWith queryPermutation Keccak.padFirst n s d)
      (Keccak.absorbWith (fun x => pure (Keccak.keccakF1600 x)) Keccak.padFirst n s d)
  | 0, _, _ => forward _
  | n+1, _, _ => (forward _).bind fun _ => absorb n _ _

private theorem hash_eq (d : Bytes) : Agrees (keccak256 d) (concrete.keccak256 d) := by
  have h : Agrees (Keccak.keccak256With queryPermutation d)
      (Keccak.keccak256With (fun x => pure (Keccak.keccakF1600 x)) d) :=
    (absorb _ _ _).bind fun _ => Agrees.pure _
  exact h.map Keccak.digestBytes

private theorem th_eq (p a x : Bytes) : Agrees (th p a x) (Gen.th concrete p a x) :=
  (hash_eq _).map _

private theorem chain_eq (p : Bytes) (l t k i : ℕ) (v : Bytes) (a b : ℕ) :
    Agrees (chain p l t k i v a b) (Gen.chain concrete p l t k i v a b) :=
  Agrees.foldlM (fun _ _ => th_eq _ _ _) _ _

private theorem digits_eq (p : Bytes) (l t k : ℕ) (m counter : Bytes) :
    Agrees (digits p l t k m counter) (Gen.digits concrete p l t k m counter) :=
  ((hash_eq _).map _).bind fun _ => Agrees.pure _

private theorem layer_eq (p : Bytes) (i l : ℕ) (m s : Bytes) :
    Agrees (verifyLayer p i l m s) (Gen.verifyLayer concrete p i l m s) := by
  have w : ∀ t k : ℕ, ∀ x : Bytes, Agrees (wotsPkFromSig p l t k m x)
      (Gen.wotsPkFromSig concrete p l t k m x) := fun t k x =>
    (digits_eq p l t k m _).bind fun _ => Agrees.ite (Agrees.pure _)
      ((Agrees.mapM (fun ⟨_,_⟩ => chain_eq _ _ _ _ _ _ _ _) _).bind fun _ => (th_eq _ _ _).map _)
  unfold verifyLayer Gen.verifyLayer
  rcases position i l with ⟨t,k⟩
  exact (w t k _).bind fun z => match z with
    | none => Agrees.pure _
    | some _ => (Agrees.foldlM (fun _ ⟨_,_⟩ => th_eq _ _ _) _ _).map _

private theorem fors_eq (p : Bytes) (tree leaf : ℕ) (idxs : List ℕ) (s : Bytes) :
    Agrees (forsPkFromSig p tree leaf idxs s) (Gen.forsPkFromSig concrete p tree leaf idxs s) :=
  (Agrees.mapM (fun ⟨⟨_,_⟩,_⟩ => (th_eq _ _ _).bind fun _ =>
     Agrees.foldlM (fun _ ⟨_,_⟩ => th_eq _ _ _) _ _) _).bind fun _ => th_eq _ _ _

theorem verify (pk m sig : Bytes) :
    simulateQ keccakOracle (Spec.verify pk m sig) = Gen.verify concrete pk m sig := by
  change Agrees _ _
  have dg : ∀ r p root : Bytes, Agrees (Spec.digest r p root m) (Gen.digest concrete r p root m) :=
    fun _ _ _ => (hash_eq _).bind fun _ => Agrees.pure _
  unfold Spec.verify Gen.verify
  refine Agrees.ite (Agrees.pure _) ((dg _ _ _).bind fun ⟨index, _⟩ => ?_)
  dsimp only
  rcases position index 0 with ⟨_,_⟩
  exact (fors_eq _ _ _ _ _).bind fun _ =>
    (layer_eq _ _ _ _ _).bind fun x => match x with
    | none => Agrees.pure _
    | some _ => (layer_eq _ _ _ _ _).bind fun y => match y with
      | none => Agrees.pure _
      | some _ => (layer_eq _ _ _ _ _).bind fun z => match z with
        | none => Agrees.pure _
        | some _ => Agrees.pure _

end Concrete
end leanSphincs.Evm
