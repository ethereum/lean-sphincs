module

public import Proof.Evm.Address
public import Proof.Evm.Bytes
public import Proof.Evm.Forest
public import Proof.Evm.Wots
public import Proof.Spec.LiftSpec

@[expose] public section

/-! The verifier of `Proof/Evm/Blocks.lean` is the generic verifier of `Proof/Spec/Twin.lean` on the
canonical encoding of its arguments, and so (`verify_spec`) the verifier of `Scheme/Spec.lean` under
every fixed permutation.

The kernel must never compare two different `match`es over a layer: reducing such a `match` would
evaluate the layer's bit arithmetic. Both verifiers are therefore brought to the same `Option.elim`
schedule (`checkLayers`, `tailSpec`) by lemmas over abstract options. -/

open OracleComp OracleSpec

namespace leanSphincs.Evm
open Spec Model

/-! ### One layer -/

/-- A layer: the WOTS+C public key from the signature's 804 bytes at `off`, then the Merkle path of
`height` siblings after them. -/
theorem layer_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p a b t v : Wd) (off height index l : ℕ)
    (ha : LayerAddr p a b t l (position index l).1 (position index l).2)
    (ht : (position index l).2 < 2^32) (hh : height < 2^32)
    (hs : off + 804 + 20 * height ≤ sig.length) :
    (layer H sig p a b t v off height).map high =
      Id.run (Gen.verifyLayer H (high p) index l (high v) ((sig.drop off).take (804 + 20 * height))) := by
  have hw := wots_eq H hH sig p a b t v off l _ _ ha (by omega)
  have hp : ∀ w, high (path H sig p b t (off + 804) w height) =
      Id.run (Gen.climb (Gen.treeNode H (high p) l (position index l).1) (high w)
        (position index l).2 (chunks ((sig.drop (off + 804)).take (20 * height)) 20)) :=
    fun w ↦ path_eq H hH sig p a b t w (off + 804) height l _ _ ha ht hh hs
  have h1 : ((sig.drop off).take (804 + 20 * height)).take (4 + V * N) = (sig.drop off).take 804 := by
    simp [List.take_take, V, N]
  have h2 : ((sig.drop off).take (804 + 20 * height)).drop (4 + V * N) =
      (sig.drop (off + 804)).take (20 * height) := by
    simp [List.drop_take, List.drop_drop, V, N]
  simp only [Gen.verifyLayer, h1, h2]
  generalize Gen.wotsPkFromSig H (high p) l (position index l).1 (position index l).2 (high v)
    ((sig.drop off).take 804) = x at hw ⊢
  change _ = x at hw
  subst hw
  unfold layer
  by_cases h : packed (encoding H sig p a v off) = 375
  · simp only [h, ↓reduceIte, Option.map_some, hp]
    rfl
  · simp only [h, ↓reduceIte, Option.map_none]
    rfl

/-! ### The schedule of the three layers -/

/-- The generic verifier after the digest and the FORS key: three layers, then the root check. -/
def tailSpec (q₀ : Option Bytes) (q₁ q₂ : Bytes → Option Bytes) (root : Bytes) : Bool :=
  q₀.elim false fun u ↦ (q₁ u).elim false fun w ↦ (q₂ w).elim false (· == root)

/-- Layers that agree under `high`, and a final check that compares `high` with the root, give the
same verdict, up to the canonicity bit `c`. -/
theorem checkLayers_eq (c : Bool) (o₀ : Option Wd) (o₁ o₂ : Wd → Option Wd) (k : Wd → Bool)
    (q₀ : Option Bytes) (q₁ q₂ : Bytes → Option Bytes) (root : Bytes)
    (h₀ : o₀.map high = q₀) (h₁ : ∀ x, (o₁ x).map high = q₁ (high x))
    (h₂ : ∀ y, (o₂ y).map high = q₂ (high y)) (hk : ∀ z, k z = (c && (high z == root))) :
    checkLayers o₀ o₁ o₂ k = (c && tailSpec q₀ q₁ q₂ root) := by
  subst h₀
  unfold checkLayers tailSpec
  rcases o₀ with _ | x
  · cases c <;> rfl
  rw [Option.map_some, Option.elim_some, Option.elim_some, ← h₁]
  rcases o₁ x with _ | y
  · cases c <;> rfl
  rw [Option.map_some, Option.elim_some, Option.elim_some, ← h₂]
  rcases o₂ y with _ | z
  · cases c <;> rfl
  rw [Option.map_some, Option.elim_some, Option.elim_some, hk]

/-- The generic verifier on a well-formed input of the verifier's lengths, its digest known. -/
theorem gen_verify_eq (H : Hashes Id) (P root m sig : Bytes) (index : ℕ) (indices : List ℕ)
    (hP : P.length = 20) (hr : root.length = 20) (hm : m.length = 40) (hs : sig.length = 6732)
    (hd : Id.run (Gen.digest H (sig.take 20) P root m) = (index, indices)) :
    Id.run (Gen.verify H (P ++ root) m sig) =
      tailSpec
        (Id.run (Gen.verifyLayer H P index 0
          (Id.run (Gen.forsPkFromSig H P (position index 0).1 (position index 0).2 indices
            ((sig.drop 20).take 3740)))
          ((sig.drop 3760).take 904)))
        (fun M ↦ Id.run (Gen.verifyLayer H P index 1 M ((sig.drop 4664).take 904)))
        (fun M ↦ Id.run (Gen.verifyLayer H P index 2 M ((sig.drop 5568).take 1164)))
        root := by
  have hP' : (P ++ root).take N = P := List.take_left' hP
  have hr' : (P ++ root).drop N = root := List.drop_left' hP
  have hc : ¬((P ++ root).length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG) := by
    simp [hP, hr, hm, hs, N, MSG_LEN, SIG, LAYERS, K, A, V]
  have e₁ : (sig.drop 5568).take 1164 = sig.drop 5568 := List.take_of_length_le (by simp [hs])
  unfold Gen.verify
  rw [ite_eq_right hc, hP', hr']
  dsimp only
  rw [e₁]
  generalize Gen.verifyLayer H P = G
  generalize Gen.forsPkFromSig H P = F
  revert hd
  generalize Gen.digest H = D
  intro hd
  simp only [N, K, A, V, Nat.reduceAdd, Nat.reduceMul, List.drop_drop]
  change (D (sig.take 20) P root m) = (index, indices) at hd
  rw [hd]
  unfold tailSpec
  have hb : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ ↦ rfl
  simp only [hb, Id.run]
  rcases G index 0 (F (position index 0).1 (position index 0).2 indices ((sig.drop 20).take 3740))
    ((sig.drop 3760).take 904) with _ | x
  · rfl
  simp only [Option.elim_some]
  rcases G index 1 x ((sig.drop 4664).take 904) with _ | y
  · rfl
  simp only [Option.elim_some]
  rcases G index 2 y (sig.drop 5568) with _ | z <;> rfl

/-- The generic verifier rejects a signature of the wrong length. -/
theorem gen_verify_len (H : Hashes Id) (pk m sig : Bytes) (hs : sig.length ≠ 6732) :
    Id.run (Gen.verify H pk m sig) = false := by
  have hc : pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG :=
    Or.inr (Or.inr (by simpa [SIG, N, LAYERS, K, A, V] using hs))
  unfold Gen.verify
  rw [ite_eq_left hc]
  rfl

theorem position_lt (index l : ℕ) (hl : LAYERS.getD l 0 ≤ 32) : (position index l).2 < 2^32 :=
  (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) hl)

/-! ### The verifier -/

/-- The verifier is the generic verifier on `P ‖ root` and `m ‖ n[0:8]`, for canonical words. -/
theorem verify_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p r m n : Wd) :
    verify H sig p r m n = (decide (p <<< 160 = 0 ∧ r <<< 160 = 0 ∧ n <<< 64 = 0) &&
      Id.run (Gen.verify H (high p ++ high r) (bytes m ++ (bytes n).take 8) sig)) := by
  by_cases hs : sig.length = 6732
  swap
  · rw [gen_verify_len H _ _ sig hs, Bool.and_false]
    unfold verify
    exact ite_eq_left hs
  have hm : (bytes m ++ (bytes n).take 8).length = 40 := by simp [length_bytes]
  rw [gen_verify_eq H (high p) (high r) _ sig _ _ (length_high p) (length_high r) hm hs
    (digest_eq H hH sig p r m n hs)]
  unfold verify
  rw [ite_eq_right (not_not.2 hs)]
  refine checkLayers_eq _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ (finish_eq p r n)
  · rw [← forest_eq H hH sig p _ hs]
    exact layer_eq H hH sig p _ _ _ _ 3760 5 _ 0 (layerAddr₀ p _) (position_lt _ 0 (by decide))
      (by decide) (by omega)
  · intro x
    exact layer_eq H hH sig p _ _ _ x 4664 5 _ 1 (layerAddr₁ p _) (position_lt _ 1 (by decide))
      (by decide) (by omega)
  · intro y
    exact layer_eq H hH sig p _ _ _ y 5568 18 _ 2 (layerAddr₂ p _) (position_lt _ 2 (by decide))
      (by decide) (by omega)

/-! ### The verifier of `Scheme/Spec.lean` -/

/-- The sponges over a fixed permutation return 32-byte digests. -/
theorem sized_hashesOf (σ : Equiv.Perm KeccakState) : Sized (hashesOf σ) := fun x ↦ by
  simp [hashesOf, Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]

/-- Under every fixed permutation, the verifier of `Scheme/Spec.lean` on `P ‖ root` and
`m ‖ n[0:8]`, with the canonicity of the words, returns the verdict of the EVM verifier. -/
theorem verify_spec (σ : Equiv.Perm KeccakState) (sig : Bytes) (p r m n : Wd) :
    simulateQ (permutationImpl σ)
        ((decide (p <<< 160 = 0 ∧ r <<< 160 = 0 ∧ n <<< 64 = 0) && ·) <$>
          Spec.verify (high p ++ high r) (bytes m ++ (bytes n).take 8) sig) =
      pure (verify (hashesOf σ) sig p r m n) := by
  rw [simulateQ_map, simulateQ_verify, map_pure, verify_eq _ (sized_hashesOf σ)]

end leanSphincs.Evm
