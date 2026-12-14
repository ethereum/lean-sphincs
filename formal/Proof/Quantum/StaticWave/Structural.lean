module

public import Proof.Quantum.Stopped.Bridge

@[expose] public section

namespace leanSphincs.QuantumGame.Structural

open Spec Private Stopped

/-- The public digest slice need not agree, even at the ultimately chosen root.
This relation places no uniformity assumption on either fixed hash function. -/
structure Outside (H G : Hashes Id) : Prop where
  shake : H.shake256 = G.shake256
  shakeSize : ∀ x n, (G.shake256 x n).run.length = n
  keccakSize : ∀ x, (G.keccak256 x).run.length = 32
  agree : ∀ x : Bytes, x.length ≠ 120 → H.keccak256 x = G.keccak256 x

variable {H G : Hashes Id} {P S : Bytes}

namespace Outside

variable (a : Outside H G)
include a

theorem th (hp : P.length = N) {d x : Bytes} (hd : d.length = 22) (hx : x.length ≠ 78) :
    Same (fun y ↦ y.length = N) (Gen.th H P d x) (Gen.th G P d x) := by
  have he := a.agree (P ++ d ++ x) (by simp only [List.length_append, hp, hd, N]; omega)
  unfold Gen.th
  exact (show Same (fun r ↦ r.length = 32) _ _ from ⟨he, a.keccakSize _⟩).map
    fun r hr ↦ by rw [List.length_take, hr]; decide

theorem secrets (d : Bytes) (n : ℕ) :
    Same (fun r ↦ ∀ x ∈ r, x.length = N) (Gen.secrets H P S n d) (Gen.secrets G P S n d) := by
  unfold Gen.secrets
  rw [a.shake]
  exact ⟨rfl, chunks_mem_length n N (by decide) _ (a.shakeSize _ _)⟩

theorem chain (hp : P.length = N) {v : Bytes} (hv : v.length = N) (l t leaf i lo hi : ℕ) :
    Same (fun r ↦ r.length = N) (Gen.chain H P l t leaf i v lo hi)
      (Gen.chain G P l t leaf i v lo hi) :=
  Same.foldlM _ _ _ (fun _ _ x hx ↦ a.th hp (adrs_length ..) (by rw [hx]; decide)) hv

theorem wots (hp : P.length = N) (l t j : ℕ) :
    Same (fun r ↦ r.length = N) (Gen.wotsPk H P S l t j) (Gen.wotsPk G P S l t j) := by
  unfold Gen.wotsPk Gen.wotsSecrets
  refine (a.secrets _ _).bind fun st hst ↦ ?_
  refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) st.zipIdx fun q hq ↦ ?_).bind
    fun ends he ↦ ?_
  · exact a.chain hp (hst _ (List.fst_mem_of_mem_zipIdx hq)) _ _ _ _ _ _
  · refine a.th hp (adrs_length ..) ?_
    rw [flatten_length_const N _ he.2]
    show ends.length * 20 ≠ 78
    omega

theorem counter (hp : P.length = N) {M : Bytes} (hm : M.length ≤ N) (l t j : ℕ) :
    ∀ n c, Same (fun _ ↦ True) (Gen.wotsCounter H P l t j M n c)
      (Gen.wotsCounter G P l t j M n c)
  | 0, _ => Same.pure' trivial
  | n + 1, c => by
    rw [Gen.wotsCounter, Gen.wotsCounter]
    have h : Gen.digits H P l t j M (be 4 c) = Gen.digits G P l t j M (be 4 c) := by
      unfold Gen.digits
      have hd : (P ++ adrs l t ENCODING j ++ M ++ be 4 c).length ≠ 120 := by
        simp only [List.length_append, hp, adrs_length, be_length]
        have : N = 20 := rfl
        omega
      rw [a.agree _ hd]
    refine (show Same (fun _ ↦ True) _ _ from ⟨h, trivial⟩).bind fun _ _ ↦ ?_
    exact Same.ite (fun _ ↦ Same.pure' trivial) (fun _ ↦ counter hp hm l t j n (c + 1))

theorem wotsSign (hp : P.length = N) {M : Bytes} (hm : M.length ≤ N) (l t j : ℕ) :
    Same (fun _ ↦ True) (Gen.wotsSign H P S l t j M) (Gen.wotsSign G P S l t j M) := by
  unfold Gen.wotsSign
  refine (a.counter hp hm l t j _ _).bind fun r _ ↦ ?_
  rcases r with _ | ⟨c, x⟩
  · exact Same.pure' trivial
  · unfold Gen.wotsSecrets
    refine (a.secrets _ _).bind fun st hst ↦ ?_
    refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) st.zipIdx fun q hq ↦ ?_).bind
      fun _ _ ↦ Same.pure' trivial
    exact a.chain hp (hst _ (List.fst_mem_of_mem_zipIdx hq)) _ _ _ _ _ _

theorem node (hp : P.length = N) (l t : ℕ) :
    ∀ z i x, x.length ≤ 2 * N → Same (fun r ↦ r.length = N)
      (Gen.treeNode H P l t z i x) (Gen.treeNode G P l t z i x) :=
  fun _ _ _ hx ↦ a.th hp (adrs_length ..) (by have : N = 20 := rfl; omega)

theorem fors (hp : P.length = N) (t j : ℕ) (indices : List ℕ) :
    Same (fun r : Bytes × Bytes ↦ r.1.length = N)
      (Gen.forsSign H P S t j indices) (Gen.forsSign G P S t j indices) := by
  unfold Gen.forsSign
  refine (Same.foldlM (fun r : Bytes × Bytes ↦ r.1.length % 20 = 0) indices.zipIdx ([], [])
    (fun q _ rs hrs ↦ ?_) rfl).bind fun rs hr ↦ ?_
  · obtain ⟨s, c⟩ := q
    obtain ⟨roots, sig⟩ := rs
    have hroots : roots.length % 20 = 0 := hrs
    have hn : ∀ z i x, x.length ≤ 2 * N → Same (fun r ↦ r.length = N)
        (Gen.forsNode H P t j c z i x) (Gen.forsNode G P t j c z i x) :=
      fun _ _ _ hx ↦ a.th hp (adrs_length ..) (by have : N = 20 := rfl; omega)
    refine (a.secrets _ _).bind fun sk hsk ↦ ?_
    refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) sk.zipIdx fun q hq ↦ ?_).bind
      fun leaves hl ↦ ?_
    · refine hn _ _ _ ?_
      rw [hsk _ (List.fst_mem_of_mem_zipIdx hq)]; omega
    · refine (merkle_eq hn A leaves hl.2).bind fun levels hlev ↦ Same.pure' ?_
      have := getD_getD_len hlev A 0
      have : N = 20 := rfl
      show (roots ++ (levels.getD A []).getD 0 []).length % 20 = 0
      rw [List.length_append]; omega
  · obtain ⟨roots, sig⟩ := rs
    have hroots : roots.length % 20 = 0 := hr
    exact (a.th hp (adrs_length ..) (by omega)).bind fun _ hk ↦ Same.pure' hk

theorem layer {sk : SecretKey} (hp : sk.P.length = N) (hr : sk.root.length ≤ N)
    (index l : ℕ) {M : Bytes} (hm : M.length ≤ N) :
    Same (fun r : Option (Bytes × Bytes) ↦ ∀ z, r = some z → z.2.length ≤ N)
      (Gen.signLayer H sk index l M) (Gen.signLayer G sk index l M) := by
  unfold Gen.signLayer
  rcases position index l with ⟨tree, leaf⟩
  refine (a.wotsSign hp hm _ _ _).bind fun r _ ↦ ?_
  rcases r with _ | sig
  · exact Same.pure' (by simp)
  · refine Same.ite (fun _ ↦ ?_) (fun _ ↦ Same.pure' (by rintro _ ⟨⟩; exact hr))
    refine (Same.mapM _ fun j _ ↦ a.wots hp _ _ j).bind fun leaves hl ↦ ?_
    exact (merkle_eq (a.node hp _ _) _ leaves hl.2).bind fun levels hlev ↦ Same.pure' (by
      rintro _ ⟨⟩
      rcases getD_getD_len hlev (LAYERS.getD l 0) 0 with h | h <;> simp only [h] <;> omega)

theorem continuation {sk : SecretKey} (hp : sk.P.length = N) (hr : sk.root.length ≤ N)
    (z : Bytes × ℕ × List ℕ) : cont H sk z = cont G sk z := by
  obtain ⟨R, i, idx⟩ := z
  have hl := fun l (M : Bytes) (h : M.length ≤ N) ↦ a.layer hp hr i l h
  have hf := fun t j idx ↦ a.fors (S := sk.S) hp t j idx
  unfold cont
  generalize Gen.forsSign H sk.P sk.S = f at hf ⊢
  generalize Gen.forsSign G sk.P sk.S = g at hf ⊢
  generalize Gen.signLayer H sk = s at hl ⊢
  generalize Gen.signLayer G sk = t at hl ⊢
  refine congrArg Id.run (?_ : Same (fun _ ↦ True) _ _).1
  refine (hf _ _ _).bind fun mf hmf ↦ ?_
  obtain ⟨M, fors⟩ := mf
  refine (hl 0 M hmf.le).bind fun r₀ h₀ ↦ ?_
  rcases r₀ with _ | ⟨sig₀, M₀⟩
  · exact Same.pure' trivial
  refine (hl 1 M₀ (h₀ _ rfl)).bind fun r₁ h₁ ↦ ?_
  rcases r₁ with _ | ⟨sig₁, M₁⟩
  · exact Same.pure' trivial
  refine (hl 2 M₁ (h₁ _ rfl)).bind fun r₂ _ ↦ ?_
  rcases r₂ with _ | ⟨sig₂, M₂⟩ <;> exact Same.pure' trivial

end Outside

end leanSphincs.QuantumGame.Structural
