module

public import Proof.Evm.Address
public import Proof.Evm.Bytes
public import Mathlib.Tactic.IntervalCases
public import Proof.Spec.BridgeVerify

@[expose] public section

/-! The FORS forest and the Merkle paths of the verifier are `Gen.forsPkFromSig` and `Gen.climb`. -/

namespace leanSphincs.Evm
open Spec

/-! ### Lists and words -/

/-- `climb` depends on the nodes and the index only along the path. -/
private theorem climb_congr (node node' : ℕ → ℕ → Bytes → Id Bytes) (value : Bytes) (index index' : ℕ)
    (g : ℕ → Bytes) (n : ℕ)
    (hnode : ∀ z, z < n → node (z+1) (index / 2^(z+1)) = node' (z+1) (index' / 2^(z+1)))
    (hbit : ∀ z, z < n → index / 2^z % 2 = index' / 2^z % 2) :
    Gen.climb node value index ((List.range n).map g) =
      Gen.climb node' value index' ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [climb_range_succ _ _ _ _ _ _
        (ih (fun z hz ↦ hnode z (by omega)) (fun z hz ↦ hbit z (by omega))),
      climb_range_succ _ _ _ _ _ _ rfl, hnode n (by omega), hbit n (by omega)]

/-- `n` chunks of 20 bytes from `off`. -/
private theorem chunks_take (xs : Bytes) (off n : ℕ) (h : off + 20*n ≤ xs.length) :
    chunks ((xs.drop off).take (20*n)) 20 =
      (List.range n).map fun z ↦ (xs.drop (off + 20*z)).take 20 := by
  rw [chunks, toChunks_mul 20 (by norm_num) n _ (by simp; omega)]
  refine List.map_congr_left fun z hz ↦ ?_
  have hz := List.mem_range.mp hz
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  congr 2
  omega

private theorem ushiftRight_eq (t : Wd) (k : ℕ) : t >>> k = BitVec.ofNat 256 (t.toNat / 2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt)]

private theorem bit_eq (t : Wd) (k : ℕ) : ((t >>> k) &&& 1 = 0) ↔ t.toNat / 2^k % 2 = 0 := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_and, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-! ### Paths -/

/-- A path of the verifier climbs the tree whose node addresses `b` encodes. -/
theorem path_climb (H : Hashes Id) (sig : Bytes) (p b t v : Wd) (off : ℕ) (P : Bytes)
    (A : ℕ → ℕ → Bytes)
    (hhash : ∀ bs, high (hash H bs) = (H.keccak256 bs).take 20)
    (hb : ∀ z i : ℕ, z < 2^32 → i < 2^32 →
      header p (BitVec.ofNat 256 i ||| b ||| (BitVec.ofNat 256 z <<< 32)) = P ++ A z i)
    (ht : t.toNat < 2^32) : ∀ height : ℕ, height < 2^32 →
    high (path H sig p b t off v height) =
      Gen.climb (fun z i x ↦ Gen.th H P (A z i) x) (high v) t.toNat
        ((List.range height).map fun z ↦ (sig.drop (off + 20*z)).take 20)
  | 0, _ => rfl
  | n+1, hn => by
    rw [climb_range_succ _ _ _ _ _ _ (path_climb H sig p b t v off P A hhash hb ht n (by omega)).symm,
      path, hhash, ushiftRight_eq,
      hb _ _ (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) ht)]
    by_cases hbit : t.toNat / 2^n % 2 = 0
    · rw [ite_eq_left ((bit_eq t n).mpr hbit), ite_eq_left hbit]
      rfl
    · rw [ite_eq_right (fun h ↦ hbit ((bit_eq t n).mp h)), ite_eq_right hbit]
      rfl

theorem path_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p a b t v : Wd)
    (off height l tree leaf : ℕ) (ha : LayerAddr p a b t l tree leaf) (ht : leaf < 2^32)
    (hh : height < 2^32) (hs : off + 20*height ≤ sig.length) :
    high (path H sig p b t off v height) =
      Gen.climb (Gen.treeNode H (high p) l tree) (high v) leaf
        (chunks ((sig.drop off).take (20*height)) 20) := by
  rw [chunks_take sig off height hs, ← ha.leaf_eq]
  exact path_climb H sig p b t v off (high p) (fun z i ↦ adrs l tree 2 0 z i) (high_hash H hH)
    ha.tree_eq (ha.leaf_eq ▸ ht) height hh

/-! ### The forest -/

private theorem toNat_forsIndex (d : Wd) (c : ℕ) (hc : c < 17) :
    (forsIndex d c).toNat = idx d c + 1024*c := by
  have hs : idx d c < 2^10 := by
    rw [idx, BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [forsIndex, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← idx,
    show 1024 * c = c <<< 10 by rw [Nat.shiftLeft_eq]; ring, Nat.lor_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt hs, Nat.shiftLeft_eq]
  ring

/-- Opening `c` of the forest climbs FORS tree `c`. -/
theorem opening_aux (H : Hashes Id) (sig : Bytes) (p d : Wd) (tree leaf c : ℕ)
    (hhash : ∀ bs, high (hash H bs) = (H.keccak256 bs).take 20)
    (hload : ∀ off, off + 20 ≤ sig.length → high (load sig off) = (sig.drop off).take 20)
    (hhdr : ∀ typ z i : ℕ, typ < 256 → z < 2^32 → i < 2^32 →
      header p (BitVec.ofNat 256 i ||| (addr₀ p d ||| (BitVec.ofNat 256 typ <<< 96)) |||
        (BitVec.ofNat 256 z <<< 32)) = high p ++ adrs 0 tree typ leaf z i)
    (hc : c < 17) (hs : sig.length = 6732) :
    high (opening H sig p (addr₀ p d ||| (3 <<< 96)) (forsIndex d c) (20 + 220*c)) =
      Gen.climb (Gen.forsNode H (high p) tree leaf c)
        (Gen.forsNode H (high p) tree leaf c 0 (idx d c) ((sig.drop (20 + 220*c)).take 20))
        (idx d c) ((List.range 10).map fun z ↦ (sig.drop (20 + 220*c + 20 + 20*z)).take 20) := by
  have hT := toNat_forsIndex d c hc
  have hidx : idx d c < 1024 := by
    rw [idx, BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb : ∀ z i : ℕ, z < 2^32 → i < 2^32 →
      header p (BitVec.ofNat 256 i ||| (addr₀ p d ||| (3 <<< 96)) ||| (BitVec.ofNat 256 z <<< 32)) =
        high p ++ adrs 0 tree 3 leaf z i := fun z i hz hi ↦ hhdr 3 z i (by norm_num) hz hi
  have hleaf : header p (forsIndex d c ||| (addr₀ p d ||| (3 <<< 96))) =
      high p ++ adrs 0 tree 3 leaf 0 (idx d c + 1024*c) := by
    rw [← hb 0 _ (by norm_num) (by omega)]
    congr 1
    have : forsIndex d c = BitVec.ofNat 256 (idx d c + 1024*c) := by
      apply BitVec.eq_of_toNat_eq
      rw [hT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    simp
  rw [opening, path_climb H sig p _ _ _ _ (high p) (fun z i ↦ adrs 0 tree 3 leaf z i) hhash hb
      (by omega) 10 (by norm_num), hT, hhash, hleaf, hload _ (by omega),
    climb_congr _ (Gen.forsNode H (high p) tree leaf c) _ _ (idx d c)]
  · show Gen.climb _ (Gen.th H (high p) _ _) _ _ = Gen.climb _ (Gen.th H (high p) _ _) _ _
    congr 3
    simp only [A]
    omega
  · intro z hz
    funext x
    show Gen.th H (high p) _ _ = Gen.th H (high p) _ _
    congr 2
    simp only [A]
    interval_cases z <;> omega
  · intro z hz
    interval_cases z <;> omega

private theorem zip_map_range {α β : Type} (f : ℕ → α) (g : ℕ → β) (n : ℕ) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i ↦ (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- The forest of the verifier is `Gen.forsPkFromSig`. -/
theorem forest_aux (H : Hashes Id) (sig : Bytes) (p d : Wd) (tree leaf : ℕ)
    (hhash : ∀ bs, high (hash H bs) = (H.keccak256 bs).take 20)
    (hload : ∀ off, off + 20 ≤ sig.length → high (load sig off) = (sig.drop off).take 20)
    (hhdr : ∀ typ z i : ℕ, typ < 256 → z < 2^32 → i < 2^32 →
      header p (BitVec.ofNat 256 i ||| (addr₀ p d ||| (BitVec.ofNat 256 typ <<< 96)) |||
        (BitVec.ofNat 256 z <<< 32)) = high p ++ adrs 0 tree typ leaf z i)
    (hs : sig.length = 6732) :
    high (forest H sig p d) =
      Gen.forsPkFromSig H (high p) tree leaf ((List.range 17).map (idx d)) ((sig.drop 20).take 3740) := by
  have hroot : header p (addr₀ p d ||| (4 <<< 96)) = high p ++ adrs 0 tree 4 leaf 0 0 := by
    rw [← hhdr 4 0 0 (by norm_num) (by norm_num) (by norm_num)]
    simp
  have hch : chunks ((sig.drop 20).take 3740) ((A + 1) * N) =
      (List.range 17).map fun c ↦ (sig.drop (20 + 220*c)).take 220 := by
    rw [chunks, show (A + 1) * N = 220 from rfl, toChunks_mul 220 (by norm_num) 17 _ (by simp; omega)]
    refine List.map_congr_left fun c hc ↦ ?_
    have hc := List.mem_range.mp hc
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    congr 2
    omega
  unfold forest Gen.forsPkFromSig
  rw [hhash, hroot, hch, zip_map_range, zipIdx_map_range]
  simp only [id_bind, mapM_id, List.map_map]
  show _ = (H.keccak256 (high p ++ adrs 0 tree 4 leaf 0 0 ++ _)).take 20
  rw [List.flatMap_def]
  congr 4
  refine List.map_congr_left fun c hc ↦ ?_
  have hc := List.mem_range.mp hc
  rw [opening_aux H sig p d tree leaf c hhash hload hhdr hc hs]
  have h2 : chunks ((List.take 220 (List.drop (20 + 220 * c) sig)).drop 20) 20 =
      (List.range 10).map fun z ↦ (sig.drop (20 + 220 * c + 20 + 20 * z)).take 20 := by
    rw [List.drop_take, List.drop_drop, ← chunks_take sig _ 10 (by omega)]
  show _ = Gen.climb _ (Gen.forsNode H (high p) tree leaf c 0 (idx d c)
    ((List.take 220 (List.drop (20 + 220 * c) sig)).take 20)) _
      (chunks ((List.take 220 (List.drop (20 + 220 * c) sig)).drop 20) 20)
  rw [h2, List.take_take, Nat.min_eq_left (by norm_num)]

theorem forest_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p d : Wd) (hs : sig.length = 6732) :
    high (forest H sig p d) = Gen.forsPkFromSig H (high p) (position (pos d) 0).1
      (position (pos d) 0).2 ((List.range 17).map (idx d)) ((sig.drop 20).take 3740) :=
  forest_aux H sig p d _ _ (high_hash H hH) (high_load sig)
    (fun typ z i ht hz hi ↦ header₀ p d typ z i ht hz hi) hs

end leanSphincs.Evm
