module

public import Model.Quantum.Oracles

@[expose] public section

/-!
The random-oracle game replaces Keccak-256 and SHAKE256 with two independent tables.
This is an ideal replacement: we do not assume that one permutation induces both tables.
Key generation, signing and verification all use the same fixed pair.
-/

namespace leanSphincs.QuantumGame.HashScheme

open Spec (Bytes N LAYERS K A V W T MSG_LEN SIG ATTEMPTS Profile TAG FRAME CHAIN WOTS_PK TREE
  FORS_TREE FORS_ROOTS WOTS_PRF FORS_PRF ENCODING SURROGATE KEYS be toNat chunks adrs position
  SecretKey)
open _root_.Quantum.Qrom QuantumBridge

/-- The two hash functions used throughout one run. -/
structure Functions where
  /-- The digest of the input bytes. -/
  keccak256 : Bytes → Bytes
  /-- The expansion of the input bytes, read to the requested length. -/
  shake256 : Bytes → ℕ → Bytes

/-! ## Tree traversal and addressed hashes -/

/-- Build the levels from the leaves up, hashing adjacent pairs from left to right. -/
def merkle (node : ℕ → ℕ → Bytes → Id Bytes) :
    (height : ℕ) → List Bytes → Id (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun i ↦
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      pure (levels ++ [high])

/-- Follow a leaf's path to the root. Each bit of `index`, low bit first, orders the siblings. -/
def climb (node : ℕ → ℕ → Bytes → Id Bytes) (value : Bytes) (index : ℕ) (path : List Bytes) :
    Id Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

variable (H : Functions)

/-- Prefix `x` with the public parameter and address, then keep the first `N` digest bytes. -/
def th (P address x : Bytes) : Id Bytes :=
  pure ((H.keccak256 (P ++ address ++ x)).take N)

/-- Derive `count` secrets of `N` bytes each from one expansion at the given address. -/
def secrets (P S : Bytes) (count : ℕ) (address : Bytes) : Id (List Bytes) :=
  pure (chunks (H.shake256 (P ++ address ++ S) (count * N)) N)

/-! ## WOTS+C: one key per leaf -/

/-- Advance chain `i` from `start` to `stop` using a distinct address for each step. -/
def chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) : Id Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ th H P (adrs layer tree CHAIN leaf i j) value) value

/-- Read the first `V` four-bit digits of the message and counter hash, most significant first. -/
def digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) : Id (List ℕ) :=
  let h := toNat (H.keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter))
  pure ((List.range V).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

/-- Derive the starting values of all `V` chains at this leaf. -/
def wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) : Id (List Bytes) :=
  secrets H P S V (adrs layer tree WOTS_PRF leaf)

/-- Hash the concatenated chain endpoints to obtain the one-time public key. -/
def wotsPk (P S : Bytes) (layer tree leaf : ℕ) : Id Bytes := do
  let starts ← wotsSecrets H P S layer tree leaf
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain H P layer tree leaf i x 0 (W - 1)
  th H P (adrs layer tree WOTS_PK leaf) ends.flatten

/-- Starting at `c`, return the first counter whose digits sum to `T` and those digits,
or `none` after `attempts` tries. -/
def wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    (attempts c : ℕ) → Id (Option (ℕ × List ℕ))
  | 0, _ => pure none
  | attempts + 1, c => do
      let x ← digits H P layer tree leaf M (be 4 c)
      if x.sum = T then pure (some (c, x)) else wotsCounter P layer tree leaf M attempts (c + 1)

/-- Write the four-byte big-endian counter followed by each chain's value at its digit. -/
def wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) : Id (Option Bytes) := do
  let some (c, x) ← wotsCounter H P layer tree leaf M ATTEMPTS 0 | pure none
  let starts ← wotsSecrets H P S layer tree leaf
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain H P layer tree leaf i start 0 (x.getD i 0)
  pure (some (be 4 c ++ values.flatten))

/-- Reject a wrong digit sum. Otherwise finish the chains and hash their endpoints. -/
def wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) : Id (Option Bytes) := do
  let x ← digits H P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then pure none else do
    let ends ← (chunks (sig.drop 4) N).zipIdx.mapM fun (value, i) ↦
      chain H P layer tree leaf i value (x.getD i 0) (W - 1)
    some <$> th H P (adrs layer tree WOTS_PK leaf) ends.flatten

/-- Hash a pair of children at the parent's layer, tree, height and index. -/
def treeNode (P : Bytes) (layer tree : ℕ) : ℕ → ℕ → Bytes → Id Bytes :=
  fun z i x ↦ th H P (adrs layer tree TREE 0 z i) x

/-! ## FORS: one opening per tree -/

/-- Number nodes at each height across all FORS trees, offsetting the index by tree `c`. -/
def forsNode (P : Bytes) (tree leaf c : ℕ) : ℕ → ℕ → Bytes → Id Bytes :=
  fun z i x ↦ th H P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

/-- Return the hash of the roots and the openings, each a selected secret followed by its path. -/
def forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) : Id (Bytes × Bytes) := do
  let (roots, sig) ← indices.zipIdx.foldlM (fun (roots, sig) (s, c) ↦ do
    let node := forsNode H P tree leaf c
    let sk ← secrets H P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
    let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
    let levels ← merkle node A leaves
    let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    pure (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten))
    (([] : Bytes), ([] : Bytes))
  let key ← th H P (adrs 0 tree FORS_ROOTS leaf) roots
  pure (key, sig)

/-- Hash each disclosed secret, climb its path and hash the resulting roots in tree order. -/
def forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) : Id Bytes := do
  let roots ← (indices.zip (chunks sig ((A + 1) * N))).zipIdx.mapM fun ((s, opening), c) ↦ do
    let node := forsNode H P tree leaf c
    let leafHash ← node 0 s (opening.take N)
    climb node leafHash s (chunks (opening.drop N) N)
  th H P (adrs 0 tree FORS_ROOTS leaf) roots.flatten

/-! ## Key generation, signing and verification -/

/-- The first 22 bytes give `K` FORS indices of `A` bits each, most significant bits first.
The low 25 bits of the next big-endian word and the low 5 bits of the next byte select the
hypertree position, with the bottom leaf in the low 5 bits. -/
def digest (R P root m : Bytes) : Id (ℕ × List ℕ) :=
  let d := H.keccak256 (R ++ P ++ root ++ FRAME ++ m)
  let bits := toNat (d.take 22)
  let index := toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5
  pure (index, (List.range K).map fun c ↦ bits / 2 ^ (176 - A * (c + 1)) % 2 ^ A)

/-- Keep the subtree of the first `2^b` top-layer leaves. Use a surrogate as the right sibling
at each remaining level up to height 20. The public key is `P` followed by the root. -/
def keygen (S : Bytes) (b : ℕ) : Id (Bytes × SecretKey) := do
  let o := H.shake256 (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let node := treeNode H P 2 0
  let leaves ← (List.range (2 ^ b)).mapM fun j ↦ wotsPk H P S 2 0 j
  let kept ← merkle node b leaves
  let surrogates ← if b < 20 then secrets H P S (20 - b) (adrs 2 0 SURROGATE) else pure []
  let root ← surrogates.zipIdx.foldlM (fun root (surrogate, j) ↦ node (b + j + 1) 0 (root ++ surrogate))
    ((kept.getD b []).getD 0 [])
  pure (P ++ root, ⟨S, P, prf, root, b, kept, surrogates⟩)

/-- Try at most `attempts` consecutive `N`-byte values from `R`, big-endian with wraparound.
Return the first that selects a kept top leaf, together with its digest indices. -/
def randomizer (sk : SecretKey) (m : Bytes) :
    (attempts R : ℕ) → Id (Option (Bytes × ℕ × List ℕ))
  | 0, _ => pure none
  | attempts + 1, R => do
      let (index, indices) ← digest H (be N R) sk.P sk.root m
      if (position index 2).2 < 2 ^ sk.b then pure (some (be N R, index, indices))
      else randomizer sk m attempts ((R + 1) % 2 ^ (8 * N))

/-- Append the authentication path to the WOTS+C signature and return the tree root.
Rebuild lower trees; at the top use the kept subtree and surrogates. -/
def signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) : Id (Option (Bytes × Bytes)) := do
  let (tree, leaf) := position index layer
  let some wots ← wotsSign H sk.P sk.S layer tree leaf M | pure none
  if layer < 2 then
    let height := LAYERS.getD layer 0
    let leaves ← (List.range (2 ^ height)).mapM fun j ↦ wotsPk H sk.P sk.S layer tree j
    let levels ← merkle (treeNode H sk.P layer tree) height leaves
    let path := (List.range height).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten, (levels.getD height []).getD 0 []))
  else
    let path := (List.range sk.b).map fun z ↦ (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten ++ sk.surrogates.flatten, sk.root))

/-- Sign the FORS key and then each successive root. Return `none` for a wrong message length
or if the randomizer or any WOTS+C counter search exhausts `ATTEMPTS` tries. -/
def sign (sk : SecretKey) (m : Bytes) : Id (Option Bytes) := do
  if m.length ≠ MSG_LEN then pure none else do
    let o := H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)
    let some (R, index, indices) ← randomizer H sk m ATTEMPTS (toNat (o.take N)) | pure none
    let (tree, leaf) := position index 0
    let (M, fors) ← forsSign H sk.P sk.S tree leaf indices
    let some (sig0, M) ← signLayer H sk index 0 M | pure none
    let some (sig1, M) ← signLayer H sk index 1 M | pure none
    let some (sig2, _) ← signLayer H sk index 2 M | pure none
    pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

/-- Recover the WOTS+C key and follow its authentication path to the layer's root. -/
def verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) : Id (Option Bytes) := do
  let (tree, leaf) := position index layer
  let some pk ← wotsPkFromSig H P layer tree leaf M (sig.take (4 + V * N)) | pure none
  some <$> climb (treeNode H P layer tree) pk leaf (chunks (sig.drop (4 + V * N)) N)

/-- Reject wrong key, message or signature lengths and invalid digit sums. Accept only if
the three layers lead from the recovered FORS key to the public root. -/
def verify (pk m sig : Bytes) : Id Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) ← digest H (sig.take N) P root m
    let (tree, leaf) := position index 0
    let M ← forsPkFromSig H P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    let some M ← verifyLayer H P index 0 M (s0.take (4 + V * N + 5 * N)) | pure false
    let s1 := s0.drop (4 + V * N + 5 * N)
    let some M ← verifyLayer H P index 1 M (s1.take (4 + V * N + 5 * N)) | pure false
    let s2 := s1.drop (4 + V * N + 5 * N)
    let some M ← verifyLayer H P index 2 M s2 | pure false
    pure (M == root)

/-! ## The honest participant and the oracle tables -/

/-- Generate the key from the seed and let the verifier handle arbitrary signature bytes. -/
def honest (p : Profile) (s : Seed) (H : Functions) : Honest :=
  let k := (keygen H s.toList p.b).run
  ⟨k.1, fun m ↦ (sign H k.2 m.toList).run, fun f ↦ (verify H k.1 f.1.toList f.2).run⟩

/-- The bytes of a bit vector, least significant byte first. -/
def bytes (count : ℕ) (value : BitVec (8 * count)) : Bytes :=
  List.ofFn fun index : Fin count ↦ UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- Read a 32-byte digest or a prefix of the 20,480-byte expansion at the encoded input.
All SHAKE lengths select prefixes of the same response; the length is not part of the address. -/
def romHashes {D : Type} (enc : Bytes → D) (H : D → DigestResponse)
    (X : D → ExpansionResponse) : Functions where
  keccak256 m := bytes 32 ((bitsEquiv 256).symm (H (enc m)))
  shake256 m l := (bytes 20480 ((bitsEquiv (8 * 20480)).symm (X (enc m)))).take l

end leanSphincs.QuantumGame.HashScheme
