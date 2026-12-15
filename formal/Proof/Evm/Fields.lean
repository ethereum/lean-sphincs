module

public import Proof.Evm.Blocks

@[expose] public section

/-! The fields the verifier reads from the digest `d`, and the addresses it builds from them. -/

namespace leanSphincs.Evm
open Spec

/-- The hypertree index: 25 bits of tree above 5 bits of leaf. -/
def pos (d : Wd) : ℕ := (d >>> 48 &&& 0x1ffffff).toNat * 32 + (d >>> 40 &&& 31).toNat

/-- The `i`-th FORS index, 10 bits. -/
def idx (d : Wd) (i : ℕ) : ℕ := (d >>> (246-10*i) &&& 1023).toNat

/-- The 42 bytes `P ‖ ADRSc` that precede each tweakable hash input. -/
def ad (p : Wd) (l tree typ leaf z i : ℕ) : Bytes := high p ++ adrs l tree typ leaf z i

/-- The words `a` (key address), `b` (tree address) and `t` (leaf) of one layer encode
`(l, tree, leaf)`. -/
structure LayerAddr (p a b t : Wd) (l tree leaf : ℕ) : Prop where
  leaf_eq : t.toNat = leaf
  tree_eq : ∀ z i : ℕ, z < 2^32 → i < 2^32 →
    header p (BitVec.ofNat 256 i ||| b ||| (BitVec.ofNat 256 z <<< 32)) = ad p l tree 2 0 z i
  key_eq : ∀ typ : ℕ, typ < 256 →
    header p (a ||| (BitVec.ofNat 256 typ <<< 96)) = ad p l tree typ leaf 0 0

end leanSphincs.Evm
