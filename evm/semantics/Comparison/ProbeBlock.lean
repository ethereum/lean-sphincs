import Comparison.GeasReadback

namespace Comparison.Window
open leanSphincs leanSphincs.Evm Spec

/-- The ordinary instructions in the probe, specialized to preallocated memory.
`load` is the particular interpreter's MLOAD; `words` is its active word count. -/
inductive One (load : Nat → Wd) (words : Nat) : UInt8 → Nat → List Wd → Nat → List Wd → Prop where
  | gas {g : Nat} {xs : List Wd} (paid : 2 ≤ g) (space : xs.length < 1024) :
      One load words 0x5a g xs (g - 2) (BitVec.ofNat 256 (g - 2) :: xs)
  | push0 {g : Nat} {xs : List Wd} (paid : 2 ≤ g) (space : xs.length < 1024) :
      One load words 0x5f g xs (g - 2) (0 :: xs)
  | dup {g : Nat} {xs : List Wd} {x : Wd} (n : Fin 16) (paid : 3 ≤ g) (space : xs.length < 1024) (get : xs[n.val]? = some x) :
      One load words (UInt8.ofNat (128 + n.val)) g xs (g - 3) (x :: xs)
  | swap {g : Nat} {xs : List Wd} {x y : Wd} (n : Fin 16) (paid : 3 ≤ g) (get : xs[n.val]? = some y) :
      One load words (UInt8.ofNat (144 + n.val)) g (x :: xs) (g - 3) (y :: xs.set n.val x)
  | mload {g xs} {x : Wd} (paid : 3 ≤ g) (fits : x.toNat + 32 ≤ 32 * words) :
      One load words 0x51 g (x :: xs) (g - 3) (load x.toNat :: xs)
  | add {g xs x y} (paid : 3 ≤ g) : One load words 0x01 g (x :: y :: xs) (g - 3) ((x + y) :: xs)
  | and {g xs x y} (paid : 3 ≤ g) : One load words 0x16 g (x :: y :: xs) (g - 3) ((x &&& y) :: xs)
  | sub {g xs x y} (paid : 3 ≤ g) : One load words 0x03 g (x :: y :: xs) (g - 3) ((x - y) :: xs)

inductive Block (load : Nat → Wd) (words : Nat) : Bytes → Nat → List Wd → Nat → List Wd → Prop where
  | nil {g xs} : Block load words [] g xs g xs
  | cons {byte bs g xs g' ys left zs} : One load words byte g xs g' ys → Block load words bs g' ys left zs →
      Block load words (byte :: bs) g xs left zs

end Comparison.Window
