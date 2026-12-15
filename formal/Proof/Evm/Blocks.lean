module

public import Proof.Spec.Twin

@[expose] public section

namespace leanSphincs.Evm
open Spec

abbrev Wd := BitVec 256

def bytes (w : Wd) : Bytes := be 32 w.toNat
def high (w : Wd) : Bytes := (bytes w).take 20
def word (b : Bytes) : Wd := BitVec.ofNat 256 (toNat b)
def load (b : Bytes) (i : ℕ) : Wd := word (((b.drop i).take 32) ++ List.replicate (32 - (b.drop i).length) 0)
def hash (H : Hashes Id) (b : Bytes) : Wd := word (H.keccak256 b)
def Sized (H : Hashes Id) := ∀ b, (H.keccak256 b).length = 32

def packed (d : Wd) : Wd :=
  let a := (d >>> 96 &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f) +
    (d >>> 100 &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
  let b := (a &&& 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff) +
    (a >>> 8 &&& 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff)
  (b * 0x1000100010001000100010001000100010001) >>> 144 &&& 65535

def nibble (d : Wd) (i : ℕ) := ((d <<< (4*i)) >>> 252).toNat

def tail (p : Wd) := (p <<< 80) &&& 0xffffffffffffffffffff00000000000000000000000000000000000000000000
def base₀ (p d : Wd) := tail p ||| ((d <<< 56) &&& 0x1ffffff00000000000000000000000000)
def addr₀ (p d : Wd) := base₀ p d ||| ((d <<< 24) &&& 0x1f0000000000000000)
def base₁ (p d : Wd) := tail p ||| ((d <<< 51) &&& 0xfffff00000000000000000000000000)
def addr₁ (p d : Wd) := base₁ p d ||| ((d <<< 16) &&& 0x1f0000000000000000) ||| (1 <<< 168)
def addr₂ (p d : Wd) := tail p ||| ((d <<< 11) &&& 0xfffff0000000000000000) ||| (2 <<< 168)
def header (p a : Wd) := (bytes p).take 10 ++ bytes a

def path (H : Hashes Id) (sig : Bytes) (p a t : Wd) (off : ℕ) (v : Wd) : ℕ → Wd
  | 0 => v
  | z+1 =>
    let left := high (path H sig p a t off v z)
    let right := (sig.drop (off + 20*z)).take 20
    hash H (header p ((t >>> (z+1)) ||| a ||| (BitVec.ofNat 256 (z+1) <<< 32)) ++
      if (t >>> z) &&& 1 = 0 then left ++ right else right ++ left)

def opening (H : Hashes Id) (sig : Bytes) (p a t : Wd) (off : ℕ) :=
  path H sig p a t (off+20) (hash H (header p (t ||| a) ++ high (load sig off))) 10

def forsIndex (d : Wd) (i : ℕ) := ((d >>> (246-10*i)) &&& 1023) ||| BitVec.ofNat 256 (1024*i)
def forest (H : Hashes Id) (sig : Bytes) (p d : Wd) :=
  hash H (header p (addr₀ p d ||| (4 <<< 96)) ++ (List.range 17).flatMap fun i =>
    high (opening H sig p (addr₀ p d ||| (3 <<< 96)) (forsIndex d i) (20+220*i)))

def links (H : Hashes Id) (hdr : Bytes) (v : Wd) (x : ℕ) :=
  (List.range' x (15-x)).foldl (fun w j => hash H (hdr ++ [UInt8.ofNat j] ++ high w)) v

def chains (H : Hashes Id) (sig : Bytes) (p a d : Wd) (off : ℕ) :=
  hash H (header p (a ||| (1 <<< 96)) ++ (List.range 40).flatMap fun i =>
    high (links H ((header p a).take 37 ++ [UInt8.ofNat i,0,0,0])
      (load sig (off+4+20*i)) (nibble d i)))

def encoding (H : Hashes Id) (sig : Bytes) (p a v : Wd) (off : ℕ) :=
  hash H (header p (a ||| (7 <<< 96)) ++ high v ++ (sig.drop off).take 4)

def layer (H : Hashes Id) (sig : Bytes) (p a b t v : Wd) (off height : ℕ) : Option Wd :=
  let d := encoding H sig p a v off
  if packed d = 375 then some (path H sig p b t (off+804) (chains H sig p a d off) height)
  else none

def digest (H : Hashes Id) (sig : Bytes) (p r m n : Wd) :=
  hash H (high (load sig 0) ++ high p ++ high r ++ FRAME ++ bytes m ++ (bytes n).take 8)

def finish (p r n v : Wd) : Bool :=
  decide (((p <<< 160) ||| (n <<< 64)) = 0) &&
    decide ((v &&& 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000) = r)

def checkLayers (x : Option Wd) (f g : Wd → Option Wd) (k : Wd → Bool) :=
  x.elim false fun u => (f u).elim false fun v => (g v).elim false k

def verify (H : Hashes Id) (sig : Bytes) (p r m n : Wd) : Bool :=
  if sig.length ≠ 6772 then false else
  let d := digest H sig p r m n
  checkLayers
    (layer H sig p (addr₀ p d) (base₀ p d ||| (2 <<< 96)) ((d >>> 40) &&& 31)
      (forest H sig p d) 3760 5)
    (fun x => layer H sig p (addr₁ p d) (base₁ p d ||| (1 <<< 168) ||| (2 <<< 96))
      ((d >>> 48) &&& 31) x 4664 5)
    (fun y => layer H sig p (addr₂ p d) (tail p ||| (2 <<< 168) ||| (2 <<< 96))
      ((d >>> 53) &&& 0xfffff) y 5568 20)
    (finish p r n)

end leanSphincs.Evm
