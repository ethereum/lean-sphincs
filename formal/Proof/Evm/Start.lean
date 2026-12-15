module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm
open Spec

def finalStack (p r n : Wd) : List Wd :=
  [0x2e43, p, 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000, r, n]

def topStack (c : Input) (p r n d : Wd) : List Wd :=
  0x2e34 :: 0x2000000000000000002000000000000000000000000 :: 6372 :: 0xfffff ::
    tail p :: d :: base c :: finalStack p r n

def midStack (c : Input) (p r n d : Wd) : List Wd := 0x2dfd :: topStack c p r n d

def lowStack (c : Input) (p r n d : Wd) : List Wd := 0x2d7f :: midStack c p r n d

def forestStack (c : Input) (p r n d : Wd) : List Wd :=
  0x2d54 :: addr₀ p d :: 0x2d69 :: (2 <<< 96) :: base₀ p d :: lowStack c p r n d

def saved (c : Input) (a d : Wd) (xs : List Wd) : List Wd := base c :: 3540 :: 1023 :: a :: d :: xs

private def frameWord : Wd := 0x126c65616e535048494e43533a3136302d7631000000000000000000000000

private theorem frameWord_high : high frameWord = FRAME := by decide +kernel

private def digestMem (μ : Mem) (rand p r m n : Wd) : Mem :=
  store (store (store (store (store (store μ 0 rand) 20 p) 40 r) 60 frameWord) 80 m) 112 n

private theorem digestMem_read (μ : Mem) (rand p r m n : Wd) :
    digestMem μ rand p r m n 0 120 =
      high rand ++ high p ++ high r ++ FRAME ++ bytes m ++ (bytes n).take 8 := by
  change ((((([] ++ high rand ++ []) ++ high p ++ []) ++ high r ++ []) ++ high frameWord ++ []) ++
    (bytes m).take 32 ++ []) ++ (bytes n).take 8 ++ [] = _
  rw [frameWord_high, List.take_of_length_le (show (bytes m).length ≤ 32 by rw [length_bytes])]
  simp

private def initMem (μ : Mem) (p d : Wd) :=
  store (store (store μ 0 p) 96 p) 106 (addr₀ p d ||| (4 <<< 96))

private theorem initMem_seed (μ : Mem) (p d : Wd) : Seed (initMem μ p d) p := by
  have e : [] ++ (bytes p).take 10 ++ [] = (bytes p).take 10 := by simp
  exact ⟨e,e⟩

private theorem initMem_header (μ : Mem) (p d : Wd) :
    initMem μ p d 96 42 = header p (addr₀ p d ||| (4 <<< 96)) := by
  change ([] ++ (bytes p).take 10 ++ []) ++ (bytes _).take 32 ++ [] = _
  simp [header, List.take_of_length_le (length_bytes _).le]

private theorem first_index (d : Wd) : d >>> 246 = forsIndex d 0 := by
  change d >>> 246 = ((d >>> 246) &&& (1023 : Wd)) ||| 0#256
  rw [BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1023 : Wd).toNat = 2^10 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt]
  have := d.isLt
  omega

set_option maxRecDepth 4096 in
private theorem setup (H : Hashes Id) (c : Input) (μ : Mem) (p r m n : Wd) :
    let u := digestMem μ (load c.data (base c).toNat) p r m n
    let d := hash H (u 0 120)
    let a := addr₀ p d ||| (3 <<< 96)
    Body program H c 950 0x2a75 [m,p,base c,r,n] μ b2a75
      (0xa9 :: (d >>> 246) :: a :: ptr c 20 :: 0x2ba4 :: saved c a d (forestStack c p r n d))
      (initMem u p d) 294 144 := by
  exact ⟨fetch_2a75, by change 5 + 82 ≤ 1024; decide, by block_rfl, by decide⟩

theorem start_run (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p r m n : Wd)
    (g : ℕ) (hc : Calldata c sig)
    (k : let d := digest H sig p r m n
         let a := addr₀ p d ||| (3 <<< 96)
         ∀ ν : Mem, Seed ν p → ν 96 42 = header p (addr₀ p d ||| (4 <<< 96)) →
           Run H c out 0xa9 (forsIndex d 0 :: a :: ptr c 20 :: 0x2ba4 ::
             saved c a d (forestStack c p r n d)) ν g) :
    Run H c out 0x2a75 [m,p,base c,r,n] μ (g+302) := by
  have b := setup H c μ p r m n
  dsimp only at b k
  rw [base_nat, ← Nat.add_zero (sigBase c), hc.loadAt 0 (by decide), digestMem_read, first_index] at b
  exact .jump b rfl dest_a9 (by omega) (k _ (initMem_seed _ _ _) (initMem_header _ _ _))

end leanSphincs.Evm
