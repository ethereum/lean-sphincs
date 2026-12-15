module

public import Proof.Evm.Runtime

@[expose] public section

namespace leanSphincs.Evm
open Spec

/-- The last WOTS store touches bytes 918 through 949. -/
abbrev Run (H : Hashes Id) (c : Input) (out : Bytes) := Runs program H c 950 out

theorem Runs.more {code : Program} {H : Hashes Id} {c : Input} {cap : ℕ} {out : Bytes}
    {pc : ℕ} {st : List Wd} {μ : Mem} {gas g : ℕ}
    (h : Runs code H c cap out pc st μ gas) (le : gas ≤ g) : Runs code H c cap out pc st μ g := by
  cases h with
  | jump body exit dest paid cont => exact .jump body exit dest (paid.trans le) cont
  | branch body exit dest paid cont => exact .branch body exit dest (paid.trans le) cont
  | ret body exit fits paid result => exact .ret body exit fits (paid.trans le) result

/-- Offset from the argument head, after the dispatcher's uint64 check. -/
def sigBase (c : Input) : ℕ := (load c.data 132).toNat % 2^64 + 36

def base (c : Input) : Wd := BitVec.ofNat 256 (sigBase c)

def ptr (c : Input) (i : ℕ) : Wd := base c + BitVec.ofNat 256 i

theorem sigBase_lt (c : Input) : sigBase c < 2^65 := by unfold sigBase; omega

theorem base_nat (c : Input) : (base c).toNat = sigBase c := by
  have := sigBase_lt c
  rw [base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ptr_nat (c : Input) (i : ℕ) (hi : i ≤ 6732) : (ptr c i).toNat = sigBase c + i := by
  have := sigBase_lt c
  rw [ptr, BitVec.toNat_add, base_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

def abi (sig : Bytes) (p r m n : Wd) : Input :=
  ⟨[0xf2,0xfd,0x7e,0x98] ++ bytes p ++ bytes r ++ bytes m ++ bytes n ++
    be 32 160 ++ be 32 sig.length ++ sig ++ List.replicate ((32-sig.length%32)%32) 0, 0⟩

structure Calldata (c : Input) (sig : Bytes) : Prop where
  len : sig.length = 6732
  loadAt : ∀ i : ℕ, i+32 ≤ 6732 → load c.data (sigBase c+i) = load sig i
  copyAt : ∀ i n : ℕ, i+n ≤ 6732 → slice c.data (sigBase c+i) n = (sig.drop i).take n

def Seed (μ : Mem) (p : Wd) : Prop := μ 0 10 = (bytes p).take 10 ∧ μ 96 10 = (bytes p).take 10

def answer (v : Bool) := bytes (if v then 1 else 0)

end leanSphincs.Evm
