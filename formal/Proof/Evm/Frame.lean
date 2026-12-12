module

public import Proof.Evm.Runtime

@[expose] public section

namespace leanSphincs.Evm
open Spec

abbrev Run (H : Hashes Id) (c : Input) (out : Bytes) := Runs program H c 1024 out

theorem Runs.more {code : Program} {H : Hashes Id} {c : Input} {cap : ℕ} {out : Bytes}
    {pc : ℕ} {st : List Wd} {μ : Mem} {gas g : ℕ}
    (h : Runs code H c cap out pc st μ gas) (le : gas ≤ g) : Runs code H c cap out pc st μ g := by
  cases h with
  | jump body exit dest paid cont => exact .jump body exit dest (paid.trans le) cont
  | branch body exit dest paid cont => exact .branch body exit dest (paid.trans le) cont
  | ret body exit fits paid result => exact .ret body exit fits (paid.trans le) result

def ptr (i : ℕ) := BitVec.ofNat 256 (196+i)

def abi (sig : Bytes) (p r m n : Wd) : Input :=
  ⟨[0xf2,0xfd,0x7e,0x98] ++ bytes p ++ bytes r ++ bytes m ++ bytes n ++
    be 32 160 ++ be 32 sig.length ++ sig ++ List.replicate ((32-sig.length%32)%32) 0, 0⟩

structure Calldata (c : Input) (sig : Bytes) : Prop where
  len : sig.length = 6732
  loadAt : ∀ i : ℕ, i+32 ≤ 6732 → load c.data (196+i) = load sig i
  copyAt : ∀ i n : ℕ, i+n ≤ 6732 → slice c.data (196+i) n = (sig.drop i).take n

def Seed (μ : Mem) (p : Wd) : Prop := μ 0 10 = (bytes p).take 10 ∧ μ 96 10 = (bytes p).take 10

def answer (v : Bool) := bytes (if v then 1 else 0)

end leanSphincs.Evm
