import Comparison.ProbeBlock

namespace Comparison.Window
open leanSphincs leanSphincs.Evm Spec
open Eth.Harness (afterCall)
open Eth.Harness.Probe (Region)

/-- Caller data at the first GAS. `cd` addresses the length word of a bytes
object, not its payload. No gas grant, call result or refund is assumed. -/
structure Layout (c : Input) (cd : Wd) (rest : List Wd) (code mem : ByteArray)
    (pc g active : Nat) : Prop where
  region : Region code pc (gasWindow ++ gasDelta)
  pcFits : pc + 17 < 2^256
  space : rest.length + 8 ≤ 1024
  gas : 77892 ≤ g
  fits : g < 2^256
  allocated : cd.toNat + 32 + c.data.length ≤ 32 * active
  noWrap : 32 * active < 2^256
  length : (word (slice mem.data.toList cd.toNat 32)).toNat = c.data.length
  data : slice mem.data.toList (cd.toNat + 32) c.data.length = c.data
  value : c.value = 0

def start (cd aw cont : Wd) (rest : List Wd) := cd :: 0 :: 32 :: cont :: aw :: rest

def first (g : Nat) := BitVec.ofNat 256 (g - 2)
def request (g : Nat) := BitVec.ofNat 256 (g - 25)
def second (after : Nat) := BitVec.ofNat 256 (after - 13)
def charge (g after : Nat) := first g - second after
def bit (d : Option Bool) : Wd := if d = some true then 1 else 0

def saved (g : Nat) (cont : Wd) (rest : List Wd) := cont :: first g :: rest

def args (g : Nat) (cd aw cont len : Wd) (rest : List Wd) :=
  request g :: aw :: (cd + 32) :: len :: 0 :: 32 :: saved g cont rest

def readings (g after : Nat) (cont : Wd) (rest : List Wd) (d : Option Bool) :=
  second after :: first g :: cont :: bit d :: rest

def result (g after : Nat) (cont : Wd) (rest : List Wd) (d : Option Bool) :=
  charge g after :: first g :: cont :: bit d :: rest

variable {c : Input} {cd aw cont : Wd} {rest : List Wd} {code mem : ByteArray} {pc g active : Nat}

theorem Layout.regions (p : Layout c cd rest code mem pc g active) :
    Region code pc (gasWindow.take 9) ∧ code[pc + 9]? = some 0xfa ∧
    Region code (pc + 10) afterCall ∧ Region code (pc + 15) gasDelta := by
  have r : Region code pc ((gasWindow.take 9) ++ 0xfa :: (afterCall ++ gasDelta)) := p.region
  exact ⟨r.split.1, r.split.2.head, r.split.2.tail.split⟩

theorem Layout.offset (p : Layout c cd rest code mem pc g active) :
    (cd + 32).toNat = cd.toNat + 32 := by
  have := p.allocated
  have := p.noWrap
  rw [BitVec.toNat_add, show (32 : Wd).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem Layout.request (p : Layout c cd rest code mem pc g active) :
    (request g).toNat = g - 25 := Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt p.fits)

theorem prepare (p : Layout c cd rest code mem pc g active) (load : Nat → Wd) (aw cont : Wd) :
    Block load active (gasWindow.take 9) g (start cd aw cont rest) (g-25)
      (args g cd aw cont (load cd.toNat) rest) := by
  have := p.gas
  have := p.allocated
  have := p.space
  unfold start
  refine .cons (.gas (by omega) (by simp; omega)) ?_
  refine .cons (.swap (y := aw) 4 (by omega) rfl) ?_
  refine .cons (.dup (x := 32) 3 (by omega) (by simp; omega) rfl) ?_
  refine .cons (.dup (x := cd) 2 (by omega) (by simp; omega) rfl) ?_
  refine .cons (.mload (by omega) (by omega)) ?_
  refine .cons (.swap (y := cd) 2 (by omega) rfl) ?_
  refine .cons (.add (by omega)) ?_
  refine .cons (.swap (y := aw) 0 (by omega) rfl) ?_
  refine .cons (.gas (by omega) (by simp; omega)) ?_
  simp only [Nat.sub_sub]
  exact .nil

theorem finish {after : Nat} {flag : Wd} {d : Option Bool} {load : Nat → Wd}
    (gas : 19 ≤ after) (space : rest.length + 8 ≤ 1024) (out : 32 ≤ 32 * active)
    (mask : (load 0 &&& flag) = bit d) :
    Block load active afterCall after (flag :: saved g cont rest) (after - 13) (readings g after cont rest d) := by
  unfold saved
  refine .cons (.push0 (by omega) (by simp; omega)) ?_
  refine .cons (.mload (by omega) out) ?_
  refine .cons (.and (by omega)) ?_
  refine .cons (.swap (y := first g) 1 (by omega) rfl) ?_
  refine .cons (.gas (by omega) (by simp; omega)) ?_
  rw [show (0 : Wd).toNat = 0 from rfl, mask]
  simp only [Nat.sub_sub]
  exact .nil

theorem subtract {after : Nat} {d : Option Bool} {load : Nat → Wd}
    (gas : 19 ≤ after) (space : rest.length + 8 ≤ 1024) :
    Block load active gasDelta (after - 13) (readings g after cont rest d) (after - 19)
      (result g after cont rest d) := by
  unfold readings
  refine .cons (.dup (x := first g) 1 (by omega) (by simp; omega) rfl) ?_
  refine .cons (.sub (by omega)) ?_
  simp only [Nat.sub_sub]
  exact .nil

/-- Both meter readings and the stack subtraction are exact unsigned integers.
Eight gas (initial GAS and trailing DUP2 SUB) are outside the interval. -/
structure Meter (g after last grant refund : Nat) : Prop where
  forwarded : grant = g - 125 - (g - 125) / 64
  sufficient : 76552 ≤ grant
  unused : refund ≤ grant
  spend : grant - refund ≤ 76552
  resumed : g - 25 = after + 100 + (grant - refund)
  first_eq : (first g).toNat = g - 2
  second_eq : (second after).toNat = last + 6
  ordered : (second after).toNat ≤ (first g).toNat
  sub : (charge g after).toNat = (first g).toNat - (second after).toNat
  exactCost : (charge g after).toNat = 136 + (grant - refund)
  bound : (charge g after).toNat ≤ 76688
  total : g = last + (charge g after).toNat + 8

theorem meter {after grant refund : Nat} (gas : 77892 ≤ g) (fits : g < 2^256)
    (forwarded : grant = g - 125 - (g - 125) / 64) (unused : refund ≤ grant)
    (spent : grant - refund ≤ 76552) (resume : g - 25 = after + 100 + (grant - refund)) :
    19 ≤ after ∧ Meter g after (after - 19) grant refund := by
  have a : (first g).toNat = g - 2 := Nat.mod_eq_of_lt (by omega)
  have b : (second after).toNat = after - 13 := Nat.mod_eq_of_lt (by omega)
  have le : (second after).toNat ≤ (first g).toNat := by omega
  have diff : (charge g after).toNat = (first g).toNat - (second after).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)
  exact ⟨by omega, forwarded, by omega, unused, spent, resume, a, by omega, le, diff,
    by omega, by omega, by omega⟩

end Comparison.Window
