module

public import Proof.Geas.LadderCode
public import Proof.Evm.LinkCost

@[expose] public section
namespace leanSphincs.Evm.Geas.Ladder

open Packed

def table : Wd := 0x030c16202a343e48525c66707a848e9800000000000000000000000000000000

def laneWord (d : Wd) (i : ℕ) :=
  (d >>> (if i%2 = 0 then 100 else 96)) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

def dest (d : Wd) (i : ℕ) := BitVec.ofNat 256 (origin i) +
  byte (byte (BitVec.ofNat 256 (12+i/2)) (laneWord d i)) table

/-- BYTE at offsets 12..31 reads one of the same packed lanes as the checksum. -/
private theorem digit (d : Wd) (i : ℕ) (hi : i < 40) :
    (byte (BitVec.ofNat 256 (12+i/2)) (laneWord d i)).toNat = nibble d i := by
  let s : ℕ := if i%2 = 0 then 100 else 96
  let f := fun j => d.toNat / 2^s / 2^(8*j) % 2^4
  have hw : (laneWord d i).toNat = lanes 8 ((List.range 20).map f) := by
    rw [laneWord, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f : Wd).toNat =
        lanes 8 (List.replicate 20 (2^4 - 1)) by decide +kernel,
      and_lanes 8 4 20 _ (by decide)]
  have hf : ∀ j < 20, f j < 2^8 := fun j _ =>
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^4)) (by decide)
  rw [byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega),
    BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw,
    show (255 : Wd).toNat = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    lanes_get 8 f 20 hf _ (by omega), nibble_eq d i hi]
  dsimp only [f]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show s + 8*(31-(12+i/2)) = 256 - 4*(i+1) by unfold s; split <;> omega]
  rfl

private theorem table_entry (w : Wd) (hw : w.toNat < 16) :
    (byte w table).toNat = delta w.toNat := by
  have h : ∀ t : Fin 16, (byte (BitVec.ofNat 256 t.val) table).toNat = delta t.val := by
    decide +kernel
  simpa using h ⟨w.toNat, hw⟩

theorem dest_nat (d : Wd) (i : ℕ) (hi : i < 40) : (dest d i).toNat = rung i (nibble d i) := by
  have h := nibble_lt d i
  rw [dest, BitVec.toNat_add, BitVec.toNat_ofNat, table_entry _ (by rw [digit d i hi]; exact h),
    digit d i hi, Nat.mod_eq_of_lt (show origin i < 2^256 by unfold origin; omega),
    Nat.mod_eq_of_lt (by unfold origin delta; split <;> omega)]
  rfl

end leanSphincs.Evm.Geas.Ladder
