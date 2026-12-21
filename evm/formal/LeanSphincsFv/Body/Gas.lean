module

public import LeanSphincsFv.Body.Stages

/-!
# The gas of the body

- The FORS trees cost at most 22,659 gas: each level at most 124, each top at most 120 and the
  growth of memory.
- The 40 chains of a one-time key whose digits sum to 375 cost at most 17,374 gas: each chain at
  most 80 and 63 a hash, and the 40 chains hash `600 - 375 = 225` times.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm

variable {fork : Fork}

/-! ## The FORS trees -/

/-- The most gas that tree `c` costs. -/
def forsMax (c : Nat) : Nat := headGas c + 124 * 9 + 120 + 3 * ((forsSize (c + 1) - forsSize c) / 32)

/-- Tree `c` costs at most `forsMax c`. -/
theorem forsGas_le (message : Message fork) (c : Nat) : forsGas message c ≤ forsMax c := by
  have := climbGas_le (forsT (hmsgW message) c) 9
  unfold forsGas forsMax topGas
  split <;> omega

/-- The most gas of the first `n` trees. -/
def forsMaxSum : Nat → Nat
  | 0 => 0
  | n + 1 => forsMaxSum n + forsMax n

theorem forsGasSum_le (message : Message fork) : ∀ n, forsGasSum message n ≤ forsMaxSum n
  | 0 => le_rfl
  | n + 1 => by
    have := forsGasSum_le message n
    have := forsGas_le message n
    simp only [forsGasSum, forsMaxSum]
    omega

/-- The 17 trees cost at most 22,659 gas. -/
theorem forsMaxSum_17 : forsMaxSum 17 = 22659 := by decide

/-! ## The chains -/

/-- Each rung costs at most 63. -/
theorem rungGas_le (j : Nat) : rungGas j ≤ 63 := by unfold rungGas; split <;> omega

/-- The rungs of a list cost at most 63 each. -/
theorem sum_rungGas_le : ∀ L : List Nat, (L.map rungGas).sum ≤ 63 * L.length
  | [] => le_rfl
  | j :: L => by
    have := sum_rungGas_le L
    have := rungGas_le j
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A chain of digit `d` costs at most 80 and 63 a hash; the first chain 1 less. -/
theorem siteGas_le (i d : Nat) :
    siteGas i d + (if i = 0 then 1 else 0) ≤ 80 + 63 * (15 - d) := by
  have := sum_rungGas_le (List.range' d (15 - d))
  rw [List.length_range'] at this
  unfold siteGas ladderGas ladderTailGas
  split <;> omega

/-- The digit of chain `i`. -/
abbrev digitOf (d : U256) (i : Nat) : Nat := digitAt (nib (loW d) (hiW d) i) (i / 2)

/-- The first `n` chains cost at most 80 each and 63 a hash, less 1 for the first chain. -/
theorem sitesGas_le (d : U256) : ∀ n,
    sitesGas (loW d) (hiW d) n + (if n = 0 then 0 else 1) ≤
      80 * n + 63 * ((List.range n).map fun i => 15 - digitOf d i).sum
  | 0 => by simp [sitesGas]
  | n + 1 => by
    have ih := sitesGas_le d n
    have hs := siteGas_le n (digitAt (nib (loW d) (hiW d) n) (n / 2))
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [sitesGas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, digitOf,
      Nat.add_one_ne_zero, ↓reduceIte] at ih hs ⊢
    split at ih <;> split at hs <;> omega

/-! ## The digits and their sum -/

/-- The digit of chain `i` is the lane of 4 bits `39 - i` of the digits. -/
theorem digitOf_eq (d : U256) {i : Nat} (hi : i < 40) :
    digitOf d i = Swar.lane 4 (39 - i) d.toNat := by
  have h12 : (BitVec.ofNat 256 (12 + i / 2) : U256).toNat = 12 + i / 2 := by
    rw [BitVec.toNat_ofNat]; omega
  have hb : ∀ x : U256, (getByte (BitVec.ofNat 256 (12 + i / 2)) x).toNat =
      Swar.lane 8 (19 - i / 2) x.toNat := by
    intro x
    rw [toNat_getByte _ _ (by rw [h12]; omega), h12, Swar.lane,
      show (31 - (12 + i / 2)) * 8 = 8 * (19 - i / 2) by omega]
    rfl
  unfold digitOf nib digitAt
  split
  · rw [hb, hiW, toNat_bitwiseAnd, toNat_bitwiseShr,
      show (85970684548876642247275578395075471744466620175#256 : U256).toNat = Swar.M4 from rfl,
      show (4#256 : U256).toNat = 4 from rfl, Swar.lane8_M4_and_shift _ (by omega)]
    congr 1
    omega
  · rw [hb, loW, toNat_bitwiseAnd,
      show (85970684548876642247275578395075471744466620175#256 : U256).toNat = Swar.M4 from rfl,
      Swar.lane8_M4_and _ (by omega)]
    congr 1
    omega

/-- The sum that the code computes is the sum of the 40 lanes of 4 bits of the digits. -/
theorem toNat_sumW (d : U256) :
    (sumW d).toNat = ((List.range 40).map fun j => Swar.lane 4 j d.toNat).sum := by
  have hs := Swar.swar_sum d.toNat
  simp only at hs
  have hM : (85970684548876642247275578395075471744466620175#256 : U256).toNat = Swar.M4 := rfl
  have hMB : (5686776798952929642815894290724836652357714175#256 : U256).toNat = Swar.MB := rfl
  have hK : (22301085486089920167905467806764065303363585#256 : U256).toNat = Swar.K16 := rfl
  have hM4 : Swar.M4 < 2 ^ 160 := by unfold Swar.M4; decide
  have hMB4 : Swar.MB < 2 ^ 160 := by unfold Swar.MB; decide
  simp only [sumW, hiW, loW, MASKN, toNat_bitwiseAnd, toNat_bitwiseShr, mul, add,
    BitVec.toNat_mul, BitVec.toNat_add, hM, hMB, hK, show (4#256 : U256).toNat = 4 from rfl,
    show (8#256 : U256).toNat = 8 from rfl, show (144#256 : U256).toNat = 144 from rfl,
    show (65535#256 : U256).toNat = 2 ^ 16 - 1 from rfl]
  -- The two sums fit in 256 bits.
  generalize ha : (Swar.M4 &&& d.toNat / 2 ^ 4) + (Swar.M4 &&& d.toNat) = a at hs ⊢
  have halt : a < 2 ^ 256 := by
    have h1 : (Swar.M4 &&& d.toNat / 2 ^ 4) ≤ Swar.M4 := Nat.and_le_left
    have h2 : (Swar.M4 &&& d.toNat) ≤ Swar.M4 := Nat.and_le_left
    omega
  rw [Nat.mod_eq_of_lt halt]
  generalize hb : (Swar.MB &&& a / 2 ^ 8) + (Swar.MB &&& a) = b at hs ⊢
  have hblt : b < 2 ^ 256 := by
    have h1 : (Swar.MB &&& a / 2 ^ 8) ≤ Swar.MB := Nat.and_le_left
    have h2 : (Swar.MB &&& a) ≤ Swar.MB := Nat.and_le_left
    omega
  rw [Nat.mod_eq_of_lt hblt, Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod, hs]

/-- The digits of a key whose code sum is 375 sum to 375. -/
theorem sum_digitOf {d : U256} (h : equal 375#256 (sumW d) ≠ 0) :
    ((List.range 40).map fun i => digitOf d i).sum = 375 := by
  have heq : sumW d = 375#256 := by
    unfold equal at h
    split at h
    · next he => exact he.symm
    · exact absurd rfl h
  have ht := toNat_sumW d
  rw [heq, show (375#256 : U256).toNat = 375 from rfl] at ht
  rw [ht]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.nil_append]
  simp (disch := omega) only [digitOf_eq, Nat.reduceSub]
  omega

/-- Digits of at most 15 and their complements to 15 sum to 15 each. -/
theorem sum_sub_add (L : List Nat) (h : ∀ x ∈ L, x ≤ 15) :
    (L.map fun x => 15 - x).sum + L.sum = 15 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The chains of a key whose digits sum to 375 cost at most 17,374 gas.** -/
theorem chainsGas_le {d : U256} (h : equal 375#256 (sumW d) ≠ 0) : chainsGas d ≤ 17374 := by
  have hsum := sum_digitOf h
  have hs := sitesGas_le d 40
  have hc := sum_sub_add ((List.range 40).map fun i => digitOf d i) (by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [digitOf_eq d hi]
    have := Swar.lane_lt 4 (39 - i) d.toNat
    omega)
  rw [List.map_map, List.length_map, List.length_range, hsum] at hc
  have h225 : ((List.range 40).map fun i => 15 - digitOf d i).sum = 225 := by
    have : ((fun x => 15 - x) ∘ fun i => digitOf d i) = fun i => 15 - digitOf d i := rfl
    rw [this] at hc
    omega
  rw [h225] at hs
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hs
  have hl : sitesGas (loW d) (hiW d) 40 = chainsGas d := by
    simp only [sitesGas, chainsGas, nib, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff,
      ↓reduceIte]
  omega

end LeanSphincsFv
