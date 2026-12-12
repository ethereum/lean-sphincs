module

public import Proof.Evm.Blocks

@[expose] public section

namespace leanSphincs.Evm
open Spec

theorem nibble_eq (d : Wd) (i : ℕ) (hi : i < 40) : nibble d i = d.toNat / 2^(256 - 4*(i+1)) % 16 := by
  unfold nibble
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : (2:ℕ)^256 = 2^(256-4*i) * 2^(4*i) := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : (2:ℕ)^252 = 2^(256-4*(i+1)) * 2^(4*i) := by rw [← Nat.pow_add]; congr 1; omega
  have h3 : (2:ℕ)^(256-4*i) = 2^(256-4*(i+1)) * 16 := by
    rw [show (16:ℕ) = 2^4 by rfl, ← Nat.pow_add]; congr 1; omega
  rw [h1, Nat.mul_mod_mul_right, h2, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), h3,
    Nat.mod_mul_right_div_self]

namespace Packed

/-- Little-endian lanes of width `w`. -/
def lanes (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 2^w * lanes w cs

theorem lanes_add (w : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    lanes w ((List.range k).map f) + lanes w ((List.range k).map g) =
      lanes w ((List.range k).map fun j => f j + g j) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, lanes, Function.comp_def]
    rw [← ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

theorem lanes_lt (w : ℕ) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 2^w) :
    lanes w ((List.range k).map f) < 2^(w*k) := by
  induction k generalizing f with
  | zero => simp [lanes]
  | succ k ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, lanes]
    have h0 := hf 0 (by omega)
    have h1 := ih (f ∘ Nat.succ) (fun j hj => hf (j+1) (by omega))
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(w*k))]
    have : 2^w * lanes w (List.map (f ∘ Nat.succ) (List.range k)) + 2^w ≤ 2^w * 2^(w*k) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    omega

theorem lanes_get (w : ℕ) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 2^w) (j : ℕ) (hj : j < k) :
    lanes w ((List.range k).map f) / 2^(w*j) % 2^w = f j := by
  induction k generalizing f j with
  | zero => omega
  | succ k ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, lanes]
    have h0 := hf 0 (by omega)
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(w*j)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (f ∘ Nat.succ) (fun j hj => hf (j+1) (by omega)) j (by omega)

theorem and_mask (x a M w : ℕ) (ha : a < 2^w) :
    x &&& (a + 2^w * M) = (x % 2^w &&& a) + 2^w * (x / 2^w &&& M) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : (x % 2^w &&& a) < 2^w := Nat.lt_of_le_of_lt Nat.and_le_right ha
  rw [Nat.add_comm a, Nat.add_comm (x % 2^w &&& a), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases h : i < w
  · simp [h, Nat.testBit_and, Nat.testBit_mod_two_pow]
  · simp only [h, ite_false, Nat.testBit_and, Nat.testBit_div_two_pow, Nat.sub_add_cancel (Nat.le_of_not_lt h)]

theorem and_lanes (w m k x : ℕ) (hm : m ≤ w) :
    x &&& lanes w (List.replicate k (2^m - 1)) =
      lanes w ((List.range k).map fun j => x / 2^(w*j) % 2^m) := by
  induction k generalizing x with
  | zero => simp [lanes]
  | succ k ih =>
    have ha : 2^m - 1 < 2^w :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos) (Nat.pow_le_pow_right (by omega) hm)
    simp only [List.replicate_succ, List.range_succ_eq_map, List.map_cons, List.map_map, lanes]
    rw [and_mask _ _ _ _ ha, ih, Nat.and_two_pow_sub_one_eq_mod]
    congr 1
    · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm)
    · congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm w]

theorem sum_pairs (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map fun j => f (2*j) + f (2*j+1)).sum = ((List.range (2*n)).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, show 2*(n+1) = 2*n+1+1 by ring,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.sum_append]
    simp [Nat.add_assoc]

theorem sum_reflect (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map fun i => f (n-1-i)).sum = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    conv_rhs => rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : ∀ i, n + 1 - 1 - (i+1) = n - 1 - i := fun i => by omega
    simp only [this]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- The final multiply-and-shift of `packed` adds the ten 16-bit lanes. -/
theorem fold (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ) (h0 : b0 ≤ 60) (h1 : b1 ≤ 60) (h2 : b2 ≤ 60)
    (h3 : b3 ≤ 60) (h4 : b4 ≤ 60) (h5 : b5 ≤ 60) (h6 : b6 ≤ 60) (h7 : b7 ≤ 60) (h8 : b8 ≤ 60)
    (h9 : b9 ≤ 60) :
    (b0 + 2^16 * (b1 + 2^16 * (b2 + 2^16 * (b3 + 2^16 * (b4 + 2^16 * (b5 + 2^16 * (b6 + 2^16 *
      (b7 + 2^16 * (b8 + 2^16 * (b9 + 2^16 * 0)))))))))) * 0x1000100010001000100010001000100010001
      % 2^256 / 2^144 % 2^16 = b0+(b1+(b2+(b3+(b4+(b5+(b6+(b7+(b8+b9)))))))) := by
  have hL : b0 + 2^16*(b0+b1) + 2^32*(b0+b1+b2) + 2^48*(b0+b1+b2+b3) + 2^64*(b0+b1+b2+b3+b4)
      + 2^80*(b0+b1+b2+b3+b4+b5) + 2^96*(b0+b1+b2+b3+b4+b5+b6) + 2^112*(b0+b1+b2+b3+b4+b5+b6+b7)
      + 2^128*(b0+b1+b2+b3+b4+b5+b6+b7+b8) < 2^144 := by omega
  have hS : b0+(b1+(b2+(b3+(b4+(b5+(b6+(b7+(b8+b9)))))))) < 2^16 := by omega
  rw [show (2:ℕ)^256 = 2^144 * 2^112 by norm_num, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by norm_num : (2^16:ℕ) ∣ 2^112)]
  rw [show (b0 + 2^16 * (b1 + 2^16 * (b2 + 2^16 * (b3 + 2^16 * (b4 + 2^16 * (b5 + 2^16 * (b6 +
      2^16 * (b7 + 2^16 * (b8 + 2^16 * (b9 + 2^16 * 0)))))))))) *
      0x1000100010001000100010001000100010001 =
    (b0 + 2^16*(b0+b1) + 2^32*(b0+b1+b2) + 2^48*(b0+b1+b2+b3) + 2^64*(b0+b1+b2+b3+b4)
      + 2^80*(b0+b1+b2+b3+b4+b5) + 2^96*(b0+b1+b2+b3+b4+b5+b6) + 2^112*(b0+b1+b2+b3+b4+b5+b6+b7)
      + 2^128*(b0+b1+b2+b3+b4+b5+b6+b7+b8)) + 2^144 * ((b0+(b1+(b2+(b3+(b4+(b5+(b6+(b7+(b8+b9))))))))) + 2^16 *
      ((b1+b2+b3+b4+b5+b6+b7+b8+b9) + 2^16*(b2+b3+b4+b5+b6+b7+b8+b9) + 2^32*(b3+b4+b5+b6+b7+b8+b9)
       + 2^48*(b4+b5+b6+b7+b8+b9) + 2^64*(b5+b6+b7+b8+b9) + 2^80*(b6+b7+b8+b9) + 2^96*(b7+b8+b9)
       + 2^112*(b8+b9) + 2^128*b9)) by ring]
  rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hL, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS]

/-- `packed` with its constants abstracted to words of the given values. -/
theorem packed_gen (d m₁ m₁' m₂ m₂' c k : Wd)
    (h₁ : m₁.toNat = lanes 8 (List.replicate 20 (2^4 - 1)))
    (h₁' : m₁'.toNat = lanes 8 (List.replicate 20 (2^4 - 1)))
    (h₂ : m₂.toNat = lanes 16 (List.replicate 10 (2^8 - 1)))
    (h₂' : m₂'.toNat = lanes 16 (List.replicate 10 (2^8 - 1)))
    (hc : c.toNat = 0x1000100010001000100010001000100010001) (hk : k.toNat = 65535) :
    (let a := (d >>> 96 &&& m₁) + (d >>> 100 &&& m₁')
     let b := (a &&& m₂) + (a >>> 8 &&& m₂')
     (b * c) >>> 144 &&& k).toNat = ((List.range 40).map (nibble d)).sum := by
  -- the 160 bits `packed` reads, as forty little-endian nibbles `g`
  set x := d.toNat / 2^96 with hx
  let g : ℕ → ℕ := fun k => x / 2^(4*k) % 16
  let α : ℕ → ℕ := fun j => g (2*j) + g (2*j+1)
  let β : ℕ → ℕ := fun q => α (2*q) + α (2*q+1)
  have hg : ∀ k, g k < 16 := fun k => Nat.mod_lt _ (by norm_num)
  have hα : ∀ j, α j ≤ 30 := fun j => by
    have := hg (2*j); have := hg (2*j+1); simp only [α]; omega
  have hβ : ∀ q, β q ≤ 60 := fun q => by
    have := hα (2*q); have := hα (2*q+1); simp only [β]; omega
  dsimp only
  generalize ha : (d >>> 96 &&& m₁) + (d >>> 100 &&& m₁') = a
  generalize hb : (a &&& m₂) + (a >>> 8 &&& m₂') = b
  have ha' : a.toNat = lanes 8 ((List.range 20).map α) := by
    subst ha
    have hlo : (d >>> 96 &&& m₁).toNat = lanes 8 ((List.range 20).map fun j => g (2*j)) := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h₁,
        and_lanes 8 4 20 _ (by norm_num)]
      congr 2
      funext j
      simp only [g, ← hx, ← Nat.mul_assoc]
      rfl
    have hhi : (d >>> 100 &&& m₁').toNat = lanes 8 ((List.range 20).map fun j => g (2*j+1)) := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h₁',
        and_lanes 8 4 20 _ (by norm_num)]
      congr 2
      funext j
      simp only [g, hx, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 3
      ring
    rw [BitVec.toNat_add, hlo, hhi, lanes_add, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le (lanes_lt 8 _ 20 fun j _ => by have := hα j; simp only [α] at this ⊢; omega)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hb' : b.toNat = lanes 16 ((List.range 10).map β) := by
    subst hb
    have hα' : ∀ j < 20, α j < 2^8 := fun j _ => by have := hα j; omega
    have hlo : (a &&& m₂).toNat = lanes 16 ((List.range 10).map fun q => α (2*q)) := by
      rw [BitVec.toNat_and, h₂, and_lanes 16 8 10 _ (by norm_num)]
      apply congrArg
      apply List.map_congr_left
      intro q hq
      rw [List.mem_range] at hq
      rw [ha', show 16*q = 8*(2*q) by ring, lanes_get 8 α 20 hα' _ (by omega)]
    have hhi : (a >>> 8 &&& m₂').toNat = lanes 16 ((List.range 10).map fun q => α (2*q+1)) := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h₂',
        and_lanes 16 8 10 _ (by norm_num)]
      apply congrArg
      apply List.map_congr_left
      intro q hq
      rw [List.mem_range] at hq
      rw [ha', Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 + 16*q = 8*(2*q+1) by ring,
        lanes_get 8 α 20 hα' _ (by omega)]
    rw [BitVec.toNat_add, hlo, hhi, lanes_add, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le (lanes_lt 16 _ 10 fun q _ => by have := hβ q; simp only [β] at this ⊢; omega)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  -- the sums
  have hsum : ((List.range 40).map (nibble d)).sum = ((List.range 10).map β).sum := by
    simp only [β, α]
    rw [sum_pairs (fun j => g (2*j) + g (2*j+1)) 10, sum_pairs g 20, ← sum_reflect g 40]
    apply congrArg
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [nibble_eq d i hi]
    simp only [g, hx, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 3
    omega
  rw [hsum, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul, hb', hc, hk,
    Nat.shiftRight_eq_div_pow, show (65535 : ℕ) = 2^16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.map_cons, List.map_nil, lanes, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact fold _ _ _ _ _ _ _ _ _ _ (hβ _) (hβ _) (hβ _) (hβ _) (hβ _) (hβ _) (hβ _) (hβ _) (hβ _) (hβ _)

theorem packed_toNat (d : Wd) : (packed d).toNat = ((List.range 40).map (nibble d)).sum :=
  packed_gen d _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Packed

open Packed in
theorem packed_eq (d : Wd) : packed d = 375 ↔ ((List.range 40).map (nibble d)).sum = 375 := by
  rw [BitVec.toNat_eq, packed_toNat]
  rfl

end leanSphincs.Evm
