module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Bitwise

/-!
# Sums of digits packed in a number

- A number holds digits in lanes of `w` bits, the first digit lowest.
- A product by the number whose lanes are all 1 sums the lanes into its top lane.
- The code sums the 40 digits of 4 bits of the digest this way.
- The lemmas on lanes are those of the proof of the lean-xmss verifier.
-/

@[expose] public section

namespace LeanSphincsFv.Swar

/-- The number whose lanes of `w` bits hold the digits, the first digit lowest. -/
def lanes (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: L => a + 2 ^ w * lanes w L

/-- No lanes are the number 0. -/
@[simp] theorem lanes_nil (w : Nat) : lanes w [] = 0 := rfl

/-- The first digit adds to the lanes of the others, which sit `w` bits higher. -/
@[simp] theorem lanes_cons (w a : Nat) (L : List Nat) :
    lanes w (a :: L) = a + 2 ^ w * lanes w L := rfl

/-- AND of two numbers splits at a lane boundary. -/
theorem land_split {w a c q m : Nat} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
    (a + 2 ^ w * q) &&& (c + 2 ^ w * m) = (a &&& c) + 2 ^ w * (q &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hac : (a &&& c) < 2 ^ w := Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split <;> simp [Nat.testBit_and]

/-- AND acts lane by lane on digits that fit in their lanes. -/
theorem lanes_and {w : Nat} :
    ∀ {A C : List Nat}, (∀ a ∈ A, a < 2 ^ w) → (∀ c ∈ C, c < 2 ^ w) → A.length = C.length →
      lanes w A &&& lanes w C = lanes w (List.zipWith (· &&& ·) A C)
  | [], [], _, _, _ => by simp
  | a :: A, c :: C, hA, hC, hl => by
    simp only [lanes_cons, List.zipWith_cons_cons]
    rw [land_split (hA a List.mem_cons_self) (hC c List.mem_cons_self),
      lanes_and (fun x hx => hA x (List.mem_cons_of_mem _ hx))
        (fun x hx => hC x (List.mem_cons_of_mem _ hx)) (by simpa using hl)]

/-- Addition acts lane by lane, as the evaluation of polynomials. -/
theorem lanes_add {w : Nat} :
    ∀ {A C : List Nat}, A.length = C.length →
      lanes w A + lanes w C = lanes w (List.zipWith (· + ·) A C)
  | [], [], _ => by simp
  | a :: A, c :: C, hl => by
    simp only [lanes_cons, List.zipWith_cons_cons]
    rw [← lanes_add (by simpa using hl)]
    ring

/-- A zero digit at the end changes nothing. -/
theorem lanes_append_zero {w : Nat} : ∀ L : List Nat, lanes w (L ++ [0]) = lanes w L
  | [] => by simp
  | a :: L => by simp [lanes_append_zero L]

/-- A number below `2 ^ (w n)` is the number of its `n` digits in base `2 ^ w`. -/
theorem lanes_digits {w : Nat} : ∀ (n x : Nat), x < 2 ^ (w * n) →
    x = lanes w ((List.range n).map fun j => x / 2 ^ (w * j) % 2 ^ w)
  | 0, x, h => by simp at h; simp [h]
  | n + 1, x, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, lanes_cons]
    have ih := lanes_digits n (x / 2 ^ w) (by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← Nat.pow_add]
      rw [show w * n + w = w * (n + 1) by ring]
      exact h)
    have hfun : ((fun j => x / 2 ^ w / 2 ^ (w * j) % 2 ^ w) : Nat → Nat) =
        (fun j => x / 2 ^ (w * j) % 2 ^ w) ∘ Nat.succ := by
      funext j
      simp only [Function.comp, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 3
      rw [Nat.mul_succ]
      omega
    rw [hfun] at ih
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    conv_lhs => rw [← Nat.mod_add_div x (2 ^ w), ih]

/-- The sums of the first digits: the `k`-th is the sum of the digits up to `k`. -/
def prefixSums : List Nat → List Nat
  | [] => []
  | c :: C => c :: (prefixSums C).map (c + ·)

/-- The number whose `n` lanes hold 1. -/
def ones (w n : Nat) : Nat := lanes w (List.replicate n 1)

/-- The prefix sums of a list are as many as its elements. -/
theorem length_prefixSums : ∀ C : List Nat, (prefixSums C).length = C.length
  | [] => rfl
  | c :: C => by simp [prefixSums, length_prefixSums C]

/-- Adding `c` to each digit adds `c` times the number of ones. -/
theorem lanes_map_add {w c : Nat} : ∀ L : List Nat,
    lanes w (L.map (c + ·)) = c * ones w L.length + lanes w L
  | [] => by simp [ones]
  | a :: L => by
    simp only [List.map_cons, lanes_cons, List.length_cons, ones, List.replicate_succ]
    rw [lanes_map_add L, ones]
    ring

/-- The ones of `n + 1` lanes: those of `n` lanes, and one more in lane `n`. -/
theorem ones_succ (w : Nat) : ∀ n, 1 + 2 ^ w * ones w n = ones w n + 2 ^ (w * n)
  | 0 => by simp [ones]
  | n + 1 => by
    have ih := ones_succ w n
    simp only [ones, List.replicate_succ, lanes_cons] at ih ⊢
    rw [show w * (n + 1) = w + w * n by ring, Nat.pow_add]
    calc 1 + 2 ^ w * (1 + 2 ^ w * lanes w (List.replicate n 1))
        = 1 + 2 ^ w * (lanes w (List.replicate n 1) + 2 ^ (w * n)) := by rw [ih]
      _ = _ := by ring

/-- Below `B N`, a number `c + B x` depends on `x` only modulo `N`. -/
theorem add_mul_mod_mul (c B x N : Nat) : (c + B * x) % (B * N) = (c + B * (x % N)) % (B * N) := by
  conv_lhs => rw [← Nat.mod_add_div x N]
  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- A product by the ones, below its lanes, holds the sums of the first digits. -/
theorem lanes_mul_ones {w : Nat} : ∀ C : List Nat,
    lanes w C * ones w C.length % 2 ^ (w * C.length) =
      lanes w (prefixSums C) % 2 ^ (w * C.length)
  | [] => by simp [ones, prefixSums]
  | c :: C => by
    have ih := lanes_mul_ones (w := w) C
    simp only [prefixSums, lanes_cons, lanes_map_add, length_prefixSums, ones,
      List.length_cons, List.replicate_succ] at ih ⊢
    rw [show w * (C.length + 1) = w + w * C.length by ring, Nat.pow_add]
    have hones := ones_succ w C.length
    unfold ones at hones
    set B := 2 ^ w
    set N := 2 ^ (w * C.length)
    set R := lanes w (List.replicate C.length 1)
    set L := lanes w C
    have e : (c + B * L) * (1 + B * R) = c + B * ((c * R + L * R) + N * L) := by
      rw [show (c + B * L) * (1 + B * R) = c + B * (c * R + L * (1 + B * R)) by ring, hones]
      ring
    have hx : (c * R + L * R + N * L) % N = (c * R + lanes w (prefixSums C)) % N := by
      rw [Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod]
    calc (c + B * L) * (1 + B * R) % (B * N)
        = (c + B * ((c * R + L * R + N * L) % N)) % (B * N) := by rw [e, add_mul_mod_mul]
      _ = (c + B * ((c * R + lanes w (prefixSums C)) % N)) % (B * N) := by rw [hx]
      _ = _ := (add_mul_mod_mul _ _ _ _).symm

/-- Digits that fit in their lanes make a number below the lanes. -/
theorem lanes_lt {w : Nat} : ∀ {L : List Nat}, (∀ a ∈ L, a < 2 ^ w) →
    lanes w L < 2 ^ (w * L.length)
  | [], _ => by simp
  | a :: L, h => by
    have ih := lanes_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [lanes_cons, List.length_cons]
    rw [show w * (L.length + 1) = w + w * L.length by ring, Nat.pow_add]
    have : 2 ^ w * lanes w L + 2 ^ w ≤ 2 ^ w * 2 ^ (w * L.length) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ih
    omega

/-- The top lane of digits that fit in their lanes is the last digit. -/
theorem lanes_top {w : Nat} : ∀ {L : List Nat}, (∀ a ∈ L, a < 2 ^ w) →
    lanes w L / 2 ^ (w * (L.length - 1)) = L.getLastD 0
  | [], _ => by simp
  | [a], h => by simp
  | a :: b :: L, h => by
    have ih := lanes_top (L := b :: L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.length_cons, Nat.add_sub_cancel, List.getLastD_cons] at ih ⊢
    rw [← ih, lanes_cons (L := b :: L),
      show w * (L.length + 1) = w + w * L.length by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- The last of the sums of the first digits is the sum of the digits. -/
theorem getLastD_prefixSums : ∀ C : List Nat, (prefixSums C).getLastD 0 = C.sum
  | [] => rfl
  | c :: C => by
    rw [prefixSums, List.sum_cons, ← getLastD_prefixSums C]
    cases h : prefixSums C with
    | nil => simp
    | cons x P =>
      simp only [List.getLastD_eq_getLast?]
      rw [List.getLast?_cons, List.getLast?_map,
        List.getLast?_eq_some_getLast (List.cons_ne_nil x P)]
      simp

/-- Each sum of first digits is at most the sum of all the digits. -/
theorem le_of_mem_prefixSums : ∀ {C : List Nat} {x : Nat}, x ∈ prefixSums C → x ≤ C.sum
  | [], _, h => by simp [prefixSums] at h
  | c :: C, x, h => by
    simp only [prefixSums, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · simp
    · have := le_of_mem_prefixSums hy
      simp
      omega

/-- **The product by the ones sums the lanes into the top lane**, while the sum fits in a lane. -/
theorem lanes_mul_ones_top {w : Nat} {C : List Nat} (hC : C ≠ []) (hs : C.sum < 2 ^ w) :
    lanes w C * ones w C.length / 2 ^ (w * (C.length - 1)) % 2 ^ w = C.sum := by
  have hn : 0 < C.length := List.length_pos_iff.mpr hC
  have hall : ∀ a ∈ prefixSums C, a < 2 ^ w := fun a ha =>
    Nat.lt_of_le_of_lt (le_of_mem_prefixSums ha) hs
  have hpow : 2 ^ (w * (C.length - 1)) * 2 ^ w = 2 ^ (w * C.length) := by
    rw [← Nat.pow_add]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, C.length = k + 1 := ⟨C.length - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  rw [← Nat.mod_mul_right_div_self, hpow, lanes_mul_ones,
    Nat.mod_eq_of_lt (by have := lanes_lt hall; rwa [length_prefixSums] at this)]
  have := lanes_top hall
  rw [length_prefixSums, getLastD_prefixSums] at this
  exact this

/-! ## Lanes of a number -/

/-- Lane `k` of `w` bits of a number. -/
def lane (w k x : Nat) : Nat := x / 2 ^ (w * k) % 2 ^ w

/-- A lane of `w` bits is below `2 ^ w`. -/
theorem lane_lt (w k x : Nat) : lane w k x < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

/-- AND acts lane by lane. -/
theorem lane_and (w k x y : Nat) : lane w k (x &&& y) = lane w k x &&& lane w k y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  cases decide (i < w) <;> simp

/-- A shift by one lane moves each lane down. -/
theorem lane_shift (w k x : Nat) : lane w k (x / 2 ^ w) = lane w (k + 1) x := by
  simp only [lane, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  ring

/-- A lane of `2 w` bits holds two lanes of `w` bits. -/
theorem lane_double (w k x : Nat) :
    lane (2 * w) k x = lane w (2 * k) x + 2 ^ w * lane w (2 * k + 1) x := by
  simp only [lane]
  rw [show w * (2 * k + 1) = w * (2 * k) + w by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show 2 * w * k = w * (2 * k) by ring, show 2 * w = w + w by ring, Nat.pow_add,
    Nat.mod_mul, Nat.add_comm]

/-- The lanes of the number of digits that fit in their lanes are the digits. -/
theorem lane_lanes {w : Nat} : ∀ {L : List Nat} (k : Nat), (∀ a ∈ L, a < 2 ^ w) →
    lane w k (lanes w L) = L.getD k 0
  | [], k, _ => by simp [lane]
  | a :: L, 0, h => by
    simp [lane, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h a List.mem_cons_self)]
  | a :: L, k + 1, h => by
    rw [← lane_shift, lanes_cons, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt (h a List.mem_cons_self), Nat.zero_add,
      lane_lanes k (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

/-- A number below `n` lanes is the number of its first `n` lanes. -/
theorem eq_lanes {w n x : Nat} (h : x < 2 ^ (w * n)) :
    x = lanes w ((List.range n).map fun k => lane w k x) :=
  lanes_digits n x h

/-- Addition with no carry adds lane by lane. -/
theorem lane_add {w n x y : Nat} (hx : x < 2 ^ (w * n)) (hy : y < 2 ^ (w * n))
    (hc : ∀ k < n, lane w k x + lane w k y < 2 ^ w) {k : Nat} (hk : k < n) :
    lane w k (x + y) = lane w k x + lane w k y := by
  conv_lhs => rw [eq_lanes hx, eq_lanes hy, lanes_add (by simp), List.zipWith_map,
    List.zipWith_self]
  rw [lane_lanes]
  · simp [List.getD_eq_getElem?_getD, hk]
  · intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact hc j hj

/-! ## The digit sum of the code -/

/-- The mask of the low nibble of each of 20 bytes. -/
def M4 : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
/-- The mask of the low byte of each of 10 lanes of 16 bits. -/
def MB : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
/-- The ones of 10 lanes of 16 bits. -/
def K16 : Nat := 0x0001000100010001000100010001000100010001

/-- The lanes of 4 bits of the mask of the low nibble of each byte. -/
theorem lane_M4 : ∀ j < 40, lane 4 j M4 = if j % 2 = 0 then 15 else 0 := by
  unfold lane M4; decide

/-- The lanes of 8 bits of the mask of the low byte of each lane of 16 bits. -/
theorem lane_MB : ∀ j < 20, lane 8 j MB = if j % 2 = 0 then 255 else 0 := by
  unfold lane MB; decide

/-- The ones of 10 lanes of 16 bits. -/
theorem K16_eq : K16 = ones 16 10 := by
  unfold K16 ones; decide

/-- AND with all ones of a lane keeps a digit of the lane. -/
theorem and_ones {x w : Nat} (h : x < 2 ^ w) : x &&& (2 ^ w - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- AND with 15 keeps a digit below 16. -/
theorem and_15 {x : Nat} (h : x < 16) : x &&& 15 = x := and_ones (w := 4) h

/-- AND with 255 keeps a digit below 256. -/
theorem and_255 {x : Nat} (h : x < 256) : x &&& 255 = x := and_ones (w := 8) h

/-- A byte of a word masked by `M4` is a nibble. -/
theorem lane_M4_and_lt (t : Nat) {m : Nat} (hm : m < 20) : lane 8 m (M4 &&& t) < 16 := by
  rw [show 8 = 2 * 4 by rfl, lane_double, lane_and, lane_and, lane_M4 _ (by omega),
    lane_M4 _ (by omega)]
  simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
    Nat.reduceEqDiff, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)

/-- **The digit sum of the code.** Its SWAR steps sum the 40 digits of 4 bits of `t`. -/
theorem swar_sum (t : Nat) :
    let a := (M4 &&& t / 2 ^ 4) + (M4 &&& t)
    K16 * ((MB &&& a / 2 ^ 8) + (MB &&& a)) % 2 ^ 256 / 2 ^ 144 % 2 ^ 16 =
      ((List.range 40).map fun j => lane 4 j t).sum := by
  intro a
  set n : Nat → Nat := fun j => lane 4 j t with hn
  have hn16 : ∀ j, n j < 16 := fun j => lane_lt 4 j t
  -- The bytes of the two masked words: the nibbles of `t`, low and high.
  have hlo : ∀ m < 20, lane 8 m (M4 &&& t) = n (2 * m) := by
    intro m hm
    rw [show 8 = 2 * 4 by rfl, lane_double, lane_and, lane_and, lane_M4 _ (by omega),
      lane_M4 _ (by omega)]
    simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
      Nat.reduceEqDiff, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
    rw [Nat.land_comm]
    exact and_15 (hn16 _)
  have hhi : ∀ m < 20, lane 8 m (M4 &&& t / 2 ^ 4) = n (2 * m + 1) := by
    intro m hm
    rw [show 8 = 2 * 4 by rfl, lane_double, lane_and, lane_and, lane_shift, lane_shift,
      lane_M4 _ (by omega), lane_M4 _ (by omega)]
    simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
      Nat.reduceEqDiff, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
    rw [Nat.land_comm]
    exact and_15 (hn16 _)
  have hM4 : M4 < 2 ^ (8 * 20) := by unfold M4; decide
  -- The sum of the two adds the two nibbles of each byte, with no carry.
  have ha : ∀ m < 20, lane 8 m a = n (2 * m + 1) + n (2 * m) := by
    intro m hm
    have := lane_add (n := 20) (x := M4 &&& t / 2 ^ 4) (y := M4 &&& t)
      (Nat.lt_of_le_of_lt Nat.and_le_left hM4) (Nat.lt_of_le_of_lt Nat.and_le_left hM4)
      (fun k hk => by
        rw [hhi k hk, hlo k hk]; have := hn16 (2 * k); have := hn16 (2 * k + 1); omega) hm
    rw [hhi m hm, hlo m hm] at this
    exact this
  have halt : a < 2 ^ (8 * 20) := by
    have h1 : (M4 &&& t / 2 ^ 4) ≤ M4 := Nat.and_le_left
    have h2 : (M4 &&& t) ≤ M4 := Nat.and_le_left
    have : 2 * M4 < 2 ^ (8 * 20) := by unfold M4; decide
    simp only [a]
    omega
  -- The lanes of 16 bits of the two masked words: the even and the odd bytes of `a`.
  have hb0 : ∀ l < 10, lane 16 l (MB &&& a) = lane 8 (2 * l) a := by
    intro l hl
    rw [show 16 = 2 * 8 by rfl, lane_double, lane_and, lane_and, lane_MB _ (by omega),
      lane_MB _ (by omega)]
    simp only [show (2 * l) % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega, ↓reduceIte,
      Nat.reduceEqDiff, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
    rw [Nat.land_comm]
    exact and_255 (lane_lt 8 _ _)
  have hb1 : ∀ l < 10, lane 16 l (MB &&& a / 2 ^ 8) = lane 8 (2 * l + 1) a := by
    intro l hl
    rw [show 16 = 2 * 8 by rfl, lane_double, lane_and, lane_and, lane_shift, lane_shift,
      lane_MB _ (by omega), lane_MB _ (by omega)]
    simp only [show (2 * l) % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega, ↓reduceIte,
      Nat.reduceEqDiff, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
    rw [Nat.land_comm]
    exact and_255 (lane_lt 8 _ _)
  have hMB : MB < 2 ^ (16 * 10) := by unfold MB; decide
  set b := (MB &&& a / 2 ^ 8) + (MB &&& a) with hbdef
  have hb : ∀ l < 10, lane 16 l b = lane 8 (2 * l + 1) a + lane 8 (2 * l) a := by
    intro l hl
    have := lane_add (n := 10) (x := MB &&& a / 2 ^ 8) (y := MB &&& a)
      (Nat.lt_of_le_of_lt Nat.and_le_left hMB) (Nat.lt_of_le_of_lt Nat.and_le_left hMB)
      (fun k hk => by
        rw [hb1 k hk, hb0 k hk, ha _ (by omega), ha _ (by omega)]
        have := hn16 (2 * (2 * k + 1)); have := hn16 (2 * (2 * k + 1) + 1)
        have := hn16 (2 * (2 * k)); have := hn16 (2 * (2 * k) + 1); omega) hl
    rw [hb1 l hl, hb0 l hl] at this
    exact this
  have hblt : b < 2 ^ (16 * 10) := by
    have h1 : (MB &&& a / 2 ^ 8) ≤ MB := Nat.and_le_left
    have h2 : (MB &&& a) ≤ MB := Nat.and_le_left
    have : 2 * MB < 2 ^ (16 * 10) := by unfold MB; decide
    omega
  -- The product by the ones puts the sum of the 10 lanes of `b` in lane 9.
  have hmod : K16 * b % 2 ^ 256 / 2 ^ 144 % 2 ^ 16 = b * K16 / 2 ^ 144 % 2 ^ 16 := by
    rw [Nat.mul_comm K16 b, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (b * K16),
      Nat.mod_mod_of_dvd _ (by decide)]
  set C := (List.range 10).map fun l => lane 16 l b with hCdef
  have hCsum : C.sum = ((List.range 40).map n).sum := by
    simp only [hCdef, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.nil_append]
    simp (disch := omega) only [hb, ha]
    ring
  have hsum : C.sum < 2 ^ 16 := by
    rw [hCsum]
    have : ∀ L : List Nat, ((L.map n).sum ≤ 15 * L.length) := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hn16 x
        omega
    have := this (List.range 40)
    simp only [List.length_range] at this
    omega
  have htop := lanes_mul_ones_top (w := 16) (C := C) (by simp [hCdef]) hsum
  rw [show C.length = 10 by simp [hCdef], ← eq_lanes hblt, ← K16_eq] at htop
  rw [hmod, htop, hCsum]

/-- A byte of a word masked by `M4` is the low nibble of the byte. -/
theorem lane8_M4_and (t : Nat) {m : Nat} (hm : m < 20) : lane 8 m (M4 &&& t) = lane 4 (2 * m) t := by
  rw [show 8 = 2 * 4 by rfl, lane_double, lane_and, lane_and, lane_M4 _ (by omega),
    lane_M4 _ (by omega)]
  simp only [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
    Nat.reduceEqDiff, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
  rw [Nat.land_comm]
  exact and_15 (lane_lt 4 _ _)

/-- A byte of a word shifted down a nibble and masked by `M4` is the high nibble of the byte. -/
theorem lane8_M4_and_shift (t : Nat) {m : Nat} (hm : m < 20) :
    lane 8 m (M4 &&& t / 2 ^ 4) = lane 4 (2 * m + 1) t := by
  rw [lane8_M4_and _ hm, lane_shift]

end LeanSphincsFv.Swar
