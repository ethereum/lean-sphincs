module

public import Quantum.SeedFiberFraction
public import Quantum.RoundCounts

@[expose] public section

/-!
# The seed-fiber condition at Keccak's sizes

Slice S3 of `quantum-security/qrpm-design.md` (§7.5), part 19: the numbers of
`Quantum/SeedFiberFraction.lean`. With at most `2^40` hidden derivations, at most `1085`
squeeze rounds, `2^256` seeds, `2^1088` rates and `2^1600` sponge states, the exploration has
at most `2^307` steps and leaves a gap of at least `2^1599` states; the three parts of the
violation count are at most `2^-337`, `2^-186` and `2^-185` of the permutations (the first by
`129! ≥ 2^700`), and the slots fail the distinct-slots condition for at most a `2^-740`
fraction. **A uniform public part fails `GoodPublicFibers P 2` for at most a `2^-182`
fraction** (`fraction_not_goodPublicFibers_keccak`).

**A note on the proofs.** No power of two beyond the exponent threshold is ever evaluated: the
equations between powers are stated with typed terms and proved by the algebra lemmas, and the
factorial bound goes through `(2^175)^4`.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-! ## The sizes -/

theorem two_pow_le_two_pow (a b : ℕ) (h : a ≤ b) : (2 : ℕ) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem two_pow_succ_eq_add (k : ℕ) : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [pow_succ, Nat.mul_two]

/-- `2^a + 2^b ≤ 2^(b + 1)` for `a ≤ b`. -/
theorem two_pow_add_two_pow_le (a b : ℕ) (h : a ≤ b) : (2 : ℕ) ^ a + 2 ^ b ≤ 2 ^ (b + 1) := by
  rw [two_pow_succ_eq_add]
  exact Nat.add_le_add_right (two_pow_le_two_pow a b h) _

theorem seedCount_eq_two_pow : seedCount = 2 ^ 256 := by
  rw [seedCount_eq, card_masterSeed]

theorem card_rateBits_eq : Fintype.card RateBits = 2 ^ 1088 := by
  rw [card_rateBits]

theorem derivationBlocks_le_two_pow : derivationBlocks ≤ 2 ^ 11 :=
  derivationBlocks_le.trans (by norm_num)

/-- The blocks: at most `2^51`. -/
theorem blocks_le : domainCount * derivationBlocks ≤ 2 ^ 51 := by
  have h := Nat.mul_le_mul domainCount_le derivationBlocks_le_two_pow
  rwa [← pow_add] at h

/-- The steps: at most `2^307`. -/
theorem seedSteps_le : seedSteps ≤ 2 ^ 307 := by
  rw [seedSteps, seedCount_eq_two_pow, show (307 : ℕ) = 51 + 256 from rfl, pow_add]
  exact Nat.mul_le_mul_right (2 ^ 256) blocks_le

/-- The gap: at least `2^1599` states stay unexplored. -/
theorem stateGap_ge : 2 ^ 1599 ≤ stateGap := by
  rw [stateGap, card_spongeState, show (1600 : ℕ) = 1599 + 1 from rfl, two_pow_succ_eq_add 1599]
  have h2 : seedSteps ≤ 2 ^ 1599 := seedSteps_le.trans (two_pow_le_two_pow 307 1599 (by norm_num))
  omega

theorem mergeBound_eq : mergeBound = 2 ^ 7 := rfl

theorem mergeBound_mul_le : mergeBound * derivationBlocks ≤ 2 ^ 18 := by
  rw [mergeBound_eq]
  have h := Nat.mul_le_mul_left (2 ^ 7) derivationBlocks_le_two_pow
  rwa [← pow_add] at h

theorem two_mul_mergeBound_mul_le : 2 * (mergeBound * (derivationBlocks - 1)) ≤ 2 ^ 19 := by
  rw [mergeBound_eq]
  have h : derivationBlocks - 1 ≤ 2 ^ 11 := (Nat.sub_le _ _).trans derivationBlocks_le_two_pow
  have h2 := Nat.mul_le_mul_left (2 * 2 ^ 7) h
  rw [Nat.mul_assoc] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← pow_succ', ← pow_add]

/-- The slot indices: at most `2^51`, and at least one. -/
theorem card_slotIndex_le : Fintype.card SlotIndex ≤ 2 ^ 51 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have h := Nat.mul_le_mul derivationBlocks_le_two_pow card_otherDomain_lt.le
  refine h.trans ?_
  have := Nat.mul_le_mul_left (2 ^ 11) domainCount_le
  rwa [← pow_add] at this

theorem one_le_card_slotIndex : 1 ≤ Fintype.card SlotIndex :=
  Fintype.card_pos_iff.2 ⟨(⟨0, derivationBlocks_pos⟩, ⟨.surrogates, nofun, reachable_surrogates⟩)⟩

theorem card_otherSlots_eq : Fintype.card OtherSlots =
    Fintype.card RateBits ^ Fintype.card SlotIndex := by
  rw [← Fintype.card_congr slotsEquiv, Fintype.card_fun]

/-- The factorial of `129`: at least `2^700`. -/
theorem factorial_129_ge : (2 : ℕ) ^ 700 ≤ Nat.factorial 129 := by
  rw [show (700 : ℕ) = 175 * 4 from rfl, pow_mul]
  norm_num [Nat.factorial]

/-- The binomial coefficient, times the factorial, is at most the power. -/
theorem choose_mul_factorial_le (n k : ℕ) : n.choose k * k.factorial ≤ n ^ k := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

/-! ## The distinct-slots condition at Keccak's sizes -/

/-- A count over pairs with a bound at every first coordinate. -/
theorem card_filter_prod_le {A B : Type} [Fintype A] [Fintype B] (F : A × B → Prop)
    [DecidablePred F] (f : A → B → Prop) [∀ a b, Decidable (f a b)] (hF : ∀ x, F x ↔ f x.1 x.2)
    (c : ℕ) (h : ∀ a, #(univ.filter fun b ↦ f a b) ≤ c) :
    #(univ.filter F) ≤ Fintype.card A * c := by
  rw [filter_congr fun x _ ↦ hF x, card_filter, Fintype.sum_prod_type]
  calc (∑ a, ∑ b, if f a b then 1 else 0) ≤ ∑ _a : A, c := by
        refine sum_le_sum fun a _ ↦ ?_
        rw [← card_filter]
        exact h a
    _ = Fintype.card A * c := by rw [sum_const, card_univ, smul_eq_mul]

/-- The arithmetic of the slot count, over variables. -/
theorem distinct_arith (D R O n c : ℕ) (hD : D ≤ R * (c * n)) (hc : c * 2 ^ 183 ≤ R)
    (hO : O = n * R) : D * 2 ^ 183 ≤ R * O := by
  calc D * 2 ^ 183 ≤ R * (c * n) * 2 ^ 183 := Nat.mul_le_mul_right _ hD
    _ = R * (n * (c * 2 ^ 183)) := by ring
    _ ≤ R * (n * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ = R * O := by rw [hO]

/-- The constant of the slot count: at most `2^348`, so `2^183` times it is at most the
rates. -/
theorem slot_constant_le :
    (Fintype.card SlotIndex * Fintype.card SlotIndex +
        Fintype.card SlotIndex * (domainCount * seedCount)) * 2 ^ 183 ≤
      Fintype.card RateBits := by
  rw [card_rateBits_eq, seedCount_eq_two_pow]
  have h1 : Fintype.card SlotIndex * Fintype.card SlotIndex ≤ 2 ^ 102 := by
    rw [show (102 : ℕ) = 51 + 51 from rfl, pow_add]
    exact Nat.mul_le_mul card_slotIndex_le card_slotIndex_le
  have h2 : Fintype.card SlotIndex * (domainCount * 2 ^ 256) ≤ 2 ^ 347 := by
    rw [show (347 : ℕ) = 51 + (40 + 256) from rfl, pow_add, pow_add]
    exact Nat.mul_le_mul card_slotIndex_le (Nat.mul_le_mul_right _ domainCount_le)
  have h3 : (2 : ℕ) ^ 102 + 2 ^ 347 ≤ 2 ^ (347 + 1) := two_pow_add_two_pow_le 102 347 (by norm_num)
  calc (Fintype.card SlotIndex * Fintype.card SlotIndex +
        Fintype.card SlotIndex * (domainCount * 2 ^ 256)) * 2 ^ 183
      ≤ 2 ^ (347 + 1) * 2 ^ 183 := Nat.mul_le_mul_right _ ((Nat.add_le_add h1 h2).trans h3)
    _ = 2 ^ (347 + 1 + 183) := by rw [← pow_add]
    _ ≤ 2 ^ 1088 := two_pow_le_two_pow _ _ (by norm_num)

open scoped Classical in
/-- **The slots failing the distinct-slots condition at their key slot**: `2^183` times them
are at most all slots. -/
theorem card_not_distinct_mul_le :
    #(univ.filter fun slots : DerivationSlots ↦
        ¬ DistinctSlots (slotParameter slots.1) slots.2) * 2 ^ 183 ≤
      Fintype.card DerivationSlots := by
  have hD := card_filter_prod_le (A := RateBits) (B := OtherSlots)
    (fun slots ↦ ¬ DistinctSlots (slotParameter slots.1) slots.2)
    (fun keySlot other ↦ ¬ DistinctSlots (slotParameter keySlot) other) (fun _ ↦ Iff.rfl)
    ((Fintype.card SlotIndex * Fintype.card SlotIndex +
        Fintype.card SlotIndex * (domainCount * seedCount)) *
      Fintype.card RateBits ^ (Fintype.card SlotIndex - 1))
    fun keySlot ↦ card_not_distinctSlots_le (slotParameter keySlot)
  rw [show Fintype.card DerivationSlots = Fintype.card RateBits * Fintype.card OtherSlots from
    Fintype.card_prod _ _]
  refine distinct_arith _ _ _ _ _ hD slot_constant_le ?_
  rw [card_otherSlots_eq, ← pow_succ, Nat.sub_add_cancel one_le_card_slotIndex]

/-! ## The violation bound at Keccak's sizes -/

/-- The second and third parts, before the gap's power: at most `2^1415`. -/
theorem parts_two_three_le :
    seedSteps * (Fintype.card RateBits * (mergeBound * derivationBlocks)) +
        domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) *
          (Fintype.card RateBits * seedCount) ≤ 2 ^ 1415 := by
  rw [card_rateBits_eq, seedCount_eq_two_pow]
  have h2 : seedSteps * (2 ^ 1088 * (mergeBound * derivationBlocks)) ≤ 2 ^ 1413 := by
    rw [show (1413 : ℕ) = 307 + (1088 + 18) from rfl, pow_add, pow_add]
    exact Nat.mul_le_mul seedSteps_le (Nat.mul_le_mul_left _ mergeBound_mul_le)
  have h3 : domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) *
      (2 ^ 1088 * 2 ^ 256) ≤ 2 ^ 1414 := by
    rw [show (1414 : ℕ) = 51 + 19 + (1088 + 256) from rfl, pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul blocks_le two_mul_mergeBound_mul_le) le_rfl
  have h4 : (2 : ℕ) ^ 1413 + 2 ^ 1414 ≤ 2 ^ (1414 + 1) :=
    two_pow_add_two_pow_le 1413 1414 (by norm_num)
  rw [show (1415 : ℕ) = 1414 + 1 from rfl]
  exact (Nat.add_le_add h2 h3).trans h4

/-- The arithmetic of the second and third parts, over a base `b ≥ 2` (so that no power of a
literal is ever normalized): `T · G^128 · b^183 · 2 ≤ G^129` when `T ≤ b^1415` and
`b^1599 ≤ G`. -/
theorem term_two_arith (b T G : ℕ) (hb : 2 ≤ b) (hT : T ≤ b ^ 1415) (hG : b ^ 1599 ≤ G) :
    T * G ^ 128 * b ^ 183 * 2 ≤ G ^ 129 := by
  have h : T * b ^ 183 * 2 ≤ G := by
    calc T * b ^ 183 * 2 ≤ b ^ 1415 * b ^ 183 * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT)
      _ = 2 * b ^ (1415 + 183) := by rw [← pow_add, Nat.mul_comm]
      _ ≤ b * b ^ (1415 + 183) := Nat.mul_le_mul_right _ hb
      _ = b ^ (1415 + 183 + 1) := (pow_succ' b _).symm
      _ = b ^ 1599 := by rw [show (1599 : ℕ) = 1415 + 183 + 1 from rfl]
      _ ≤ G := hG
  calc T * G ^ 128 * b ^ 183 * 2 = (T * b ^ 183 * 2) * G ^ 128 := by ring
    _ ≤ G * G ^ 128 := Nat.mul_le_mul_right _ h
    _ = G ^ 129 := (pow_succ' G 128).symm

/-- The arithmetic of the first part, over a base `b ≥ 2`: `a · C · (R · S)^129 · b^183 · 2 ≤
G^129` when `a ≤ b^51`, `C · F ≤ S^129`, `b^700 ≤ F`, `b^1599 ≤ G`, `R = b^1088` and
`S = b^256`. -/
theorem term_one_arith (b a C F G R S : ℕ) (hb : 2 ≤ b) (ha : a ≤ b ^ 51)
    (hC : C * F ≤ S ^ 129) (hF : b ^ 700 ≤ F) (hG : b ^ 1599 ≤ G) (hR : R = b ^ 1088)
    (hS : S = b ^ 256) :
    a * (C * (R * S) ^ 129) * b ^ 183 * 2 ≤ G ^ 129 := by
  have hb1 : 1 ≤ b := le_trans (by decide) hb
  have hFpos : 0 < F :=
    lt_of_lt_of_le (pow_pos (lt_of_lt_of_le (by decide) hb) 700) hF
  refine Nat.le_of_mul_le_mul_right ?_ hFpos
  -- the powers of the base, split with their exponents kept symbolic
  have hpow : b ^ 51 * b ^ 183 * 2 * (S ^ 129 * (R ^ 129 * S ^ 129)) =
      2 * b ^ (51 + 183 + (256 * 129 + (1088 * 129 + 256 * 129))) := by
    rw [hR, hS, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul]
    ac_rfl
  have hpow' : b ^ (700 + 1599 * 129) = b ^ 700 * (b ^ 1599) ^ 129 := by
    rw [pow_add, pow_mul]
  have hexp : 51 + 183 + (256 * 129 + (1088 * 129 + 256 * 129)) + 1 ≤ 700 + 1599 * 129 := by
    norm_num
  calc a * (C * (R * S) ^ 129) * b ^ 183 * 2 * F
      = (a * b ^ 183 * 2) * ((C * F) * (R ^ 129 * S ^ 129)) := by rw [mul_pow]; ring
    _ ≤ (b ^ 51 * b ^ 183 * 2) * (S ^ 129 * (R ^ 129 * S ^ 129)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
          (Nat.mul_le_mul_right _ hC)
    _ = 2 * b ^ (51 + 183 + (256 * 129 + (1088 * 129 + 256 * 129))) := hpow
    _ ≤ b * b ^ (51 + 183 + (256 * 129 + (1088 * 129 + 256 * 129))) := Nat.mul_le_mul_right _ hb
    _ = b ^ (51 + 183 + (256 * 129 + (1088 * 129 + 256 * 129)) + 1) := (pow_succ' b _).symm
    _ ≤ b ^ (700 + 1599 * 129) := Nat.pow_le_pow_right hb1 hexp
    _ = b ^ 700 * (b ^ 1599) ^ 129 := hpow'
    _ ≤ F * G ^ 129 := Nat.mul_le_mul hF (Nat.pow_le_pow_left hG _)
    _ = G ^ 129 * F := Nat.mul_comm _ _

/-- **The violation bound, times `2^183`, is at most the gap's power.** -/
theorem violation_mul_le :
    (domainCount * derivationBlocks *
        (seedCount.choose (mergeBound + 1) *
          (Fintype.card RateBits * seedCount) ^ (mergeBound + 1)) +
      (seedSteps * (Fintype.card RateBits * (mergeBound * derivationBlocks)) +
        domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) *
          (Fintype.card RateBits * seedCount)) * stateGap ^ mergeBound) * 2 ^ 183 ≤
      stateGap ^ (mergeBound + 1) := by
  have hM : mergeBound + 1 = 129 := rfl
  have hM' : mergeBound = 128 := rfl
  have h1 := term_one_arith 2 (domainCount * derivationBlocks) (seedCount.choose 129)
    (Nat.factorial 129) stateGap (Fintype.card RateBits) seedCount le_rfl blocks_le
    (choose_mul_factorial_le _ _) factorial_129_ge stateGap_ge card_rateBits_eq seedCount_eq_two_pow
  have h2 := parts_two_three_le
  rw [hM'] at h2
  have h3 := term_two_arith 2 _ stateGap le_rfl h2 stateGap_ge
  rw [hM, hM']
  generalize domainCount * derivationBlocks *
    (seedCount.choose 129 * (Fintype.card RateBits * seedCount) ^ 129) = T₁ at h1 ⊢
  generalize (seedSteps * (Fintype.card RateBits * (128 * derivationBlocks)) +
    domainCount * derivationBlocks * (2 * (128 * (derivationBlocks - 1))) *
      (Fintype.card RateBits * seedCount)) * stateGap ^ 128 = T₂ at h3 ⊢
  generalize stateGap ^ 129 = G at h1 h3 ⊢
  omega

/-! ## The fraction -/

/-- The final arithmetic, over variables. -/
theorem final_arith (A g K Pm Sl Dbad V : ℕ) (hg : 0 < g)
    (h : A * g ≤ K * (Dbad * (Pm * g) + Sl * (Pm * V))) (hD : Dbad * 2 ^ 183 ≤ Sl)
    (hV : V * 2 ^ 183 ≤ g) : A * 2 ^ 182 ≤ K * (Pm * Sl) := by
  have h' : A * 2 ^ 182 * (2 * g) ≤ K * (Pm * Sl) * (2 * g) := by
    calc A * 2 ^ 182 * (2 * g) = A * g * 2 ^ 183 := by
          rw [show (183 : ℕ) = 182 + 1 from rfl, pow_succ]; ring
      _ ≤ K * (Dbad * (Pm * g) + Sl * (Pm * V)) * 2 ^ 183 := Nat.mul_le_mul_right _ h
      _ = K * Pm * ((Dbad * 2 ^ 183) * g + Sl * (V * 2 ^ 183)) := by ring
      _ ≤ K * Pm * (Sl * g + Sl * g) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hD)
            (Nat.mul_le_mul_left _ hV))
      _ = K * (Pm * Sl) * (2 * g) := by ring
  exact Nat.le_of_mul_le_mul_right h' (by omega)

/-- A fraction `n / m` with `n · 2^e ≤ m` is at most `2^-e`. -/
theorem fraction_of_mul_two_pow_le' (n m e : ℕ) (h : n * 2 ^ e ≤ m) :
    (n : ℝ≥0∞) / m ≤ (2 ^ e : ℝ≥0∞)⁻¹ := by
  have hdiv : (n : ℝ≥0∞) / m ≤ ((1 : ℕ) : ℝ≥0∞) / ((2 ^ e : ℕ) : ℝ≥0∞) :=
    natCast_div_le_natCast_div (two_pow_ne_zero e) (by rw [Nat.mul_one]; exact h)
  rwa [Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat] at hdiv

open scoped Classical in
/-- **The seed-fiber condition at Keccak's sizes**: a uniform public part fails
`GoodPublicFibers P 2` for at most a `2^-182` fraction of the public parts. -/
theorem fraction_not_goodPublicFibers_keccak :
    (#(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) : ℝ≥0∞) /
        Fintype.card PublicTable ≤ (2 ^ 182 : ℝ≥0∞)⁻¹ := by
  refine fraction_of_mul_two_pow_le' _ _ 182 ?_
  rw [show Fintype.card PublicTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
    (Fintype.card (Equiv.Perm SpongeState) * Fintype.card DerivationSlots) by
      rw [Fintype.card_prod, Fintype.card_prod]]
  have hpos : 0 < stateGap ^ (mergeBound + 1) :=
    pow_pos (lt_of_lt_of_le (Nat.pos_of_ne_zero (two_pow_ne_zero 1599)) stateGap_ge) _
  exact final_arith _ _ _ _ _ _ _ hpos card_not_goodPublicFibers_mul_le card_not_distinct_mul_le
    violation_mul_le

end leanSphincs.Quantum
