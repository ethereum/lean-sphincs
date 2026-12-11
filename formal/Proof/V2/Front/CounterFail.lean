module

public import Proof.V2.Front.Interface
public import Proof.Scheme.Code
public import Proof.Scheme.Search

@[expose] public section

/-!
# The counter-failure rate (PHASE1B-v2 §8.1; PLAN-FRONTEND §F1, items G3 and G4)

The parts of `ε_ctr = 2^29 (1 − 2^-10.7476)^(2^32)` that do not involve the game:

- `codeCount_targetSum`: the code `{x : Encoding | Σ x = 340}` has exactly
  `12971737023669964696945882972726250491320 ≈ 2^133.2525` words;
- `ctrRate_le_codeCount`: so a uniform 144-bit digest is a codeword with probability at least
  `2^-10.7476` (the exact share is `2^-10.7475045…`), checked by `decide +kernel` on
  `2^(144·2500) ≤ codeCount^2500 · 2^26869`;
- `failMass_le`: one counter trial rejects a uniform hash output with probability at most `1 − 2^-10.7476`, since
  each codeword has `2^112` outputs that decode to it;
- `failMass_pow_le`: all `2^32` trials of one key's search reject with probability at most
  `(1 − 2^-10.7476)^(2^32)`;
- `card_keyAt_le`: the keys on the paths of the indices, `keyAt i lay`, are at most `2^29` (at a 28-bit index:
  `2^28` bottom keys, at most `2^23` per layer above, at most five layers). This holds for every set of indices, so
  for the kept subtree of the pruned keys too.
-/

open ENNReal Finset

namespace leanSphincs.V2

variable [Params]

open Completeness TargetSum

/-! ## The code's size and the per-trial success rate -/

/-- The per-trial success rate of `ε_ctr`, `2^-10.7476`. -/
noncomputable def ctrRate : ℝ := (2 : ℝ) ^ (-(107476 / 10000 : ℝ))

omit [Params] in
theorem ctrRate_nonneg : 0 ≤ ctrRate := Real.rpow_nonneg (by norm_num) _

omit [Params] in
theorem ctrRate_pow : ctrRate ^ 2500 = (1 / 2 : ℝ) ^ 26869 := by
  rw [ctrRate, ← Real.rpow_natCast ((2 : ℝ) ^ (-(107476 / 10000 : ℝ))) 2500, ← Real.rpow_mul (by norm_num),
    show -(107476 / 10000 : ℝ) * ((2500 : ℕ) : ℝ) = -((26869 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

omit [Params] in
theorem ctrRate_le_one : ctrRate ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)

omit [Params] in
theorem epsCtr_eq : epsCtr = 2 ^ 29 * (1 - ctrRate) ^ (2 ^ 32 : ℕ) := rfl

set_option exponentiation.threshold 1024 in
/-- The code of digit sum `340` over 36 base-16 digits has `12971737023669964696945882972726250491320` words. -/
theorem codeCount_targetSum : codeCount targetSum = 12971737023669964696945882972726250491320 := by
  rw [codeCount_target, Nat.geomSum_eq (by decide), chainLength_eq, numChains_eq, targetSum_eq]
  decide +kernel

/-- **The per-trial success rate** (PHASE1B-v2 §8.1): `2^-10.7476 ≤ codeCount 340 / 2^144`. -/
theorem ctrRate_le_codeCount : ctrRate ≤ (codeCount targetSum : ℝ) / 2 ^ 144 := by
  rw [← pow_le_pow_iff_left₀ ctrRate_nonneg (by positivity) (by norm_num : (2500 : ℕ) ≠ 0), ctrRate_pow,
    div_pow, div_pow, one_pow, codeCount_targetSum, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (by decide +kernel :
    ((2 : ℕ) ^ 144) ^ 2500 ≤ (12971737023669964696945882972726250491320 : ℕ) ^ 2500 * 2 ^ 26869)

/-! ## The per-trial rejection share -/

/-- Each codeword has `2^(256 − 144)` hash outputs that decode to it. -/
theorem codeCount_mul_le_card_accepting :
    codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) ≤
      (Finset.univ.filter fun u : HashOutput => (decodeOutput u).isSome).card := by
  have hS : ((Finset.univ.filter fun x : Encoding => TargetSum.sum x = targetSum) ×ˢ
      (Finset.univ : Finset (Fin (2 ^ (256 - numChains * winternitzBits))))).card =
      codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← hS]
  apply Finset.card_le_card_of_injOn (fun p => outputOf p.1 p.2.val)
  · intro p hp
    have hvalid : Valid p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    simp [decodeOutput_outputOf p.1 hvalid p.2.isLt]
  · intro p _ q _ heq
    have heq' : outputOf p.1 p.2.val = outputOf q.1 q.2.val := heq
    have e1 := congrArg outputEncoding heq'
    rw [outputEncoding_outputOf _ p.2.isLt, outputEncoding_outputOf _ q.2.isLt] at e1
    have e2 := congrArg outputValue heq'
    rw [outputValue_outputOf _ p.2.isLt, outputValue_outputOf _ q.2.isLt, e1] at e2
    exact Prod.ext e1 (Fin.ext (Nat.add_left_cancel e2))

/-- **One trial rejects with probability at most `1 − 2^-10.7476`.** -/
theorem failMass_le : failMass (fun out => decodeOutput out) ≤ ENNReal.ofReal (1 - ctrRate) := by
  set M := Fintype.card HashOutput with hM
  set N := (Finset.univ.filter fun u : HashOutput => decodeOutput u = none).card
  set A := (Finset.univ.filter fun u : HashOutput => (decodeOutput u).isSome).card
  have hA' : A = (Finset.univ.filter fun u : HashOutput => ¬ decodeOutput u = none).card :=
    congrArg Finset.card (Finset.filter_congr fun u _ => Option.isSome_iff_ne_none)
  have hsplit : N + A = M := by
    rw [hA', Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have he : 256 - numChains * winternitzBits = 112 := by rw [numChains_eq, winternitzBits_eq]
  have hA := codeCount_mul_le_card_accepting
  rw [he] at hA
  have hMr : (M : ℝ) = 2 ^ 256 := by rw [hM, Fintype.card_bitVec, hashOutputBits]; push_cast; ring
  have hNle : (N : ℝ) + (codeCount targetSum : ℝ) * 2 ^ 112 ≤ 2 ^ 256 := by
    rw [← hMr]
    exact_mod_cast (Nat.add_le_add_left hA N).trans hsplit.le
  have hrate := mul_le_mul_of_nonneg_right ctrRate_le_codeCount (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have hC : (codeCount targetSum : ℝ) / 2 ^ 144 * 2 ^ 256 = (codeCount targetSum : ℝ) * 2 ^ 112 := by
    rw [show (2 : ℝ) ^ 256 = 2 ^ 144 * 2 ^ 112 by norm_num]
    field_simp
  have hfm : failMass (fun out => decodeOutput out) = ENNReal.ofReal ((N : ℝ) / (M : ℝ)) := by
    rw [failMass, ENNReal.ofReal_div_of_pos (by rw [hMr]; positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [hfm]
  apply ENNReal.ofReal_le_ofReal
  rw [hMr, div_le_iff₀ (by positivity)]
  linarith

/-- **All `2^32` trials of one key's search reject with probability at most `(1 − 2^-10.7476)^(2^32)`.** -/
theorem failMass_pow_le :
    failMass (fun out => decodeOutput out) ^ encodingAttemptLimit ≤
      ENNReal.ofReal ((1 - ctrRate) ^ (2 ^ 32 : ℕ)) := by
  rw [ENNReal.ofReal_pow (by linarith [ctrRate_le_one]), encodingAttemptLimit]
  exact pow_le_pow_left₀ zero_le failMass_le _

/-! ## The keys on the paths of the indices -/

/-- Two indices with the same digits above layer `lay`'s height have the same key at `lay`. -/
theorem keyAt_eq_of_div_eq {i j : Index} {lay : Layer}
    (h : i.val / 2 ^ heightBelow lay = j.val / 2 ^ heightBelow lay) :
    Concrete.keyAt i lay = Concrete.keyAt j lay := by
  simp only [Concrete.keyAt, Prod.mk.injEq, true_and]
  constructor
  · apply Fin.ext
    simp only [Concrete.treeIndexAt, pow_add, ← Nat.div_div_eq_div_mul, h]
  · apply Fin.ext
    simp only [Concrete.leafIndexAt, h]

/-- The keys at layer `lay` on the paths of the indices are at most `2^(H − heightBelow lay)`. -/
theorem card_keyAt_layer_le (lay : Layer) :
    (Finset.univ.image fun i : Index => Concrete.keyAt i lay).card ≤ 2 ^ (totalHeight - heightBelow lay) := by
  have hhb : heightBelow lay ≤ totalHeight := by
    have h1 := Params.lower_le
    have h2 : numLayers - 1 - lay.val ≤ numLayers := by omega
    calc heightBelow lay = lowerHeight * (numLayers - 1 - lay.val) := rfl
      _ ≤ lowerHeight * numLayers := Nat.mul_le_mul_left _ h2
      _ ≤ totalHeight := h1
  let rep : ℕ → Index := fun m => ⟨m * 2 ^ heightBelow lay % 2 ^ totalHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  calc (Finset.univ.image fun i : Index => Concrete.keyAt i lay).card
      ≤ (Finset.range (2 ^ (totalHeight - heightBelow lay))).card := by
        apply Finset.card_le_card_of_surjOn (fun m => Concrete.keyAt (rep m) lay)
        intro key hkey
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hkey
        have hpos : 0 < 2 ^ heightBelow lay := Nat.two_pow_pos _
        have hlt : i.val / 2 ^ heightBelow lay < 2 ^ (totalHeight - heightBelow lay) := by
          rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hhb]
          exact i.isLt
        refine ⟨i.val / 2 ^ heightBelow lay, Finset.mem_range.2 hlt, keyAt_eq_of_div_eq ?_⟩
        have hle : i.val / 2 ^ heightBelow lay * 2 ^ heightBelow lay < 2 ^ totalHeight :=
          lt_of_le_of_lt (Nat.div_mul_le_self _ _) i.isLt
        simp only [rep, Nat.mod_eq_of_lt hle, Nat.mul_div_cancel _ hpos]
    _ = 2 ^ (totalHeight - heightBelow lay) := Finset.card_range _

/-- **The keys on the paths of the indices are at most `2^29`** (at a 28-bit index). -/
theorem card_keyAt_le (hH : totalHeight = 28) :
    (Finset.univ.image fun p : Index × Layer => Concrete.keyAt p.1 p.2).card ≤ 2 ^ 29 := by
  have hlow := Params.lowerHeight_ge
  have hle := Params.lower_le
  rw [hH] at hle
  have hL : numLayers ≤ 5 := by nlinarith
  have himage : (Finset.univ.image fun p : Index × Layer => Concrete.keyAt p.1 p.2) =
      Finset.univ.biUnion fun lay : Layer => Finset.univ.image fun i : Index => Concrete.keyAt i lay := by
    ext key
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
    exact ⟨fun ⟨i, lay, h⟩ => ⟨lay, i, h⟩, fun ⟨lay, i, h⟩ => ⟨i, lay, h⟩⟩
  rw [himage]
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum fun lay _ => card_keyAt_layer_le lay).trans ?_
  simp only [heightBelow]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ (totalHeight - lowerHeight * (numLayers - 1 - k))) numLayers,
    ← Finset.sum_range_reflect]
  calc ∑ j ∈ Finset.range numLayers, 2 ^ (totalHeight - lowerHeight * (numLayers - 1 - (numLayers - 1 - j)))
      ≤ ∑ j ∈ Finset.range numLayers, 2 ^ (28 - 5 * j) := by
        refine Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right (by decide) ?_
        have hj' := Finset.mem_range.1 hj
        rw [show numLayers - 1 - (numLayers - 1 - j) = j by omega, hH]
        have : 5 * j ≤ lowerHeight * j := Nat.mul_le_mul_right _ hlow
        omega
    _ ≤ ∑ j ∈ Finset.range 5, 2 ^ (28 - 5 * j) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hL)
    _ ≤ 2 ^ 29 := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

end leanSphincs.V2
