import EvmYul.UInt256

/-!
# The bytes of EVMYulLean's `toBytesBigEndian`

Its digits, its length, and the bound its length gives. `toBytesBigEndian` reverses `toBytes'`, which is private
to `EvmYul.UInt256`; `unfold_toBytes'` unfolds it by its full (private) name.
-/

namespace leanSphincs.EY
open EvmYul

open Lean Elab Tactic in
/-- `unfold` the private `EvmYul.toBytes'`. -/
elab "unfold_toBytes'" : tactic => do
  let n := Name.mkNum (`_private ++ `EvmYul.UInt256) 0 ++ `EvmYul.toBytes'
  evalTactic (← `(tactic| unfold $(mkIdent n)))

theorem toBytesBigEndian_getD (n : ℕ) (j : ℕ) (hj : j < (toBytesBigEndian n).length) :
    ((toBytesBigEndian n).getD j 0).toNat = n / 256 ^ ((toBytesBigEndian n).length - 1 - j) % 256 := by
  simp only [toBytesBigEndian, Function.comp, List.length_reverse] at hj ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse hj, ← List.getD_eq_getElem?_getD]
  generalize (List.length _ - 1 - j) = i
  clear hj
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    match n, ih with
    | 0, _ => unfold_toBytes'; simp
    | n' + 1, ih =>
      unfold_toBytes'
      cases i with
      | zero => simp [UInt8.size]; rfl
      | succ i =>
        simp only [List.getD_cons_succ]
        rw [ih _ (Nat.div_lt_self (by omega) (by decide)) i, Nat.div_div_eq_div_mul, ← pow_succ']

theorem toBytesBigEndian_length_le {n k : ℕ} (h : n < 2 ^ (8 * k)) : (toBytesBigEndian n).length ≤ k := by
  simp only [toBytesBigEndian, Function.comp, List.length_reverse]
  induction k generalizing n with
  | zero => simp at h; subst h; unfold_toBytes'; simp
  | succ e ih =>
    match n with
    | 0 => unfold_toBytes'; simp
    | n + 1 =>
      unfold_toBytes'
      simp only [List.length_cons, Nat.add_le_add_iff_right]
      apply ih (Nat.div_lt_of_lt_mul _)
      rw [Nat.mul_succ, Nat.pow_add] at h
      simp only [UInt8.size]; omega

theorem lt_toBytesBigEndian_length (n : ℕ) : n < 256 ^ (toBytesBigEndian n).length := by
  simp only [toBytesBigEndian, Function.comp, List.length_reverse]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => unfold_toBytes'; simp
    | n' + 1, ih =>
      unfold_toBytes'
      rw [List.length_cons, pow_succ]
      have := ih ((n' + 1) / UInt8.size) (Nat.div_lt_self (by omega) (by decide))
      simp only [UInt8.size, Nat.succ_eq_add_one] at this ⊢
      omega

end leanSphincs.EY
