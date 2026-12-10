import Evm.EY.Need

/-!
# The bound analysis is sound
-/

namespace leanSphincs.EY
open leanSphincs.Evm

/-- The value of an expression of the analysed fragment. -/
def pv (env : ℕ → Word) : Evm.Expr → Word
  | .lit n => BitVec.ofNat 256 n
  | .var x => env x
  | .op .and [a, b] => pv env a &&& pv env b
  | .op .sub [a, b] => pv env a - pv env b
  | .op .byte [a, b] =>
    if (pv env a).toNat < 32 then BitVec.ofNat 256 (((pv env b).bytes.getD (pv env a).toNat 0).toNat) else 0
  | _ => 0

/-- Such an expression evaluates to its value and leaves the state. -/
theorem eval_pv (P : Program) (c : Ctx) (f : ℕ) (s : Evm.State) :
    ∀ e, isPv e = true → evalExpr P c f s e = some (.ok ([pv s.env e], s))
  | .lit n, _ => by rw [evalExpr]; rfl
  | .var x, _ => by rw [evalExpr]; rfl
  | .op .and [a, b], h | .op .sub [a, b], h | .op .byte [a, b], h => by
    simp only [isPv, Bool.and_eq_true] at h
    rw [evalExpr, evalArgs, evalArgs, evalArgs]
    dsimp only
    rw [eval_pv P c f s b h.2]
    dsimp only
    rw [eval_pv P c f s a h.1]
    rfl

theorem maxByte_ge (L k j : ℕ) (hj : j ≤ k) (hj' : j < 32) : byteOf L j ≤ maxByte L k := by
  unfold maxByte
  have hm : byteOf L j ∈ (List.range (min k 31 + 1)).map (byteOf L) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  generalize (List.range (min k 31 + 1)).map (byteOf L) = l at hm
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hm with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem sub_bound (x a : ℕ) (hx : x ≤ a) (ha : a < 2 ^ 256) : (2 ^ 256 - x + a) % 2 ^ 256 ≤ a := by
  rw [show 2 ^ 256 - x + a = (a - x) + 2 ^ 256 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bytes_lt (w : Word) (j : ℕ) : ((w.bytes.getD j 0).toNat) < 256 := UInt8.toNat_lt _

theorem isPv_op {o : Op} {args : List Evm.Expr} (h : isPv (.op o args) = true) :
    ∃ a b, args = [a, b] ∧ (o = .and ∨ o = .sub ∨ o = .byte) ∧ isPv a = true ∧ isPv b = true := by
  rcases o <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all [isPv]

/-- **The analysis is sound**: an expression's value is at most its bound. -/
theorem bnd0_sound (B : List (Option ℕ)) (env : ℕ → Word)
    (hB : ∀ i k, B.getD i none = some k → (env i).toNat ≤ k) :
    ∀ e k, isPv e = true → bnd0 B e = some k → (pv env e).toNat ≤ k
  | .lit n, k, _, h => by
    simp only [bnd0] at h
    split_ifs at h with hn
    cases h
    simp only [pv, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  | .var x, k, _, h => hB x k h
  | .call _ _, k, hp, h => by simp [isPv] at hp
  | .op o args, k, hp, h => by
    obtain ⟨a, b, hab, ho, ha, hb⟩ := isPv_op hp
    have iha := bnd0_sound B env hB a
    have ihb := bnd0_sound B env hB b
    subst hab
    rcases ho with rfl | rfl | rfl
    · simp only [bnd0] at h
      simp only [pv, BitVec.toNat_and]
      split at h <;> cases h
      · exact le_min (le_trans Nat.and_le_left (iha _ ha ‹_›)) (le_trans Nat.and_le_right (ihb _ hb ‹_›))
      · exact le_trans Nat.and_le_left (iha _ ha ‹_›)
      · exact le_trans Nat.and_le_right (ihb _ hb ‹_›)
    · match a, ha, h with
      | .lit a, _, h =>
        simp only [bnd0] at h
        split at h
        · split_ifs at h with hk
          cases h
          have := ihb _ hb ‹_›
          simp only [pv, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
          exact sub_bound _ _ (by omega) hk.2
        · cases h
      | .var _, _, h | .op _ _, _, h | .call _ _, _, h => simp [bnd0] at h
    · simp only [pv]
      split_ifs with hi
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (bytes_lt _ _) (by norm_num))]
        match b, hb, h with
        | .lit L, _, h =>
          simp only [bnd0] at h
          split at h
          · cases h
            exact maxByte_ge L _ _ (iha _ ha ‹_›) hi
          · cases h; exact Nat.le_of_lt_succ (UInt8.toNat_lt _)
        | .var _, _, h | .op _ _, _, h | .call _ _, _, h =>
          simp only [bnd0] at h; cases h
          exact Nat.le_of_lt_succ (UInt8.toNat_lt _)
      · simp
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf; subst hab; simp; omega)

theorem bnd_sound (B : List (Option ℕ)) (env : ℕ → Word)
    (hB : ∀ i k, B.getD i none = some k → (env i).toNat ≤ k) (e : Evm.Expr) (k : ℕ)
    (h : bnd B e = some k) : isPv e = true ∧ (pv env e).toNat ≤ k := by
  unfold bnd at h
  split_ifs at h with hp
  exact ⟨hp, bnd0_sound B env hB e k hp h⟩

end leanSphincs.EY
