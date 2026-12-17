module

public import Proof.Spec.Twin

@[expose] public section

/-! The secrets of a one-time key or a FORS tree, six per SHAKE256 call (`Gen.keySecrets`), are secret
`i` from part `i % 6` of call `i / 6`, in order (`keySecrets_eq_map`). -/

namespace leanSphincs.Spec

/-- The calls read `count` secrets in all. -/
theorem sum_min_blocks (c : ℕ) :
    ((List.range ((c + 6 - 1) / 6)).map fun j ↦ min 6 (c - 6 * j)).sum = c := by
  by_cases h : c ≤ 6
  · interval_cases c <;> rfl
  · obtain ⟨d, rfl⟩ : ∃ d, c = 6 + d := ⟨c - 6, by omega⟩
    have ih := sum_min_blocks d
    have hn : (6 + d + 6 - 1) / 6 = (d + 6 - 1) / 6 + 1 := by omega
    rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have hf : ((fun j ↦ min 6 (6 + d - 6 * j)) ∘ Nat.succ) = fun j ↦ min 6 (d - 6 * j) := by
      funext j
      simp only [Function.comp_apply]
      omega
    rw [hf, ih]
    omega
termination_by c
decreasing_by omega

/-- The parts of the calls, in order, are the secrets in order. -/
theorem flatten_blocks {α : Type} (g : ℕ → ℕ → α) (c : ℕ) :
    ((List.range ((c + 6 - 1) / 6)).map fun j ↦ (List.range (min 6 (c - 6 * j))).map (g j)).flatten =
      (List.range c).map fun i ↦ g (i / 6) (i % 6) := by
  by_cases h : c ≤ 6
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · rfl
    · have hn : (c + 6 - 1) / 6 = 1 := by omega
      rw [hn, List.range_one, List.map_singleton, List.flatten_singleton,
        Nat.mul_zero, Nat.sub_zero, Nat.min_eq_right h]
      refine List.map_congr_left fun i hi ↦ ?_
      have := List.mem_range.mp hi
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨d, rfl⟩ : ∃ d, c = 6 + d := ⟨c - 6, by omega⟩
    have ih := flatten_blocks (fun j ↦ g (j + 1)) d
    have hn : (6 + d + 6 - 1) / 6 = (d + 6 - 1) / 6 + 1 := by omega
    rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have hf : ((fun j ↦ (List.range (min 6 (6 + d - 6 * j))).map (g j)) ∘ Nat.succ) =
        fun j ↦ (List.range (min 6 (d - 6 * j))).map (g (j + 1)) := by
      funext j
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 2
      omega
    rw [hf, ih, List.range_add, List.map_append, List.map_map, Nat.mul_zero, Nat.sub_zero,
      show min 6 (6 + d) = 6 by omega]
    -- the first call is secrets 0 to 5 by computation; the others, shifted by 6
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply]
    rw [show (6 + i) / 6 = i / 6 + 1 by omega, show (6 + i) % 6 = i % 6 by omega]
termination_by c
decreasing_by omega

/-- `keySecrets` with fixed hashes: secret `i` is part `i % 6` of call `i / 6`, when call `j` read to
`k ≤ 6` secrets gives the parts `g j 0, …, g j (k - 1)`. -/
theorem keySecrets_eq_map (H : Hashes Id) (P S : Bytes) (count layer tree typ keypair first : ℕ)
    (g : ℕ → ℕ → Bytes)
    (hg : ∀ j k, j < (count + PER_CALL - 1) / PER_CALL → k ≤ PER_CALL →
      Gen.secrets H P S k (adrs layer tree typ keypair 0 (first + PER_CALL * j)) = (List.range k).map (g j)) :
    Gen.keySecrets H P S count layer tree typ keypair first =
      (List.range count).map fun i ↦ g (i / PER_CALL) (i % PER_CALL) := by
  unfold Gen.keySecrets
  rw [show PER_CALL = 6 from rfl] at hg ⊢
  show List.flatten ((List.range ((count + 6 - 1) / 6)).mapM fun j ↦ Gen.secrets H P S (min 6 (count - 6 * j))
    (adrs layer tree typ keypair 0 (first + 6 * j)) : Id _) = _
  rw [show ∀ (f : ℕ → Id (List Bytes)) (l : List ℕ), l.mapM f = l.map f from fun _ _ ↦ List.idRun_mapM,
    ← flatten_blocks g count]
  congr 1
  exact List.map_congr_left fun j hj ↦ hg j _ (List.mem_range.mp hj) (Nat.min_le_left _ _)

end leanSphincs.Spec
