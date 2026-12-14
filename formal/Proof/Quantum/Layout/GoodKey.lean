module

public import Proof.Quantum.Layout.Slots
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# The key event has probability at most `(2^31 + 2^25 + 2^20 + 1) / 2^160`

The honest `FORS_ROOTS` and `WOTS_PK` addresses number exactly `2^31 + 2^25 + 2^20`
(`card_rootAddresses`), over both families and all three layers. `GoodKey P prf` excludes the first
20 bytes of each (`rootPrefixes`, one union bound, `goodKey_iff`) and `prf[0:20] = P`; no independence
of the root is assumed. For the uniform 52-byte key expansion output `o`, read as `P = o[0:20]` and
`prf = o[20:52]` as `Spec.keygen` does, `prob_not_goodKey_le` bounds the bad event:

    Pr[¬ GoodKey P prf] ≤ (2^31 + 2^25 + 2^20 + 1) / 2^160 < 2^-128.
-/

namespace leanSphincs.Quantum.Layout

open leanSphincs.Spec
open scoped ENNReal

/-- The honest root addresses as a finite set of `(layer, tree, type, keypair)`. -/
@[irreducible] def rootAddresses : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {0} ×ˢ Finset.range (2 ^ 25) ×ˢ {FORS_ROOTS} ×ˢ Finset.range (2 ^ 5) ∪
  {0} ×ˢ Finset.range (2 ^ 25) ×ˢ {WOTS_PK} ×ˢ Finset.range (2 ^ 5) ∪
  {1} ×ˢ Finset.range (2 ^ 20) ×ˢ {WOTS_PK} ×ˢ Finset.range (2 ^ 5) ∪
  {2} ×ˢ {0} ×ˢ {WOTS_PK} ×ˢ Finset.range (2 ^ 20)

theorem rootAddresses_eq : rootAddresses =
    {0} ×ˢ Finset.range (2 ^ 25) ×ˢ {FORS_ROOTS} ×ˢ Finset.range (2 ^ 5) ∪
    {0} ×ˢ Finset.range (2 ^ 25) ×ˢ {WOTS_PK} ×ˢ Finset.range (2 ^ 5) ∪
    {1} ×ˢ Finset.range (2 ^ 20) ×ˢ {WOTS_PK} ×ˢ Finset.range (2 ^ 5) ∪
    {2} ×ˢ {0} ×ˢ {WOTS_PK} ×ˢ Finset.range (2 ^ 20) := by
  unfold rootAddresses
  rfl

theorem mem_rootAddresses {l t ty kp : ℕ} :
    (l, t, ty, kp) ∈ rootAddresses ↔ RootAddress l t ty kp := by
  rw [rootAddresses_eq]
  simp only [RootAddress, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_range]
  tauto

/-- There are `2^31 + 2^25 + 2^20` honest root addresses. -/
theorem card_rootAddresses : rootAddresses.card = 2 ^ 31 + 2 ^ 25 + 2 ^ 20 := by
  rw [rootAddresses_eq]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range]
    norm_num
  all_goals
    rw [Finset.disjoint_left]
    rintro ⟨l, t, ty, kp⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      FORS_ROOTS, WOTS_PK]
    omega

/-- The first 20 bytes of the honest root addresses: the values of `P` that would let `H_msg` reach
block zero of a `FORS_ROOTS` or `WOTS_PK` input. -/
@[irreducible] def rootPrefixes : Finset Bytes :=
  rootAddresses.image fun a ↦ (adrs a.1 a.2.1 a.2.2.1 a.2.2.2).take 20

theorem rootPrefixes_eq :
    rootPrefixes = rootAddresses.image fun a ↦ (adrs a.1 a.2.1 a.2.2.1 a.2.2.2).take 20 := by
  unfold rootPrefixes
  rfl

theorem card_rootPrefixes_le : rootPrefixes.card ≤ 2 ^ 31 + 2 ^ 25 + 2 ^ 20 := by
  rw [← card_rootAddresses, rootPrefixes_eq]
  exact Finset.card_image_le

theorem goodKey_iff {P prf : Bytes} : GoodKey P prf ↔ P ∉ rootPrefixes ∧ prf.take 20 ≠ P := by
  unfold GoodKey
  rw [rootPrefixes_eq]
  refine and_congr_left' ⟨fun h hmem ↦ ?_, fun h l t ty kp hr hP ↦ h ?_⟩
  · rw [Finset.mem_image] at hmem
    obtain ⟨⟨l, t, ty, kp⟩, hmem, hP⟩ := hmem
    exact h l t ty kp (mem_rootAddresses.mp hmem) hP
  · rw [Finset.mem_image]
    exact ⟨(l, t, ty, kp), mem_rootAddresses.mpr hr, hP⟩

/-- The bad pairs among any `s`: `P` a root prefix (`2^31 + 2^25 + 2^20` values at most) or `prf`
starting with `P` (one value of `P` per `prf`). -/
theorem card_bad_pairs_le (s : Finset (Vector UInt8 20 × Vector UInt8 32)) :
    (s.filter fun k ↦ k.1.toList ∈ rootPrefixes ∨ k.2.toList.take 20 = k.1.toList).card ≤
      (2 ^ 31 + 2 ^ 25 + 2 ^ 20 + 1) * 256 ^ 32 := by
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have hV : (s.image Prod.snd).card ≤ 256 ^ 32 :=
    (Finset.card_le_univ _).trans_eq (Transfer.card_vector_uInt8 32)
  have hA : (s.filter fun k ↦ k.1.toList ∈ rootPrefixes).card ≤ rootPrefixes.card * 256 ^ 32 := by
    calc _ ≤ (rootPrefixes ×ˢ s.image Prod.snd).card :=
          Finset.card_le_card_of_injOn
            (fun k : Vector UInt8 20 × Vector UInt8 32 ↦ (k.1.toList, k.2))
            (fun k hk ↦ by
              have hk' := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
              exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                ⟨hk'.2, Finset.mem_image_of_mem Prod.snd hk'.1⟩))
            (fun k _ k' _ h ↦ Prod.ext (Vector.toList_inj.mp (congrArg Prod.fst h))
              (congrArg Prod.snd h :))
      _ ≤ rootPrefixes.card * 256 ^ 32 := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul_left _ hV
  have hB : (s.filter fun k ↦ k.2.toList.take 20 = k.1.toList).card ≤ 256 ^ 32 := by
    calc _ ≤ (s.image Prod.snd).card :=
          Finset.card_le_card_of_injOn Prod.snd
            (fun k hk ↦ Finset.mem_coe.mpr
              (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1))
            (fun k hk k' hk' h ↦ by
              have e := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
              have e' := (Finset.mem_filter.mp (Finset.mem_coe.mp hk')).2
              exact Prod.ext (Vector.toList_inj.mp (by rw [← e, ← e', h])) h)
      _ ≤ 256 ^ 32 := hV
  have := card_rootPrefixes_le
  calc _ ≤ rootPrefixes.card * 256 ^ 32 + 256 ^ 32 := Nat.add_le_add hA hB
    _ ≤ (2 ^ 31 + 2 ^ 25 + 2 ^ 20) * 256 ^ 32 + 256 ^ 32 := by gcongr
    _ = _ := by ring

/-- The key expansion output split as `Spec.keygen` reads it: `P = o[0:20]`, `prf = o[20:52]`. -/
def splitKey (o : Vector UInt8 52) : Vector UInt8 20 × Vector UInt8 32 :=
  (⟨(o.toList.take 20).toArray, by simp⟩, ⟨(o.toList.drop 20).toArray, by simp⟩)

theorem toList_splitKey_fst (o : Vector UInt8 52) : (splitKey o).1.toList = o.toList.take 20 := by
  simp [splitKey, Vector.toList]

theorem toList_splitKey_snd (o : Vector UInt8 52) : (splitKey o).2.toList = o.toList.drop 20 := by
  simp [splitKey, Vector.toList]

theorem card_not_goodKey_le (s : Finset (Vector UInt8 52)) :
    (s.filter fun o ↦
        o.toList.take 20 ∈ rootPrefixes ∨ (o.toList.drop 20).take 20 = o.toList.take 20).card ≤
      (2 ^ 31 + 2 ^ 25 + 2 ^ 20 + 1) * 256 ^ 32 := by
  refine le_trans (Finset.card_le_card_of_injOn splitKey (t := (s.image splitKey).filter
      fun k ↦ k.1.toList ∈ rootPrefixes ∨ k.2.toList.take 20 = k.1.toList)
    (fun o ho ↦ ?_) (fun o _ o' _ h ↦ ?_)) (card_bad_pairs_le _)
  · have ho' := Finset.mem_filter.mp (Finset.mem_coe.mp ho)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ho'.1, ?_⟩)
    rw [toList_splitKey_fst, toList_splitKey_snd]
    exact ho'.2
  · have h1 := congrArg (fun k ↦ k.1.toList) h
    have h2 := congrArg (fun k ↦ k.2.toList) h
    simp only [toList_splitKey_fst, toList_splitKey_snd] at h1 h2
    exact Vector.toList_inj.mp (by rw [← List.take_append_drop 20 o.toList, h1, h2,
      List.take_append_drop])

/-- **The key event.** For a uniform key expansion output, `P` and `prf` fail `GoodKey` with
probability at most `(2^31 + 2^25 + 2^20 + 1) / 2^160`. -/
theorem prob_not_goodKey_le [SampleableType (Vector UInt8 52)] :
    Pr{let o ← $ᵗ (Vector UInt8 52)}[¬ GoodKey (o.toList.take N) (o.toList.drop N)] ≤
      (2 ^ 31 + 2 ^ 25 + 2 ^ 20 + 1) / 2 ^ 160 := by
  classical
  rw [SampleableType.prEvent_uniformSample, Transfer.card_vector_uInt8]
  have hfilter : (Finset.univ.filter fun o : Vector UInt8 52 ↦
      ¬ GoodKey (o.toList.take N) (o.toList.drop N)) = Finset.univ.filter fun o : Vector UInt8 52 ↦
        o.toList.take 20 ∈ rootPrefixes ∨ (o.toList.drop 20).take 20 = o.toList.take 20 :=
    Finset.filter_congr fun o _ ↦ by rw [goodKey_iff, not_and_or, not_not, not_not]; rfl
  rw [hfilter]
  have hc := card_not_goodKey_le Finset.univ
  calc _ ≤ (((2 ^ 31 + 2 ^ 25 + 2 ^ 20 + 1) * 256 ^ 32 : ℕ) : ℝ≥0∞) / ((256 ^ 52 : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = _ := by
        rw [show (256 ^ 52 : ℕ) = 2 ^ 160 * 256 ^ 32 by norm_num, Nat.cast_mul, Nat.cast_mul,
          ENNReal.mul_div_mul_right _ _ (by norm_num) (ENNReal.natCast_ne_top _)]
        norm_num

end leanSphincs.Quantum.Layout
