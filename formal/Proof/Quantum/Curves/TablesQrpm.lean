module

public import Proof.Quantum.Curves.Budget

@[expose] public section

/-!
# Evaluated dyadic tables: Qrpm

**Scalar evaluations of `curve`, not win claims.** For each mode and profile, the curve at the
direct counts `q = 0, 2^30, 2^40, 2^50, 2^60, 2^64` (`direct`) and at `2q` (`coherent`, the
choice-register compilation doubling the count). Each entry is an upper bound `m / 2^k` with
`512 ≤ m < 1024`, obtained from `raw_le_num` (the scan term bounded through one integer inequality
at resolution `2^-100`) and an exact rational comparison. Columns: the count passed to `curve`
(`2^31` is the coherent `2 · 2^30`, and so on). Values (`≈`, rounded up):

| mode, profile | 0 | 2^30 | 2^31 | 2^40 | 2^41 | 2^50 | 2^51 | 2^60 | 2^61 | 2^64 | 2^65 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Qrpm automated | 1.68e-14 | 1.68e-14 | 1.68e-14 | 1.68e-14 | 1.68e-14 | 5.08e-14 | 9.89e-14 | 7.01e-09 | 2.79e-08 | 1.77e-06 | 7.07e-06 |
| Qrpm standard | 2.11e-14 | 2.11e-14 | 2.11e-14 | 2.11e-14 | 2.12e-14 | 7.66e-14 | 1.45e-13 | 5.93e-09 | 2.32e-08 | 1.44e-06 | 5.74e-06 |
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped


namespace Qrpm

theorem automated_direct_0 : curve .automated (0) ≤ 604 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 199032864766431 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_30 : curve .automated (2 ^ 30) ≤ 604 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 199034145996893 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_30 : curve .automated (2 * 2 ^ 30) ≤ 604 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 199035427219108 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_40 : curve .automated (2 ^ 40) ≤ 605 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 200340553087002 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_40 : curve .automated (2 * 2 ^ 40) ≤ 606 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 201639760873890 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_50 : curve .automated (2 ^ 50) ≤ 916 / 2 ^ 54 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 757894569335615 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_50 : curve .automated (2 * 2 ^ 50) ≤ 891 / 2 ^ 53 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 1053182925801450 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_60 : curve .automated (2 ^ 60) ≤ 964 / 2 ^ 37 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 23402236503801346 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_60 : curve .automated (2 * 2 ^ 60) ≤ 958 / 2 ^ 35 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 33095161771450028 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_64 : curve .automated (2 ^ 64) ≤ 950 / 2 ^ 29 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 93605772059519806 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_64 : curve .automated (2 * 2 ^ 64) ≤ 949 / 2 ^ 27 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 132378402738650312 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_0 : curve .standard (0) ≤ 759 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 203809653520824723 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_30 : curve .standard (2 ^ 30) ≤ 759 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 203810965500817920 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_30 : curve .standard (2 * 2 ^ 30) ≤ 759 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 203812277472365643 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_40 : curve .standard (2 ^ 40) ≤ 761 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 205148726361089594 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_40 : curve .standard (2 * 2 ^ 40) ≤ 764 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 206479115134862517 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_50 : curve .standard (2 ^ 50) ≤ 690 / 2 ^ 53 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 776084038999669163 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_50 : curve .standard (2 * 2 ^ 50) ≤ 653 / 2 ^ 52 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1078459316020683921 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_60 : curve .standard (2 ^ 60) ≤ 815 / 2 ^ 37 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 23963890179892578028 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_60 : curve .standard (2 * 2 ^ 60) ≤ 798 / 2 ^ 35 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 33889445653964828358 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_64 : curve .standard (2 ^ 64) ≤ 774 / 2 ^ 29 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 95852310588948281191 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_64 : curve .standard (2 * 2 ^ 64) ≤ 770 / 2 ^ 27 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 135555484404377919311 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

end Qrpm


end leanSphincs.QuantumGame.Curves
