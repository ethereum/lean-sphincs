module

public import Proof.Quantum.Curves.Budget

@[expose] public section

/-!
# Evaluated dyadic tables: Qrom

**Scalar evaluations of `curve`, not win claims.** For each mode and profile, the curve at the
direct counts `q = 0, 2^30, 2^40, 2^50, 2^60, 2^64` (`direct`) and at `2q` (`coherent`, the
choice-register compilation doubling the count). Each entry is an upper bound `m / 2^k` with
`512 ≤ m < 1024`, obtained from `raw_le_num` (the scan term bounded through one integer inequality
at resolution `2^-100`) and an exact rational comparison. Columns: the count passed to `curve`
(`2^31` is the coherent `2 · 2^30`, and so on). Values (`≈`, rounded up):

| mode, profile | 0 | 2^30 | 2^31 | 2^40 | 2^41 | 2^50 | 2^51 | 2^60 | 2^61 | 2^64 | 2^65 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Qrom automated | 5.87e-18 | 5.87e-18 | 5.87e-18 | 5.92e-18 | 5.96e-18 | 1.09e-16 | 3.14e-16 | 4.54e-11 | 1.81e-10 | 1.15e-08 | 4.58e-08 |
| Qrom standard | 1.45e-17 | 1.45e-17 | 1.45e-17 | 1.47e-17 | 1.48e-17 | 2.6e-16 | 6.58e-16 | 4.79e-11 | 1.88e-10 | 1.16e-08 | 4.62e-08 |
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped


namespace Qrom

theorem automated_direct_0 : curve .automated (0) ≤ 866 / 2 ^ 67 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 17592186044416 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_30 : curve .automated (2 ^ 30) ≤ 866 / 2 ^ 67 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 17592320261633 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_30 : curve .automated (2 * 2 ^ 30) ≤ 866 / 2 ^ 67 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 17592454477825 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_40 : curve .automated (2 ^ 40) ≤ 873 / 2 ^ 67 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 17729092280763 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_40 : curve .automated (2 * 2 ^ 40) ≤ 880 / 2 ^ 67 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 17864949380793 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_50 : curve .automated (2 ^ 50) ≤ 1001 / 2 ^ 63 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 72534441246645 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_50 : curve .automated (2 * 2 ^ 50) ≤ 723 / 2 ^ 61 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 101059414821700 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_60 : curve .automated (2 ^ 60) ≤ 799 / 2 ^ 44 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 2251868532113440 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_60 : curve .automated (2 * 2 ^ 60) ≤ 795 / 2 ^ 42 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 3184574427900164 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_64 : curve .automated (2 ^ 64) ≤ 788 / 2 ^ 36 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 9007216434593793 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_64 : curve .automated (2 * 2 ^ 64) ≤ 787 / 2 ^ 34 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 12738115493047753 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_0 : curve .standard (0) ≤ 535 / 2 ^ 65 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 18014398509481984 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_30 : curve .standard (2 ^ 30) ≤ 535 / 2 ^ 65 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 18014535947911172 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_30 : curve .standard (2 * 2 ^ 30) ≤ 535 / 2 ^ 65 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 18014673385291808 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_40 : curve .standard (2 ^ 40) ≤ 541 / 2 ^ 65 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 18154590495501122 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_40 : curve .standard (2 * 2 ^ 40) ≤ 547 / 2 ^ 65 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 18293708165931055 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_50 : curve .standard (2 ^ 50) ≤ 600 / 2 ^ 61 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 74275267836563568 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_50 : curve .standard (2 * 2 ^ 50) ≤ 759 / 2 ^ 60 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 103484840777420545 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_60 : curve .standard (2 ^ 60) ≤ 842 / 2 ^ 44 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 2305913376884162559 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_60 : curve .standard (2 * 2 ^ 60) ≤ 825 / 2 ^ 42 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 3261004214169767891 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_64 : curve .standard (2 ^ 64) ≤ 799 / 2 ^ 36 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 9223389629024043040 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_64 : curve .standard (2 * 2 ^ 64) ≤ 794 / 2 ^ 34 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 13043830264880898479 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

end Qrom


end leanSphincs.QuantumGame.Curves
