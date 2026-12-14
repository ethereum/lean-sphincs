module

public import Proof.Quantum.StaticWave.Structural

@[expose] public section

namespace leanSphincs.QuantumGame.Structural

open Spec Private Stopped

variable {H G : Hash} (p : Profile) (P : Word) (T : Table)
  (len : ∀ x, (G x).length = 32) (same : ∀ x : Bytes, x.length ≠ 120 → H x = G x)

include len same

theorem outside (R : Bases) :
    Outside (hashes (withBases H R) P zeros T) (hashes (withBases G R) P zeros T) := by
  refine ⟨rfl, fun _ _ ↦ length_resize .., length_withBases len R, ?_⟩
  intro x hx
  change withBases H R x = withBases G R x
  simp only [withBases, same x hx]

theorem keys (R : Bases) :
    (Gen.keygen (hashes (withBases H R) P zeros T) zeros.toList p.b).run =
      (Gen.keygen (hashes (withBases G R) P zeros T) zeros.toList p.b).run := by
  have hp : P.toList.length = N := Vector.length_toList
  have a := outside P T len same R
  rw [keygen_run (hashes (withBases H R) P zeros T) zeros.toList p.b (expansion_keys P zeros T p zeros),
      keygen_run (hashes (withBases G R) P zeros T) zeros.toList p.b (expansion_keys P zeros T p zeros)]
  have hw := fun j ↦ (a.wots (S := zeros.toList) hp 2 0 j).1
  have hs := (a.secrets (P := P.toList) (S := zeros.toList) (adrs 2 0 SURROGATE) (20 - p.b)).1
  simp only [List.take_left' hp, hw, hs]
  generalize hL : Id.run ((List.range (2 ^ p.b)).mapM
    (Gen.wotsPk (hashes (withBases G R) P zeros T) P.toList zeros.toList 2 0)) = leaves
  have hlen : ∀ x ∈ leaves, x.length = N := by
    rw [← hL, List.idRun_mapM]
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact (a.wots (S := zeros.toList) hp 2 0 j).2
  have hc : leaves.length = 2 ^ p.b := by
    rw [← hL, List.idRun_mapM, List.length_map, List.length_range]
  let node := Gen.treeNode (hashes (withBases G R) P zeros T) P.toList 2 0
  obtain ⟨eq, sizes⟩ := merkle_eq (a.node hp 2 0) p.b leaves hlen
  obtain ⟨levels, width⟩ := merkle_levels node p.b leaves
  rw [eq]
  unfold node at levels width
  generalize (Gen.merkle (Gen.treeNode (hashes (withBases G R) P zeros T) P.toList 2 0)
    p.b leaves).run = kept at levels width sizes ⊢
  have hr : ((kept.getD p.b []).getD 0 []).length = N := by
    have hw' := width p.b le_rfl
    rw [hc, Nat.div_self (Nat.two_pow_pos _)] at hw'
    have hm : kept.getD p.b [] ∈ kept := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    generalize kept.getD p.b [] = lv at hw' hm
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact sizes lv hm _ (List.getElem_mem _)
  have hsur : ∀ x ∈ Id.run (if p.b < 20 then
      Gen.secrets (hashes (withBases G R) P zeros T) P.toList zeros.toList
        (20 - p.b) (adrs 2 0 SURROGATE) else pure []), x.length = N := by
    split
    · exact (a.secrets (P := P.toList) (S := zeros.toList) _ _).2
    · simp
  rw [(surrogateRoot_eq (a.node hp 2 0) p.b hsur hr).1]

theorem pk (R : Bases) :
    (detached p H P T R).pk = (detached p G P T R).pk :=
  congrArg Prod.fst (keys p P T len same R)

theorem key_eq : key p H P T = key p G P T := congrArg Prod.snd (keys p P T len same zeroBases)

theorem wire : Digest.wire p H P T = Digest.wire p G P T := by
  funext d
  unfold Digest.wire root
  rw [key_eq p P T len same]

theorem finish_eq : finish p H P T = finish p G P T := by
  obtain ⟨-, -, hP, -, -, hr⟩ := key_spec p len P T zeroBases
  have hp : (key p G P T).P.length = N := by rw [hP]; exact Vector.length_toList
  funext o
  unfold finish
  rw [key_eq p P T len same]
  exact congrArg (Option.bind o) (funext fun _ ↦ (outside P T len same zeroBases).continuation hp hr.le _)

/-- The whole engine is fixed before exposing a single digest row. Only its
`read` argument depends on those rows. In particular the assertion covers
unsuccessful WOTS searches and arbitrary, even unreachable, scan histories. -/
theorem engine {Y : Type} (proj : Y → HashOutput) :
    Digest.engine p H P T proj = Digest.engine p G P T proj := by
  unfold Digest.engine Digest.pair
  rw [finish_eq p P T len same, wire p P T len same]

end leanSphincs.QuantumGame.Structural
