module

public import Proof.Evm.Abi
public import Proof.Evm.Execution
public import Proof.Evm.ForestRun
public import Proof.Evm.Layers

@[expose] public section
namespace leanSphincs.Evm
open Spec

namespace Verify

private def proceed (x : Option Wd) (k : Wd → Bool) := x.elim false k

private theorem pass {H : Hashes Id} {c : Input} {pc gas : ℕ} {xs : List Wd} {u : Mem}
    {x : Option Wd} {z : Wd} (k : Wd → Bool) (hit : x = some z)
    (h : Run H c (answer (k z)) pc xs u gas) :
    Run H c (answer (proceed x k)) pc xs u gas := by
  subst x
  exact h

private theorem reject {x : Option Wd} (k : Wd → Bool) (miss : x = none) :
    answer (proceed x k) = answer false := by
  subst x
  rfl

private def top (H : Hashes Id) (sig : Bytes) (p r n d v : Wd) : Bool :=
  proceed (layer H sig p (addr₂ p d) (tree₂ p) ((d >>> 61) &&& 0x3ffff) v 5568 18)
    (finish p r n)

private def middle (H : Hashes Id) (sig : Bytes) (p r n d v : Wd) : Bool :=
  proceed (layer H sig p (addr₁ p d) (tree₁ p d) ((d >>> 56) &&& 31) v 4664 5)
    (top H sig p r n d)

private def bottom (H : Hashes Id) (sig : Bytes) (p r n d v : Wd) : Bool :=
  proceed (layer H sig p (addr₀ p d) (tree₀ p d) ((d >>> 48) &&& 31) v 3760 5)
    (middle H sig p r n d)

variable (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p r n d v : Wd)
  (hc : Calldata c sig) (hs : Seed μ p)

include hc hs in
private theorem top_run : Run H c (answer (top H sig p r n d v)) 0x2d6e (v :: topStack p r n d) μ 106300 := by
  refine run_top H c sig μ p r n d v _ hc hs 5100 ?_ ?_
  · intro u key seed hit
    refine pass (finish p r n) hit ?_
    refine path18_run H c _ sig u p (tree₂ p) _ key 0x2db4 (finalStack p r n).tail 6372 100
      hc seed (by decide) (by change 4 ≤ 100; decide) dest_2db4 ?_
    intro ν _
    exact finish_run H c ν _ p r n
  · intro miss
    exact reject (finish p r n) miss

include hc hs in
private theorem middle_run : Run H c (answer (middle H sig p r n d v)) 0x2cf0 (v :: midStack p r n d) μ 212500 := by
  refine run_middle H c sig μ p r n d v _ hc hs 111300 ?_ ?_
  · intro u key seed hit
    refine pass (top H sig p r n d) hit ?_
    refine path5_run H c _ sig u p (tree₁ p d) _ key 0x2d6e (topStack p r n d) 5468 106300
      hc seed (by decide) (by change 12 ≤ 100; decide) dest_2d6e ?_
    intro ν kept
    exact top_run H c sig ν p r n d _ hc kept
  · intro miss
    exact reject (top H sig p r n d) miss

include hc hs in
private theorem bottom_run : Run H c (answer (bottom H sig p r n d v)) 0x19f1
    (v :: ptr 3760 :: addr₀ p d :: 0x2cda :: saved₀ p r n d) μ 318600 := by
  refine run_bottom H c sig μ p r n d v _ hc hs 217500 ?_ ?_
  · intro u key seed hit
    refine pass (middle H sig p r n d) hit ?_
    refine path5_run H c _ sig u p (tree₀ p d) _ key 0x2cf0 (midStack p r n d) 4564 212500
      hc seed (by decide) (by change 13 ≤ 100; decide) dest_2cf0 ?_
    intro ν kept
    exact middle_run H c sig ν p r n d _ hc kept
  · intro miss
    exact reject (middle H sig p r n d) miss

include hc in
theorem body_run (m : Wd) : Run H c (answer (verify H sig p r m n)) 0x29e7 [m,p,196,r,n] μ 405702 := by
  have eq : verify H sig p r m n = bottom H sig p r n (digest H sig p r m n)
      (forest H sig p (digest H sig p r m n)) := by
    simp only [verify, hc.len, ne_eq, not_true_eq_false, ite_false]
    rfl
  rw [eq]
  refine start_run H c _ sig μ p r m n 405400 hc ?_
  dsimp only
  intro u seed hdr
  refine ForsRun.forest_run H c _ sig u p r n _ 318600 hc seed hdr ?_
  intro ν kept
  exact bottom_run H c sig ν p r n _ _ hc kept

end Verify

/-- Every canonical, zero-value ABI call reaches RETURN. The credit is a sufficient
upper bound for runtime execution, not a claim of tightness. -/
theorem run_verify (H : Hashes Id) (sig : Bytes) (p r m n : Wd) (h : sig.length < 2^64)
    (gas : ℕ) (hg : 407000 ≤ gas) :
    Returns image H (abi sig p r m n) gas (answer (verify H sig p r m n)) := by
  refine ⟨1024, 406902, hg, ?_⟩
  refine entry H sig p r m n h _ 405902 ?_
  refine guard_run H _ sig p r m n _ h 405702 ?_
  intro len
  exact Verify.body_run H _ sig _ p r n (calldata sig p r m n len) m

end leanSphincs.Evm
