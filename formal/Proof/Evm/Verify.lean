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
  proceed (layer H sig p (addr₂ p d) (tree₂ p) ((d >>> 53) &&& 0xfffff) v 5568 20)
    (finish p r n)

private def middle (H : Hashes Id) (sig : Bytes) (p r n d v : Wd) : Bool :=
  proceed (layer H sig p (addr₁ p d) (tree₁ p d) ((d >>> 48) &&& 31) v 4664 5)
    (top H sig p r n d)

private def bottom (H : Hashes Id) (sig : Bytes) (p r n d v : Wd) : Bool :=
  proceed (layer H sig p (addr₀ p d) (tree₀ p d) ((d >>> 40) &&& 31) v 3760 5)
    (middle H sig p r n d)

variable (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p r n d v : Wd)
  (hc : Calldata c sig) (hs : Seed μ p)

include hc hs in
private theorem top_run : Run H c (answer (top H sig p r n d v)) 0x2dfd (v :: topStack c p r n d) μ 23422 := by
  refine run_top H c sig μ p r n d v _ hc hs 2616 ?_ ?_
  · intro u key seed hit
    refine pass (finish p r n) hit ?_
    refine path20_run H c _ sig u p (tree₂ p) _ key 0x2e43 (finalStack p r n).tail 6372 47
      hc seed (by decide) (by change 4 ≤ 100; decide) dest_2e43 ?_
    intro ν _
    exact finish_run H c ν _ p r n
  · intro miss
    exact reject (finish p r n) miss

include hc hs in
private theorem middle_run : Run H c (answer (middle H sig p r n d v)) 0x2d7f (v :: midStack c p r n d) μ 44919 := by
  refine run_middle H c sig μ p r n d v _ hc hs 24071 ?_ ?_
  · intro u key seed hit
    refine pass (top H sig p r n d) hit ?_
    refine path5_run H c _ sig u p (tree₁ p d) _ key 0x2dfd (topStack c p r n d) 5468 23422
      hc seed (by decide) (by change 12 ≤ 100; decide) dest_2dfd ?_
    intro ν kept
    exact top_run H c sig ν p r n d _ hc kept
  · intro miss
    exact reject (top H sig p r n d) miss

include hc hs in
private theorem bottom_run : Run H c (answer (bottom H sig p r n d v)) 0x19f1
    (v :: ptr c 3760 :: addr₀ p d :: 0x2d69 :: saved₀ c p r n d) μ 66332 := by
  refine run_bottom H c sig μ p r n d v _ hc hs 45568 ?_ ?_
  · intro u key seed hit
    refine pass (middle H sig p r n d) hit ?_
    refine path5_run H c _ sig u p (tree₀ p d) _ key 0x2d7f (midStack c p r n d) 4564 44919
      hc seed (by decide) (by change 13 ≤ 100; decide) dest_2d7f ?_
    intro ν kept
    exact middle_run H c sig ν p r n d _ hc kept
  · intro miss
    exact reject (middle H sig p r n d) miss

include hc in
theorem body_run (m : Wd) : Run H c (answer (verify H sig p r m n)) 0x2a75 [m,p,base c,r,n] μ 90792 := by
  have eq : verify H sig p r m n = bottom H sig p r n (digest H sig p r m n)
      (forest H sig p (digest H sig p r m n)) := by
    simp only [verify, hc.len, ne_eq, not_true_eq_false, ite_false]
    rfl
  rw [eq]
  refine start_run H c _ sig μ p r m n 90490 hc ?_
  dsimp only
  intro u seed hdr
  refine ForsRun.forest_run H c _ sig u p r n _ 66332 hc seed hdr ?_
  intro ν kept
  exact bottom_run H c sig ν p r n _ _ hc kept

end Verify

/-- Every canonical, zero-value ABI call reaches RETURN. The credit is a sufficient
upper bound for runtime execution, not a claim of tightness. -/
theorem run_verify (H : Hashes Id) (sig : Bytes) (p r m n : Wd) (h : sig.length < 2^64)
    (gas : ℕ) (hg : 91194 ≤ gas) :
    Returns image H (abi sig p r m n) gas (answer (verify H sig p r m n)) := by
  refine ⟨950, 91103, hg, ?_⟩
  refine entry H sig p r m n h _ 90827 ?_
  refine guard_run H _ sig p r m n _ h 90792 (by decide) ?_
  intro len
  exact Verify.body_run H _ sig _ p r n (calldata sig p r m n len) m

/-- The dispatcher need not receive the ABI encoder's preferred layout. -/
theorem run_decoded (H : Hashes Id) (c : Input) (sig : Bytes) (ok : decode c = some sig)
    (gas : ℕ) (hg : 91194 ≤ gas) :
    Returns image H c gas (answer (verify H sig (load c.data 4) (load c.data 36)
      (load c.data 68) (load c.data 100))) := by
  obtain ⟨size, slice⟩ := decoded c sig ok
  refine ⟨950, 91103, hg, dispatch_valid H c sig ok _ 90827 ?_⟩
  refine guard_run H c sig _ _ _ _ _ size 90792 (by decide) ?_
  exact fun len => Verify.body_run H c sig _ _ _ _ (slice len) _

end leanSphincs.Evm
