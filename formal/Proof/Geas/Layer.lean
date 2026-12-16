module

public import Proof.Geas.Ladder
public import Proof.Geas.Wots
public import Proof.Geas.Path
public import Proof.Geas.Step

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

/-- WOTS runs from its entry through the dynamic jump back to the calling
layer. An off-sum codeword returns false from the entire frame, not to the caller. -/
theorem layer_run (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (p a b t v ret : Wd) (m : Mem) (seed : Seed m p) (full : Full m)
    (st xs ys : List Wd) (room : xs.length ≤ 9) (depth : ys.length ≤ 10)
    (start enter leave off height pc stop cost gas : ℕ)
    (row : (off+804,height,pc,stop,cost) = (4564,5,0x19a6,0x1a69,607) ∨
      (off+804,height,pc,stop,cost) = (5468,5,0x1ab5,0x1b78,607) ∨
      (off+804,height,pc,stop,cost) = (6372,20,0x1bb5,0x1eb4,2446))
    (ht : t.toNat < 2^height) (ha : a <<< 192 = 0) (hb : b <<< 192 = 0)
    (dst : target ret.toNat = true)
    (call : Steps H c start st m 0x1ec2 (BitVec.ofNat 256 (324+off) :: a :: v :: ret :: xs) m enter)
    (back : ∀ w u, Steps H c ret.toNat (w :: xs) u pc (w :: t :: b :: ys) u leave)
    (f : Wd → Bool) (k : ∀ w u, Seed u p → Full u → Done H c stop (w :: ys) u (.ret (answer (f w))) gas) :
    Done H c start st m (.ret (answer ((layer H sig p a b t v off height).elim false f)))
      (enter + (16714 + (leave + (cost + gas)))) := by
  have fit : off+804 ≤ 6772 := by simp only [Prod.mk.injEq] at row; omega
  have sp : (ret :: xs).length ≤ 10 := by rw [List.length_cons]; omega
  obtain ⟨bad,ok⟩ := wots_start H c sig hc p a v off fit ha m seed (full 1760 12) _ sp
  refine .pre call ?_
  dsimp only [layer]
  split
  · rename_i hit
    obtain ⟨u, setup, su, hdr, ad, buf⟩ := ok hit
    obtain ⟨r, run, sr, leaf⟩ := ladder_run H c sig p a _ off hit u su hdr ad buf _ sp
    have jump := wots_end H c (encoding H sig p a v off) ret r xs room dst
    rw [leaf] at jump
    have wots := (setup.trans run).trans jump
    obtain ⟨l, path, sl⟩ := path_run H c sig hc p b t (chains H sig p a (encoding H sig p a v off) off)
      r sr ys depth (off+804) height pc stop cost row ht hb
    exact .pre wots (.pre (back _ r) (.pre path (k _ l sl (path.full (wots.full full)))))
  · rename_i miss
    exact .more (bad miss) (by omega)

end leanSphincs.Evm.Geas
