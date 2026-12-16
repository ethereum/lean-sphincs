module

public import Proof.Geas.Control
public import Proof.Geas.Fors
public import Proof.Geas.Layer
public import Proof.Evm.Refine

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

/-- The standalone ABI uses dynamic bytes: no check on the low padding of
loaded words. The comparison is exactly equality of the first twenty bytes. -/
def check (H : Hashes Id) (sig : Bytes) (p r m n : Wd) : Bool :=
  let d := digest H sig p r m n
  checkLayers
    (layer H sig p (addr₀ p d) (base₀ p d ||| (2 <<< 96)) (leaf₀ d) (forest H sig p d) 3760 5)
    (fun x => layer H sig p (addr₁ p d) (middle p d ||| (2 <<< 96)) (leaf₁ d) x 4664 5)
    (fun y => layer H sig p (addr₂ p d) (upper p ||| (2 <<< 96)) (leaf₂ d) y 5568 20)
    (fun w => high w == high r)

theorem check_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p r m n : Wd) (hs : sig.length = 6772) :
    check H sig p r m n = Id.run (Gen.verify H (high p ++ high r) (bytes m ++ (bytes n).take 8) sig) := by
  have hm : (bytes m ++ (bytes n).take 8).length = 40 := by simp [length_bytes]
  rw [gen_verify_eq H (high p) (high r) _ sig _ _ (length_high p) (length_high r) hm hs
    (digest_eq H hH sig p r m n hs)]
  unfold check
  refine (checkLayers_eq true _ _ _ _ _ _ _ _ ?_ ?_ ?_ (fun _ => rfl)).trans (Bool.true_and _)
  · rw [← forest_eq H hH sig p _ hs]
    exact layer_eq H hH sig p _ _ _ _ 3760 5 _ 0 (layerAddr₀ p _) (position_lt _ 0 (by decide))
      (by decide) (by omega)
  · intro x
    exact layer_eq H hH sig p _ _ _ x 4664 5 _ 1 (layerAddr₁ p _) (position_lt _ 1 (by decide))
      (by decide) (by omega)
  · intro x
    exact layer_eq H hH sig p _ _ _ x 5568 20 _ 2 (layerAddr₂ p _) (position_lt _ 2 (by decide))
      (by decide) (by omega)

private theorem low_or {a b : Wd} (ha : a <<< 192 = 0) (hb : b <<< 192 = 0) :
    (a ||| b) <<< 192 = 0 := by rw [BitVec.shiftLeft_or_distrib, ha, hb]; rfl

private theorem low_mask (a : Wd) {b : Wd} (hb : b <<< 192 = 0) :
    (a &&& b) <<< 192 = 0 := by rw [BitVec.shiftLeft_and_distrib, hb]; exact BitVec.and_zero

private theorem low_tail (p : Wd) : tail p <<< 192 = 0 := low_mask _ (by rfl)
private theorem low_base (p d : Wd) : base₀ p d <<< 192 = 0 :=
  low_or (low_tail p) (low_mask _ (by rfl))
private theorem low_one (p d : Wd) : base₁ p d <<< 192 = 0 :=
  low_or (low_tail p) (low_mask _ (by rfl))

private theorem masked (x n : Wd) (h : ℕ) (lt : n.toNat < 2^h) : (x &&& n).toNat < 2^h := by
  rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right lt

variable (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (p d : Wd)

include hc in
private theorem final_run (v : Wd) (m : Mem) (seed : Seed m p) (full : Full m) :
    Done H c 0x1b78 [v,leaf₂ d,tail p] m (.ret (answer
      ((layer H sig p (addr₂ p d) (upper p ||| (2 <<< 96)) (leaf₂ d) v 5568 20).elim false
        (fun w => high w == high (load c.data 152))))) 19248 := by
  exact layer_run H c sig hc p (addr₂ p d) (upper p ||| (2 <<< 96)) (leaf₂ d) v 0x1ba3 m seed full
    _ [leaf₂ d,upper p] [] (of_decide_eq_true rfl) (by decide) 0x1b78 47 13 5568 20 0x1bb5 0x1eb4
    2446 28 (.inr (.inr rfl)) (masked _ _ _ (by decide))
    (low_or (low_or (low_tail p) (low_mask _ rfl)) rfl) (low_or (low_or (low_tail p) rfl) rfl)
    rfl (enter₂ H c m p d v) (back₂ H c p d) _ (fun w u _ _ => compare_root H c w u)

include hc in
private theorem middle_run (v : Wd) (m : Mem) (seed : Seed m p) (full : Full m) :
    Done H c 0x1a69 [v,tree d,tail p] m (.ret (answer
      ((layer H sig p (addr₁ p d) (middle p d ||| (2 <<< 96)) (leaf₁ d) v 4664 5).elim false fun x =>
        (layer H sig p (addr₂ p d) (upper p ||| (2 <<< 96)) (leaf₂ d) x 5568 20).elim false
          (fun w => high w == high (load c.data 152))))) 36665 := by
  exact layer_run H c sig hc p (addr₁ p d) (middle p d ||| (2 <<< 96)) (leaf₁ d) v 0x1aa2 m seed full
    _ [leaf₁ d,leaf₂ d,middle p d,tail p] [leaf₂ d,tail p] (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    0x1a69 80 16 4664 5 0x1ab5 0x1b78 607 19248 (.inr (.inl rfl)) (masked _ _ _ (by decide))
    (low_or (low_or (low_one p d) (low_mask _ rfl)) rfl) (low_or (low_or (low_one p d) rfl) rfl)
    rfl (enter₁ H c m p d v) (back₁ H c p d) _ (final_run H c sig hc p d)

include hc in
theorem check_run :
    Done H c 0x55 [] zero (.ret (answer (check H sig (load c.data 132) (load c.data 152)
      (load c.data 228) (load c.data 260)))) 76191 := by
  let p := load c.data 132
  let d := digest H sig p (load c.data 152) (load c.data 228) (load c.data 260)
  obtain ⟨m, init, s, hdr⟩ := setup H c sig hc
  obtain ⟨u, trees, seed⟩ := forest_run H c sig hc p d m s hdr
    [addr₀ p d,base₀ p d,leaf₀ d,tree d,tail p] (of_decide_eq_true rfl)
  have full := trees.full (init.full full_zero)
  refine Done.pre (init.trans trees) (g := 54022) ?_
  exact layer_run H c sig hc p (addr₀ p d) (base₀ p d ||| (2 <<< 96)) (leaf₀ d) (forest H sig p d)
    0x1993 u seed full _ [base₀ p d,leaf₀ d,tree d,tail p] [tree d,tail p]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) 0x1988 20 16 3760 5 0x19a6 0x1a69 607 36665
    (.inl rfl) (masked _ _ _ (by decide)) (low_or (low_base p d) (low_mask _ rfl))
    (low_or (low_base p d) rfl) rfl (enter₀ H c u p d _) (back₀ H c p d) _ (middle_run H c sig hc p d)

end leanSphincs.Evm.Geas
