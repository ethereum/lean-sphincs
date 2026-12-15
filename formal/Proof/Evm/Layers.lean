module

public import Proof.Evm.Control
public import Proof.Evm.Ends
public import Proof.Evm.WotsRun

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-- On a bad digit sum the code returns from the *whole* call. Otherwise it
jumps back to the layer with the WOTS public key on the stack. -/
private theorem wots_run (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p a b t v ret : Wd)
    (xs : List Wd) (off height g : ℕ) (out : Bytes) (hc : Calldata c sig) (hμ : Seed μ p)
    (ho : off + 816 ≤ 6732) (hxs : xs.length ≤ 50) (hd : Dest program ret.toNat)
    (ok : ∀ (ν : Mem) (key : Wd), Seed ν p →
      layer H sig p a b t v off height = some (path H sig p b t (off+804) key height) →
      Run H c out ret.toNat (key :: xs) ν g)
    (bad : layer H sig p a b t v off height = none → out = answer false) :
    Run H c out 0x19f1 (v :: ptr c off :: a :: ret :: xs) μ (g+20713) := by
  have budget : g+20713 = g+20497+216 := (Nat.add_assoc g 20497 216).symm
  rw [budget]
  apply encode_run H c sig μ p a v ret xs off (g+20497) out hc hμ ho hxs (by omega)
  · intro u seed h37 h96 hit
    refine chains_run H c out sig u p a _ ret xs off g hc seed h37 h96 ho hxs hd hit ?_
    intro ν kept
    exact ok ν _ kept (by simp only [layer, ite_eq_left hit])
  · exact fun miss => bad (by simp only [layer, ite_eq_right miss])

variable (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p r n d v : Wd) (out : Bytes)
  (hc : Calldata c sig) (seed : Seed μ p)

include hc seed

theorem run_bottom (g : ℕ)
    (ok : ∀ (u : Mem) (key : Wd), Seed u p →
      layer H sig p (addr₀ p d) (tree₀ p d) ((d >>> 48) &&& 31) v 3760 5 =
        some (path H sig p (tree₀ p d) ((d >>> 48) &&& 31) 4564 key 5) →
      Run H c out 0x238a (key :: ((d >>> 48) &&& 31) :: ptr c 4564 :: tree₀ p d :: lowStack c p r n d) u g)
    (bad : layer H sig p (addr₀ p d) (tree₀ p d) ((d >>> 48) &&& 31) v 3760 5 = none → out = answer false) :
    Run H c out 0x19f1 (v :: ptr c 3760 :: addr₀ p d :: 0x2cda :: saved₀ c p r n d) μ (g+51+20713) := by
  refine wots_run H c sig μ p _ _ _ v 0x2cda (saved₀ c p r n d) 3760 5 (g+51) out hc seed
    (by decide) (by change 16 ≤ 50; decide) dest_2cda ?_ bad
  exact fun u key hs e => to_path₀ H c out u p r n d key g (ok u key hs e)

theorem run_middle (g : ℕ)
    (ok : ∀ (u : Mem) (key : Wd), Seed u p →
      layer H sig p (addr₁ p d) (tree₁ p d) ((d >>> 56) &&& 31) v 4664 5 =
        some (path H sig p (tree₁ p d) ((d >>> 56) &&& 31) 5468 key 5) →
      Run H c out 0x238a (key :: ((d >>> 56) &&& 31) :: ptr c 5468 :: tree₁ p d :: midStack c p r n d) u g)
    (bad : layer H sig p (addr₁ p d) (tree₁ p d) ((d >>> 56) &&& 31) v 4664 5 = none → out = answer false) :
    Run H c out 0x2cf0 (v :: midStack c p r n d) μ (g+51+20713+84) := by
  refine to_layer₁ H c out μ p r n d v (g+51+20713) ?_
  refine wots_run H c sig μ p _ _ _ v 0x2d58 (saved₁ c p r n d) 4664 5 (g+51) out hc seed
    (by decide) (by change 15 ≤ 50; decide) dest_2d58 ?_ bad
  exact fun u key hs e => to_path₁ H c out u p r n d key g (ok u key hs e)

theorem run_top (g : ℕ)
    (ok : ∀ (u : Mem) (key : Wd), Seed u p →
      layer H sig p (addr₂ p d) (tree₂ p) ((d >>> 61) &&& 0x3ffff) v 5568 18 =
        some (path H sig p (tree₂ p) ((d >>> 61) &&& 0x3ffff) 6372 key 18) →
      Run H c out 0x24e8 (key :: ((d >>> 61) &&& 0x3ffff) :: ptr c 6372 :: tree₂ p :: finalStack p r n) u g)
    (bad : layer H sig p (addr₂ p d) (tree₂ p) ((d >>> 61) &&& 0x3ffff) v 5568 18 = none → out = answer false) :
    Run H c out 0x2d6e (v :: topStack c p r n d) μ (g+39+20713+54) := by
  refine to_layer₂ H c out μ p r n d v (g+39+20713) ?_
  refine wots_run H c sig μ p _ _ _ v 0x2da5 (saved₂ c p r n d) 5568 18 (g+39) out hc seed
    (by decide) (by change 11 ≤ 50; decide) dest_2da5 ?_ bad
  exact fun u key hs e => to_path₂ H c out u p r n d key g (ok u key hs e)

end leanSphincs.Evm
