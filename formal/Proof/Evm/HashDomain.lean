module

public import Proof.Evm.Bytes

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-- FORS leaves and chains, WOTS encoding, path nodes, message, FORS root, WOTS key.
No equality on unbounded messages or other hash operations is needed. -/
def VerifierHashes (H K : Hashes Id) : Prop :=
  ∀ b : Bytes, b.length ∈ [62, 66, 82, 120, 382, 842] → hash H b = hash K b

namespace VerifierHashes
variable {H K : Hashes Id} (eq : VerifierHashes H K)
include eq

private theorem path_eq (sig : Bytes) (p a t : Wd) (off : ℕ) (v : Wd) (n : ℕ)
    (fits : off + 20*n ≤ sig.length) : path H sig p a t off v n = path K sig p a t off v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path, path, ih (by omega)]
    apply eq
    split <;> simp [header, length_bytes, length_high] <;> omega

theorem forest_eq (sig : Bytes) (hs : sig.length = 6772) (p d : Wd) :
    forest H sig p d = forest K sig p d := by
  have hopen (i : ℕ) (hi : i ∈ List.range 17) :
      opening H sig p (addr₀ p d ||| 3 <<< 96) (forsIndex d i) (20+220*i) =
      opening K sig p (addr₀ p d ||| 3 <<< 96) (forsIndex d i) (20+220*i) := by
    rw [List.mem_range] at hi
    unfold opening
    rw [eq.path_eq _ _ _ _ _ _ _ (by omega), eq _ (by simp [header, length_bytes, length_high])]
  unfold forest
  rw [List.flatMap_congr (l := List.range 17) (fun i hi => congrArg high (hopen i hi))]
  apply eq
  simp [header, length_bytes, List.length_flatMap, length_high]

private theorem links_eq (hdr : Bytes) (hl : hdr.length = 41) (v : Wd) (x : ℕ) :
    links H hdr v x = links K hdr v x := by
  unfold links
  generalize List.range' x (15-x) = l
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [eq _ (by simp [hl, length_high]), ih]

private theorem chains_eq (sig : Bytes) (p a d : Wd) (off : ℕ) :
    chains H sig p a d off = chains K sig p a d off := by
  unfold chains
  have link (i : ℕ) := eq.links_eq ((header p a).take 37 ++ [UInt8.ofNat i,0,0,0])
    (by simp [header, length_bytes])
  simp only [link]
  apply eq
  simp [header, length_bytes, List.length_flatMap, length_high]

theorem layer_eq (sig : Bytes) (p a b t v : Wd) (off height : ℕ)
    (fits : off+804+20*height ≤ sig.length) :
    layer H sig p a b t v off height = layer K sig p a b t v off height := by
  have h : encoding H sig p a v off = encoding K sig p a v off := by
    apply eq
    simp [header, length_bytes, length_high]
    omega
  simp only [layer, h, eq.chains_eq, eq.path_eq sig p b t (off+804) _ height fits]

theorem digest_eq (sig : Bytes) (p r m n : Wd) : digest H sig p r m n = digest K sig p r m n := by
  apply eq
  simp [length_high, length_bytes, show FRAME.length = 20 by decide +kernel]

theorem verify_eq (sig : Bytes) (p r m n : Wd) : verify H sig p r m n = verify K sig p r m n := by
  by_cases hs : sig.length = 6772
  · simp only [verify, eq.digest_eq, eq.forest_eq sig hs,
      eq.layer_eq sig p _ _ _ _ 3760 5 (by omega), eq.layer_eq sig p _ _ _ _ 4664 5 (by omega),
      eq.layer_eq sig p _ _ _ _ 5568 20 (by omega)]
  · simp [verify, hs]

end VerifierHashes
end leanSphincs.Evm
