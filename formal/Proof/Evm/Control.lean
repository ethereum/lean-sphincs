module

public import Proof.Evm.Start
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-- The words kept below each call to the shared WOTS routine. -/
def saved₀ (c : Input) (p r n d : Wd) : List Wd := (2 <<< 96) :: base₀ p d :: lowStack c p r n d
def saved₁ (c : Input) (p r n d : Wd) := 0x1000000000000000002000000000000000000000000 ::
  base₁ p d :: midStack c p r n d
def saved₂ (c : Input) (p r n d : Wd) := (topStack c p r n d).tail

def tree₀ (p d : Wd) := base₀ p d ||| (2 <<< 96)
def tree₁ (p d : Wd) := base₁ p d ||| (1 <<< 168) ||| (2 <<< 96)
def tree₂ (p : Wd) := tail p ||| (2 <<< 168) ||| (2 <<< 96)

variable (H : Hashes Id) (c : Input) (out : Bytes) (μ : Mem) (p r n d v : Wd) (g : ℕ)

theorem to_path₀
    (k : Run H c out 0x238a (v :: ((d >>> 40) &&& 31) :: ptr c 4564 :: tree₀ p d ::
      lowStack c p r n d) μ g) : Run H c out 0x2d69 (v :: saved₀ c p r n d) μ (g+51) := by
  have body : Body program H c 950 0x2d69 (v :: saved₀ c p r n d) μ b2d69
      (0x238a :: v :: ((d >>> 40) &&& 31) :: ptr c 4564 :: tree₀ p d :: lowStack c p r n d) μ 43 0 :=
    ⟨fetch_2d69, by change 17 + 15 ≤ 1024; decide, by block_rfl, by decide⟩
  exact .jump body rfl dest_238a (by omega) k

theorem to_layer₁
    (k : Run H c out 0x19f1 (v :: ptr c 4664 :: addr₁ p d :: 0x2de7 :: saved₁ c p r n d) μ g) :
    Run H c out 0x2d7f (v :: midStack c p r n d) μ (g+84) := by
  have body : Body program H c 950 0x2d7f (v :: midStack c p r n d) μ b2d7f
      (0x19f1 :: v :: ptr c 4664 :: addr₁ p d :: 0x2de7 :: saved₁ c p r n d) μ 76 0 :=
    ⟨fetch_2d7f, by change 14 + 26 ≤ 1024; decide, by block_rfl, by decide⟩
  exact .jump body rfl dest_19f1 (by omega) k

theorem to_path₁
    (k : Run H c out 0x238a (v :: ((d >>> 48) &&& 31) :: ptr c 5468 :: tree₁ p d ::
      midStack c p r n d) μ g) : Run H c out 0x2de7 (v :: saved₁ c p r n d) μ (g+51) := by
  have body : Body program H c 950 0x2de7 (v :: saved₁ c p r n d) μ b2de7
      (0x238a :: v :: ((d >>> 48) &&& 31) :: ptr c 5468 ::
        (base₁ p d ||| 0x1000000000000000002000000000000000000000000) :: midStack c p r n d) μ 43 0 :=
    ⟨fetch_2de7, by change 16 + 15 ≤ 1024; decide, by block_rfl, by decide⟩
  unfold tree₁ at k
  rw [BitVec.or_assoc] at k
  exact .jump body rfl dest_238a (by omega) k

theorem to_layer₂
    (k : Run H c out 0x19f1 (v :: ptr c 5568 :: addr₂ p d :: 0x2e34 :: saved₂ c p r n d) μ g) :
    Run H c out 0x2dfd (v :: topStack c p r n d) μ (g+54) := by
  have body : Body program H c 950 0x2dfd (v :: topStack c p r n d) μ b2dfd
      (0x19f1 :: v :: ptr c 5568 :: addr₂ p d :: 0x2e34 :: saved₂ c p r n d) μ 46 0 :=
    ⟨fetch_2dfd, by change 13 + 16 ≤ 1024; decide, by block_rfl, by decide⟩
  exact .jump body rfl dest_19f1 (by omega) k

theorem to_path₂
    (k : Run H c out 0x24e8 (v :: ((d >>> 53) &&& 0xfffff) :: ptr c 6372 :: tree₂ p ::
      finalStack p r n) μ g) : Run H c out 0x2e34 (v :: saved₂ c p r n d) μ (g+39) := by
  have body : Body program H c 950 0x2e34 (v :: saved₂ c p r n d) μ b2e34
      (0x24e8 :: v :: ((d >>> 53) &&& 0xfffff) :: ptr c 6372 ::
        (tail p ||| 0x2000000000000000002000000000000000000000000) :: finalStack p r n) μ 31 0 :=
    ⟨fetch_2e34, by change 12 + 11 ≤ 1024; decide, by block_rfl, by decide⟩
  unfold tree₂ at k
  rw [BitVec.or_assoc] at k
  exact .jump body rfl dest_24e8 (by omega) k

end leanSphincs.Evm
