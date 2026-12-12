module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes
public import Proof.Evm.Reduction

@[expose] public section

/-! The ends of the deployed runtime: the rejection block `b2382`, the final comparison `b2db4`,
the signature length guard `b29d9` and the encoding checksum guard `b19f1`. -/

namespace leanSphincs.Evm
open Spec

theorem write_out (m : Mem) (a size : ℕ) (data : Bytes) (i n : ℕ) (h : i + n ≤ a ∨ a + size ≤ i) :
    write m a size data i n = m i n := by
  rw [write, ite_eq_left (by simpa using h)]

theorem wsub_eq_zero (x y : Wd) : x - y = 0 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add]; simp

theorem store_self (m : Mem) (a : ℕ) (v : Wd) : store m a v a 32 = bytes v := by
  simp [store, write, length_bytes]

theorem ptr_toNat (off : ℕ) (h : off ≤ 6732) : (ptr off).toNat = 196 + off := by
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem flag_and (A B : Prop) [Decidable A] [Decidable B] :
    flag A &&& flag B = (if (decide B && decide A) then 1 else 0 : Wd) := by
  unfold flag
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem reject_run (H : Hashes Id) (c : Input) (μ : Mem) (xs : List Wd) (hxs : xs.length ≤ 100) :
    Run H c (answer false) 0x2382 xs μ 100 := by
  have body : Body program H c 1024 0x2382 xs μ b2382 ((0 : Wd) :: (32 : Wd) :: xs)
      (store μ 0 0) 14 32 :=
    ⟨fetch_2382, by change xs.length + 6 ≤ 1024; omega, by block_rfl, by decide⟩
  exact .ret body rfl (.inr (by decide)) (by decide) (store_self μ 0 0)

theorem finish_run (H : Hashes Id) (c : Input) (μ : Mem) (v p r n : Wd) :
    Run H c (answer (finish p r n v)) 0x2db4
      [v, p, 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000, r, n] μ 100 := by
  have body : Body program H c 1024 0x2db4
      [v, p, 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000, r, n] μ b2db4
      [0, 32] (store μ 0
        (flag (v &&& 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000 = r) &&&
          flag ((p <<< 160 ||| n <<< 64) = 0))) 47 32 :=
    ⟨fetch_2db4, Nat.le_of_ble_eq_true rfl, by block_rfl, by decide⟩
  refine .ret body rfl (.inr (by decide)) (by decide) ?_
  change store μ 0 _ 0 32 = _
  rw [store_self, flag_and]
  rfl

theorem guard_run (H : Hashes Id) (c : Input) (sig : Bytes) (p r m n : Wd) (μ : Mem)
    (h : sig.length < 2^64) (g : ℕ)
    (k : sig.length = 6732 → Run H c (answer (verify H sig p r m n)) 0x29e7 [m, p, 196, r, n] μ g) :
    Run H c (answer (verify H sig p r m n)) 0x29d9
      [p, r, m, n, 196, BitVec.ofNat 256 sig.length] μ (g+200) := by
  have body : Body program H c 1024 0x29d9 [p, r, m, n, 196, BitVec.ofNat 256 sig.length] μ b29d9
      [0x2382, 0x1a4c - BitVec.ofNat 256 sig.length, m, p, 196, r, n] μ 25 0 :=
    ⟨fetch_29d9, Nat.le_of_ble_eq_true rfl, by block_rfl, by decide⟩
  refine .branch (rest := g + 100) body rfl (fun _ => dest_2382) (by omega) ?_
  have hlen : (0x1a4c - BitVec.ofNat 256 sig.length : Wd) = 0 ↔ sig.length = 6732 := by
    rw [wsub_eq_zero, eq_comm, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have henc : b29d9.encode.length = 14 := by decide +kernel
  by_cases hs : sig.length = 6732
  · rw [ite_eq_left (hlen.2 hs), henc]
    exact (k hs).more (by omega)
  · rw [ite_eq_right (mt hlen.1 hs)]
    have hv : verify H sig p r m n = false := by simp [verify, hs]
    rw [hv]
    exact (reject_run H c μ _ (Nat.le_of_ble_eq_true rfl)).more (by omega)

/-- Memory after `b19f1` stored the encoding preimage and before it hashes it. -/
def encodeMem (c : Input) (μ : Mem) (a v : Wd) (off : ℕ) : Mem :=
  write (store (store μ 10 (a ||| 0x7000000000000000000000000)) 42 v) 62 4
    (slice c.data (ptr off).toNat 4)

theorem encodeMem_hash (c : Input) (sig : Bytes) (μ : Mem) (p a v : Wd) (off : ℕ)
    (hc : Calldata c sig) (hμ : Seed μ p) (ho : off + 4 ≤ 6732) :
    encodeMem c μ a v off 0 66 = header p (a ||| (7 <<< 96)) ++ high v ++ (sig.drop off).take 4 := by
  have h7 : (0x7000000000000000000000000 : Wd) = 7 <<< 96 := by decide
  simp only [encodeMem, store, write, ptr_toNat off (by omega), hc.copyAt off 4 ho, h7]
  simp [hμ.1, header, high, length_bytes, List.take_of_length_le]

theorem encode_run (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p a v ret : Wd)
    (xs : List Wd) (off g : ℕ) (out : Bytes) (hc : Calldata c sig) (hμ : Seed μ p)
    (ho : off + 816 ≤ 6732) (hxs : xs.length ≤ 50)
    (ok : ∀ ν : Mem, Seed ν p → ν 0 37 = (header p a).take 37 →
      ν 96 42 = header p (a ||| (1 <<< 96)) → packed (encoding H sig p a v off) = 375 →
      Run H c out 0x1aa0 (encoding H sig p a v off :: ptr off :: ret :: xs) ν g)
    (bad : packed (encoding H sig p a v off) ≠ 375 → out = answer false) :
    Run H c out 0x19f1 (v :: ptr off :: a :: ret :: xs) μ (g+1000) := by
  have body : Body program H c 1024 0x19f1 (v :: ptr off :: a :: ret :: xs) μ b19f1
      (0x2382 :: (packed (hash H (encodeMem c μ a v off 0 66)) - 375) ::
        hash H (encodeMem c μ a v off 0 66) :: ptr off :: ret :: xs)
      (store (store (encodeMem c μ a v off) 106 (a ||| 0x1000000000000000000000000)) 10 a)
      206 138 :=
    ⟨fetch_19f1, by change xs.length + 4 + 53 ≤ 1024; omega, by block_rfl, by decide⟩
  rw [encodeMem_hash c sig μ p a v off hc hμ (by omega), ← encoding] at body
  refine .branch (rest := g + 100) body rfl (fun _ => dest_2382) (by omega) ?_
  have henc : b19f1.encode.length = 175 := by decide +kernel
  by_cases hs : packed (encoding H sig p a v off) = 375
  · rw [ite_eq_left ((wsub_eq_zero _ _).mpr hs), henc]
    have h1 : (0x1000000000000000000000000 : Wd) = 1 <<< 96 := by decide
    refine (ok _ ⟨?_, ?_⟩ ?_ ?_ hs).more (by omega)
    · simp (disch := omega) only [encodeMem, store, write_out]
      exact hμ.1
    · simp (disch := omega) only [encodeMem, store, write_out]
      exact hμ.2
    · simp [encodeMem, store, write, hμ.1, header, List.take_append, length_bytes]
    · rw [← h1]
      simp (disch := omega) only [encodeMem, store, write_out]
      simp [write, hμ.2, header, length_bytes]
  · rw [ite_eq_right (mt (wsub_eq_zero _ _).mp hs), bad hs]
    exact (reject_run H c _ _ (by simp only [List.length_cons]; omega)).more (by omega)

end leanSphincs.Evm
