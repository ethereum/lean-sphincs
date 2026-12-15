module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes
public import Proof.Evm.LinkRun

@[expose] public section

/-! The forty WOTS+ chain calls of the verifier, `0x1aa0` to `0x2375`: each block stores the
previous chain end after the header at 96, writes the chain index at byte 37, loads the chain start
from the signature and calls the chain code at `0x375`; `0x2375` hashes the 40 chain ends. -/

namespace leanSphincs.Evm
open Spec

namespace ChainsRun

set_option maxRecDepth 8192

/-- The contract of the chain code at `0x375`. -/
def LinkSpec (H : Hashes Id) (c : Input) (out : Bytes) : Prop :=
  ∀ (μ : Mem) (d v ret : Wd) (xs : List Wd) (g : ℕ), xs.length ≤ 100 → Dest program ret.toNat →
    (∀ ν : Mem, ν 0 37 = μ 0 37 → ν 0 10 = μ 0 10 → (∀ n, ν 96 n = μ 96 n) →
      Run H c out ret.toNat (links H (μ 0 41) v (d >>> 252).toNat :: xs) ν g) →
    Run H c out 0x375 (d :: v :: ret :: xs) μ (g + linkCost (d >>> 252).toNat)

/-- The end of chain `j`. -/
def chainOut (H : Hashes Id) (sig : Bytes) (p a d : Wd) (off j : ℕ) : Wd :=
  links H ((header p a).take 37 ++ [UInt8.ofNat j, 0, 0, 0]) (load sig (off+4+20*j)) (nibble d j)

/-- Memory after `j` chains: the chain header prefix, the seed copies and the ends so far. -/
def Inv (H : Hashes Id) (sig : Bytes) (p a d : Wd) (off j : ℕ) (ν : Mem) : Prop :=
  ν 0 37 = (header p a).take 37 ∧ ν 0 10 = (bytes p).take 10 ∧ ν 96 10 = (bytes p).take 10 ∧
    ν 96 (42+20*j) = header p (a ||| 1 <<< 96) ++
      (List.range j).flatMap fun i => high (chainOut H sig p a d off i)

theorem write_frame (m : Mem) (a size : ℕ) (data : Bytes) (i n : ℕ) (h : i+n ≤ a ∨ a+size ≤ i) :
    write m a size data i n = m i n := by
  have h₁ : (decide (i+n ≤ a) || decide (a+size ≤ i)) = true := by simpa using h
  simp only [write, h₁, ↓reduceIte]

theorem write_tail (m : Mem) (a size : ℕ) (data : Bytes) (i n k : ℕ) (hi : i < a)
    (hn : i+n = a+k) (hk : 0 < k) (hks : k ≤ size) :
    write m a size data i n = m i (a-i) ++ data.take k := by
  have h₁ : (decide (i+n ≤ a) || decide (a+size ≤ i)) = false := by simp; omega
  have h₂ : max i a = a := Nat.max_eq_right hi.le
  have h₃ : min (i+n) (a+size) = a+k := by omega
  simp only [write, h₁, Bool.false_eq_true, ↓reduceIte, h₂, h₃, hi, Nat.sub_self,
    List.drop_zero, Nat.add_sub_cancel_left, show ¬ a+k < i+n by omega, List.append_nil]

theorem take_tag (n : ℕ) (hn : n < 256) :
    (bytes (BitVec.ofNat 256 (n * 2^248))).take 4 = [UInt8.ofNat n, 0, 0, 0] := by
  have h := bytes_slice (BitVec.ofNat 256 (n * 2^248)) 0 4 (by norm_num)
  rw [List.drop_zero] at h
  have hlt : n * 2^248 < 2^256 := by
    rw [show (2:ℕ)^256 = 256 * 2^248 by norm_num]
    exact Nat.mul_lt_mul_of_pos_right hn (by positivity)
  have hdiv : n * 2^248 / 256^(32-0-4) = n * 2^24 := by
    rw [show (256:ℕ)^(32-0-4) = 2^224 by norm_num, show (2:ℕ)^248 = 2^24 * 2^224 by norm_num,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hdiv]
  simp only [be, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.cons_append]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', UInt8.toNat_zero]
    omega

theorem toNat_ptr_add (c : Input) (off n m : ℕ) (h : off + n + m ≤ 6772) :
    (ptr c off + BitVec.ofNat 256 (n + m)).toNat = sigBase c + (off + n + m) := by
  have hs := sigBase_lt c
  have hb : (2:ℕ)^65 + 7000 < 2^256 := by norm_num
  rw [BitVec.toNat_add, ptr_nat c off (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n + m < 2^256), Nat.mod_eq_of_lt (by omega)]
  omega

theorem toNat_lit (n : ℕ) (h : n < 2^256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem dest_link : Dest program (0x375 : Wd).toNat := by
  rw [show (0x375 : Wd).toNat = 0x375 by norm_num]
  exact dest_375

/-- Block `0x1aa0`: clear the chain index and call chain 0. -/
theorem first (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50) (μ : Mem) (h37 : μ 0 37 = (header p a).take 37)
    (h10 : μ 0 10 = (bytes p).take 10) (h96s : μ 96 10 = (bytes p).take 10)
    (h96 : μ 96 42 = header p (a ||| 1 <<< 96))
    (k : ∀ ν, Inv H sig p a d off 0 ν → Run H c out 0x1ab8
      (chainOut H sig p a d off 0 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G) :
    Run H c out 0x1aa0 (d :: ptr c off :: ret :: xs) μ (G+46+linkCost (nibble d 0)) := by
  rw [show nibble d 0 = (d >>> 252).toNat by simp [nibble]]
  have body : Body program H c 950 0x1aa0 (d :: ptr c off :: ret :: xs) μ b1aa0
      (0x375 :: d :: load c.data (ptr c off + BitVec.ofNat 256 (4+20*0)).toNat ::
        BitVec.ofNat 256 0x1ab8 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs)
      (store μ 37 (BitVec.ofNat 256 (0 * 2^248))) 38 69 :=
    ⟨fetch_1aa0, by simp only [List.length_cons, b1aa0, List.length_nil]; omega, by rfl, by decide⟩
  refine .jump (rest := G + linkCost (d >>> 252).toNat) body rfl dest_link (by omega) ?_
  refine hl _ _ _ _ _ G (by simp only [List.length_cons]; omega)
    (by rw [toNat_lit _ (by norm_num)]; exact dest_1ab8) fun ν e37 e10 e96 => ?_
  have hu : (store μ 37 (BitVec.ofNat 256 (0 * 2^248))) 0 41 =
      (header p a).take 37 ++ [UInt8.ofNat 0, 0, 0, 0] := by
    rw [store, write_tail _ _ _ _ 0 41 4 (by omega) (by omega) (by omega) (by omega),
      take_tag 0 (by omega), Nat.sub_zero, h37]
  rw [hu, toNat_ptr_add c off _ _ (by omega), hc.loadAt _ (by omega), toNat_lit _ (by norm_num)]
  have hk := k ν ⟨?_, ?_, ?_, ?_⟩
  · rwa [chainOut, nibble, Nat.mul_zero, BitVec.shiftLeft_zero] at hk
  · rw [e37, store, write_frame _ _ _ _ 0 37 (by omega), h37]
  · rw [e10, store, write_frame _ _ _ _ 0 10 (by omega), h10]
  · rw [e96, store, write_frame _ _ _ _ 96 10 (by omega), h96s]
  · rw [e96, store, write_frame _ _ _ _ 96 _ (by omega), h96]
    simp

/-- A block storing the end of chain `j` and calling chain `j+1`. -/
theorem mid (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d : Wd) (off j pc G fee top next : ℕ) (b : Block) (S T : List Wd) (retw : Wd)
    (hc : Calldata c sig) (ho : off+816 ≤ 6772) (hj : j+1 ≤ 39) (hT : T.length ≤ 100)
    (hn : retw.toNat = next) (hret : Dest program next)
    (body : ∀ (ν : Mem) (w : Wd), Body program H c 950 pc (w :: S) ν b
      (0x375 :: d <<< (4*(j+1)) :: load c.data (ptr c off + BitVec.ofNat 256 (4+20*(j+1))).toNat ::
        retw :: T)
      (store (store ν (138+20*j) w) 37 (BitVec.ofNat 256 ((j+1) * 2^248))) fee top)
    (exit : b.exit = 86)
    (k : ∀ ν, Inv H sig p a d off (j+1) ν →
      Run H c out next (chainOut H sig p a d off (j+1) :: T) ν G)
    (ν : Mem) (hν : Inv H sig p a d off j ν) :
    Run H c out pc (chainOut H sig p a d off j :: S) ν (G+(fee+8)+linkCost (nibble d (j+1))) := by
  obtain ⟨h37, h10, h96s, h96⟩ := hν
  refine .jump (rest := G + linkCost (nibble d (j+1))) (body ν _) exit dest_link (by omega) ?_
  refine hl _ _ _ _ T G hT (hn ▸ hret) fun ν' e37 e10 e96 => ?_
  have hu : (store (store ν (138+20*j) (chainOut H sig p a d off j)) 37
      (BitVec.ofNat 256 ((j+1) * 2^248))) 0 41 =
      (header p a).take 37 ++ [UInt8.ofNat (j+1), 0, 0, 0] := by
    rw [store, write_tail _ _ _ _ 0 41 4 (by omega) (by omega) (by omega) (by omega),
      take_tag (j+1) (by omega), Nat.sub_zero, store, write_frame _ _ _ _ 0 37 (by omega), h37]
  rw [hu, toNat_ptr_add c off _ _ (by omega), hc.loadAt _ (by omega), hn]
  refine k ν' ⟨?_, ?_, ?_, ?_⟩
  · rw [e37, store, write_frame _ _ _ _ 0 37 (by omega), store,
      write_frame _ _ _ _ 0 37 (by omega), h37]
  · rw [e10, store, write_frame _ _ _ _ 0 10 (by omega), store,
      write_frame _ _ _ _ 0 10 (by omega), h10]
  · rw [e96, store, write_frame _ _ _ _ 96 10 (by omega), store,
      write_frame _ _ _ _ 96 10 (by omega), h96s]
  · rw [e96, store, write_frame _ _ _ _ 96 _ (by omega), store,
      write_tail _ _ _ _ 96 _ 20 (by omega) (by omega) (by omega) (by omega),
      show 138 + 20*j - 96 = 42 + 20*j by omega, h96, List.range_succ, List.flatMap_append,
      List.append_assoc]
    simp [high]

/-- Block `0x2375`: store the last end and hash the 40 ends after the header. -/
theorem final (H : Hashes Id) (c : Input) (out : Bytes) (sig : Bytes) (p a d ret : Wd)
    (xs : List Wd) (off g : ℕ) (hxs : xs.length ≤ 50) (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, Seed ν p → Run H c out ret.toNat (chains H sig p a d off :: xs) ν g)
    (ν : Mem) (hν : Inv H sig p a d off 39 ν) :
    Run H c out 0x2375 (chainOut H sig p a d off 39 :: ret :: xs) ν (g+216) := by
  obtain ⟨-, h10, h96s, h96⟩ := hν
  have body : Body program H c 950 0x2375 (chainOut H sig p a d off 39 :: ret :: xs) ν b2375
      (ret :: hash H ((store ν 918 (chainOut H sig p a d off 39)) 96 842) :: xs)
      (store ν 918 (chainOut H sig p a d off 39)) 208 950 :=
    ⟨fetch_2375, by simp only [List.length_cons, b2375, List.length_nil]; omega, by rfl, by decide⟩
  refine .jump (rest := g) body rfl hd (by omega) ?_
  have hm : (store ν 918 (chainOut H sig p a d off 39)) 96 842 = header p (a ||| 1 <<< 96) ++
      (List.range 40).flatMap fun i => high (chainOut H sig p a d off i) := by
    rw [store, write_tail _ _ _ _ 96 842 20 (by omega) (by omega) (by omega) (by omega),
      show 918 - 96 = 42 + 20*39 from rfl, h96,
      show List.range 40 = List.range 39 ++ [39] from @List.range_succ 39, List.flatMap_append,
      List.append_assoc]
    simp [high]
  rw [hm]
  refine k _ ⟨?_, ?_⟩
  · rw [store, write_frame _ _ _ _ 0 10 (by omega), h10]
  · rw [store, write_frame _ _ _ _ 96 10 (by omega), h96s]

theorem run_1ab8 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 1 ν →
      Run H c out 0x1af0 (chainOut H sig p a d off 1 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 0 ν) :
    Run H c out 0x1ab8 (chainOut H sig p a d off 0 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 1)) :=
  mid H c out hl sig p a d off 0 0x1ab8 G 43 170 0x1af0 b1ab8 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1af0) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1af0
    (fun ν w => ⟨fetch_1ab8, by simp only [List.length_cons, b1ab8, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1af0 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 2 ν →
      Run H c out 0x1b28 (chainOut H sig p a d off 2 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 1 ν) :
    Run H c out 0x1af0 (chainOut H sig p a d off 1 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 2)) :=
  mid H c out hl sig p a d off 1 0x1af0 G 43 190 0x1b28 b1af0 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1b28) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1b28
    (fun ν w => ⟨fetch_1af0, by simp only [List.length_cons, b1af0, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1b28 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 3 ν →
      Run H c out 0x1b60 (chainOut H sig p a d off 3 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 2 ν) :
    Run H c out 0x1b28 (chainOut H sig p a d off 2 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 3)) :=
  mid H c out hl sig p a d off 2 0x1b28 G 43 210 0x1b60 b1b28 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1b60) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1b60
    (fun ν w => ⟨fetch_1b28, by simp only [List.length_cons, b1b28, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1b60 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 4 ν →
      Run H c out 0x1b98 (chainOut H sig p a d off 4 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 3 ν) :
    Run H c out 0x1b60 (chainOut H sig p a d off 3 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 4)) :=
  mid H c out hl sig p a d off 3 0x1b60 G 43 230 0x1b98 b1b60 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1b98) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1b98
    (fun ν w => ⟨fetch_1b60, by simp only [List.length_cons, b1b60, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1b98 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 5 ν →
      Run H c out 0x1bd0 (chainOut H sig p a d off 5 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 4 ν) :
    Run H c out 0x1b98 (chainOut H sig p a d off 4 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 5)) :=
  mid H c out hl sig p a d off 4 0x1b98 G 43 250 0x1bd0 b1b98 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1bd0) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1bd0
    (fun ν w => ⟨fetch_1b98, by simp only [List.length_cons, b1b98, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1bd0 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 6 ν →
      Run H c out 0x1c08 (chainOut H sig p a d off 6 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 5 ν) :
    Run H c out 0x1bd0 (chainOut H sig p a d off 5 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 6)) :=
  mid H c out hl sig p a d off 5 0x1bd0 G 43 270 0x1c08 b1bd0 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1c08) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1c08
    (fun ν w => ⟨fetch_1bd0, by simp only [List.length_cons, b1bd0, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1c08 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 7 ν →
      Run H c out 0x1c41 (chainOut H sig p a d off 7 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 6 ν) :
    Run H c out 0x1c08 (chainOut H sig p a d off 6 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 7)) :=
  mid H c out hl sig p a d off 6 0x1c08 G 43 290 0x1c41 b1c08 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1c41) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1c41
    (fun ν w => ⟨fetch_1c08, by simp only [List.length_cons, b1c08, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1c41 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 8 ν →
      Run H c out 0x1c7a (chainOut H sig p a d off 8 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 7 ν) :
    Run H c out 0x1c41 (chainOut H sig p a d off 7 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 8)) :=
  mid H c out hl sig p a d off 7 0x1c41 G 43 310 0x1c7a b1c41 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1c7a) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1c7a
    (fun ν w => ⟨fetch_1c41, by simp only [List.length_cons, b1c41, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1c7a (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 9 ν →
      Run H c out 0x1cb3 (chainOut H sig p a d off 9 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 8 ν) :
    Run H c out 0x1c7a (chainOut H sig p a d off 8 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 9)) :=
  mid H c out hl sig p a d off 8 0x1c7a G 43 330 0x1cb3 b1c7a (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1cb3) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1cb3
    (fun ν w => ⟨fetch_1c7a, by simp only [List.length_cons, b1c7a, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1cb3 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 10 ν →
      Run H c out 0x1cec (chainOut H sig p a d off 10 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 9 ν) :
    Run H c out 0x1cb3 (chainOut H sig p a d off 9 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 10)) :=
  mid H c out hl sig p a d off 9 0x1cb3 G 43 350 0x1cec b1cb3 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1cec) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1cec
    (fun ν w => ⟨fetch_1cb3, by simp only [List.length_cons, b1cb3, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1cec (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 11 ν →
      Run H c out 0x1d25 (chainOut H sig p a d off 11 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 10 ν) :
    Run H c out 0x1cec (chainOut H sig p a d off 10 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 11)) :=
  mid H c out hl sig p a d off 10 0x1cec G 43 370 0x1d25 b1cec (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1d25) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1d25
    (fun ν w => ⟨fetch_1cec, by simp only [List.length_cons, b1cec, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1d25 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 12 ν →
      Run H c out 0x1d5e (chainOut H sig p a d off 12 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 11 ν) :
    Run H c out 0x1d25 (chainOut H sig p a d off 11 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 12)) :=
  mid H c out hl sig p a d off 11 0x1d25 G 43 390 0x1d5e b1d25 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1d5e) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1d5e
    (fun ν w => ⟨fetch_1d25, by simp only [List.length_cons, b1d25, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1d5e (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 13 ν →
      Run H c out 0x1d98 (chainOut H sig p a d off 13 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 12 ν) :
    Run H c out 0x1d5e (chainOut H sig p a d off 12 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 13)) :=
  mid H c out hl sig p a d off 12 0x1d5e G 43 410 0x1d98 b1d5e (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1d98) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1d98
    (fun ν w => ⟨fetch_1d5e, by simp only [List.length_cons, b1d5e, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1d98 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 14 ν →
      Run H c out 0x1dd2 (chainOut H sig p a d off 14 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 13 ν) :
    Run H c out 0x1d98 (chainOut H sig p a d off 13 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 14)) :=
  mid H c out hl sig p a d off 13 0x1d98 G 43 430 0x1dd2 b1d98 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1dd2) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1dd2
    (fun ν w => ⟨fetch_1d98, by simp only [List.length_cons, b1d98, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1dd2 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 15 ν →
      Run H c out 0x1e0c (chainOut H sig p a d off 15 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 14 ν) :
    Run H c out 0x1dd2 (chainOut H sig p a d off 14 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 15)) :=
  mid H c out hl sig p a d off 14 0x1dd2 G 43 450 0x1e0c b1dd2 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1e0c) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1e0c
    (fun ν w => ⟨fetch_1dd2, by simp only [List.length_cons, b1dd2, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1e0c (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 16 ν →
      Run H c out 0x1e46 (chainOut H sig p a d off 16 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 15 ν) :
    Run H c out 0x1e0c (chainOut H sig p a d off 15 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 16)) :=
  mid H c out hl sig p a d off 15 0x1e0c G 43 470 0x1e46 b1e0c (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1e46) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1e46
    (fun ν w => ⟨fetch_1e0c, by simp only [List.length_cons, b1e0c, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1e46 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 17 ν →
      Run H c out 0x1e80 (chainOut H sig p a d off 17 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 16 ν) :
    Run H c out 0x1e46 (chainOut H sig p a d off 16 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 17)) :=
  mid H c out hl sig p a d off 16 0x1e46 G 43 490 0x1e80 b1e46 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1e80) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1e80
    (fun ν w => ⟨fetch_1e46, by simp only [List.length_cons, b1e46, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1e80 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 18 ν →
      Run H c out 0x1eba (chainOut H sig p a d off 18 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 17 ν) :
    Run H c out 0x1e80 (chainOut H sig p a d off 17 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 18)) :=
  mid H c out hl sig p a d off 17 0x1e80 G 43 510 0x1eba b1e80 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1eba) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1eba
    (fun ν w => ⟨fetch_1e80, by simp only [List.length_cons, b1e80, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1eba (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 19 ν →
      Run H c out 0x1ef4 (chainOut H sig p a d off 19 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 18 ν) :
    Run H c out 0x1eba (chainOut H sig p a d off 18 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 19)) :=
  mid H c out hl sig p a d off 18 0x1eba G 43 530 0x1ef4 b1eba (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1ef4) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1ef4
    (fun ν w => ⟨fetch_1eba, by simp only [List.length_cons, b1eba, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1ef4 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 20 ν →
      Run H c out 0x1f2e (chainOut H sig p a d off 20 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 19 ν) :
    Run H c out 0x1ef4 (chainOut H sig p a d off 19 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 20)) :=
  mid H c out hl sig p a d off 19 0x1ef4 G 43 550 0x1f2e b1ef4 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1f2e) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1f2e
    (fun ν w => ⟨fetch_1ef4, by simp only [List.length_cons, b1ef4, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1f2e (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 21 ν →
      Run H c out 0x1f68 (chainOut H sig p a d off 21 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 20 ν) :
    Run H c out 0x1f2e (chainOut H sig p a d off 20 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 21)) :=
  mid H c out hl sig p a d off 20 0x1f2e G 43 570 0x1f68 b1f2e (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1f68) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1f68
    (fun ν w => ⟨fetch_1f2e, by simp only [List.length_cons, b1f2e, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1f68 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 22 ν →
      Run H c out 0x1fa2 (chainOut H sig p a d off 22 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 21 ν) :
    Run H c out 0x1f68 (chainOut H sig p a d off 21 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 22)) :=
  mid H c out hl sig p a d off 21 0x1f68 G 43 590 0x1fa2 b1f68 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1fa2) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1fa2
    (fun ν w => ⟨fetch_1f68, by simp only [List.length_cons, b1f68, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1fa2 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 23 ν →
      Run H c out 0x1fdc (chainOut H sig p a d off 23 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 22 ν) :
    Run H c out 0x1fa2 (chainOut H sig p a d off 22 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 23)) :=
  mid H c out hl sig p a d off 22 0x1fa2 G 43 610 0x1fdc b1fa2 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x1fdc) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_1fdc
    (fun ν w => ⟨fetch_1fa2, by simp only [List.length_cons, b1fa2, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_1fdc (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 24 ν →
      Run H c out 0x2016 (chainOut H sig p a d off 24 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 23 ν) :
    Run H c out 0x1fdc (chainOut H sig p a d off 23 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 24)) :=
  mid H c out hl sig p a d off 23 0x1fdc G 43 630 0x2016 b1fdc (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2016) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2016
    (fun ν w => ⟨fetch_1fdc, by simp only [List.length_cons, b1fdc, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2016 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 25 ν →
      Run H c out 0x2050 (chainOut H sig p a d off 25 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 24 ν) :
    Run H c out 0x2016 (chainOut H sig p a d off 24 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 25)) :=
  mid H c out hl sig p a d off 24 0x2016 G 43 650 0x2050 b2016 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2050) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2050
    (fun ν w => ⟨fetch_2016, by simp only [List.length_cons, b2016, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2050 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 26 ν →
      Run H c out 0x208a (chainOut H sig p a d off 26 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 25 ν) :
    Run H c out 0x2050 (chainOut H sig p a d off 25 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 26)) :=
  mid H c out hl sig p a d off 25 0x2050 G 43 670 0x208a b2050 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x208a) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_208a
    (fun ν w => ⟨fetch_2050, by simp only [List.length_cons, b2050, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_208a (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 27 ν →
      Run H c out 0x20c4 (chainOut H sig p a d off 27 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 26 ν) :
    Run H c out 0x208a (chainOut H sig p a d off 26 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 27)) :=
  mid H c out hl sig p a d off 26 0x208a G 43 690 0x20c4 b208a (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x20c4) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_20c4
    (fun ν w => ⟨fetch_208a, by simp only [List.length_cons, b208a, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_20c4 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 28 ν →
      Run H c out 0x20fe (chainOut H sig p a d off 28 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 27 ν) :
    Run H c out 0x20c4 (chainOut H sig p a d off 27 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 28)) :=
  mid H c out hl sig p a d off 27 0x20c4 G 43 710 0x20fe b20c4 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x20fe) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_20fe
    (fun ν w => ⟨fetch_20c4, by simp only [List.length_cons, b20c4, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_20fe (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 29 ν →
      Run H c out 0x2138 (chainOut H sig p a d off 29 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 28 ν) :
    Run H c out 0x20fe (chainOut H sig p a d off 28 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 29)) :=
  mid H c out hl sig p a d off 28 0x20fe G 43 730 0x2138 b20fe (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2138) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2138
    (fun ν w => ⟨fetch_20fe, by simp only [List.length_cons, b20fe, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2138 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 30 ν →
      Run H c out 0x2172 (chainOut H sig p a d off 30 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 29 ν) :
    Run H c out 0x2138 (chainOut H sig p a d off 29 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 30)) :=
  mid H c out hl sig p a d off 29 0x2138 G 43 750 0x2172 b2138 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2172) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2172
    (fun ν w => ⟨fetch_2138, by simp only [List.length_cons, b2138, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2172 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 31 ν →
      Run H c out 0x21ac (chainOut H sig p a d off 31 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 30 ν) :
    Run H c out 0x2172 (chainOut H sig p a d off 30 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 31)) :=
  mid H c out hl sig p a d off 30 0x2172 G 43 770 0x21ac b2172 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x21ac) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_21ac
    (fun ν w => ⟨fetch_2172, by simp only [List.length_cons, b2172, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_21ac (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 32 ν →
      Run H c out 0x21e6 (chainOut H sig p a d off 32 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 31 ν) :
    Run H c out 0x21ac (chainOut H sig p a d off 31 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 32)) :=
  mid H c out hl sig p a d off 31 0x21ac G 43 790 0x21e6 b21ac (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x21e6) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_21e6
    (fun ν w => ⟨fetch_21ac, by simp only [List.length_cons, b21ac, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_21e6 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 33 ν →
      Run H c out 0x2220 (chainOut H sig p a d off 33 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 32 ν) :
    Run H c out 0x21e6 (chainOut H sig p a d off 32 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 33)) :=
  mid H c out hl sig p a d off 32 0x21e6 G 43 810 0x2220 b21e6 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2220) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2220
    (fun ν w => ⟨fetch_21e6, by simp only [List.length_cons, b21e6, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2220 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 34 ν →
      Run H c out 0x225a (chainOut H sig p a d off 34 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 33 ν) :
    Run H c out 0x2220 (chainOut H sig p a d off 33 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 34)) :=
  mid H c out hl sig p a d off 33 0x2220 G 43 830 0x225a b2220 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x225a) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_225a
    (fun ν w => ⟨fetch_2220, by simp only [List.length_cons, b2220, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_225a (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 35 ν →
      Run H c out 0x2294 (chainOut H sig p a d off 35 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 34 ν) :
    Run H c out 0x225a (chainOut H sig p a d off 34 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 35)) :=
  mid H c out hl sig p a d off 34 0x225a G 43 850 0x2294 b225a (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2294) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2294
    (fun ν w => ⟨fetch_225a, by simp only [List.length_cons, b225a, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2294 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 36 ν →
      Run H c out 0x22ce (chainOut H sig p a d off 36 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 35 ν) :
    Run H c out 0x2294 (chainOut H sig p a d off 35 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 36)) :=
  mid H c out hl sig p a d off 35 0x2294 G 43 870 0x22ce b2294 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x22ce) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_22ce
    (fun ν w => ⟨fetch_2294, by simp only [List.length_cons, b2294, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_22ce (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 37 ν →
      Run H c out 0x2308 (chainOut H sig p a d off 37 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 36 ν) :
    Run H c out 0x22ce (chainOut H sig p a d off 36 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 37)) :=
  mid H c out hl sig p a d off 36 0x22ce G 43 890 0x2308 b22ce (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2308) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2308
    (fun ν w => ⟨fetch_22ce, by simp only [List.length_cons, b22ce, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2308 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 38 ν →
      Run H c out 0x2342 (chainOut H sig p a d off 38 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 37 ν) :
    Run H c out 0x2308 (chainOut H sig p a d off 37 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+51+linkCost (nibble d 38)) :=
  mid H c out hl sig p a d off 37 0x2308 G 43 910 0x2342 b2308 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (BitVec.ofNat 256 0x2342) hc ho (by omega)
    (by simp only [List.length_cons]; omega) (toNat_lit _ (by norm_num)) dest_2342
    (fun ν w => ⟨fetch_2308, by simp only [List.length_cons, b2308, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

theorem run_2342 (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out) (sig : Bytes)
    (p a d ret : Wd) (xs : List Wd) (off G : ℕ) (hc : Calldata c sig) (ho : off+816 ≤ 6772)
    (hxs : xs.length ≤ 50)
    (k : ∀ ν, Inv H sig p a d off 39 ν →
      Run H c out 0x2375 (chainOut H sig p a d off 39 :: ret :: xs) ν G)
    (ν : Mem) (hν : Inv H sig p a d off 38 ν) :
    Run H c out 0x2342 (chainOut H sig p a d off 38 :: ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) ν (G+42+linkCost (nibble d 39)) :=
  mid H c out hl sig p a d off 38 0x2342 G 34 930 0x2375 b2342 (ptr c off :: 0x310 :: d :: 0x2375 :: ret :: xs) (ret :: xs) 0x2375 hc ho (by omega)
    (by simp only [List.length_cons]; omega) (by norm_num) dest_2375
    (fun ν w => ⟨fetch_2342, by simp only [List.length_cons, b2342, List.length_nil]; omega,
      by rfl, by decide⟩) rfl k ν hν

end ChainsRun

open ChainsRun in
/-- The forty chain calls, `0x1aa0` to `0x2375`, against a contract `hl` for the chain code. -/
theorem chains_run_of (H : Hashes Id) (c : Input) (out : Bytes) (hl : LinkSpec H c out)
    (sig : Bytes) (μ : Mem) (p a d ret : Wd) (xs : List Wd) (off g : ℕ) (hc : Calldata c sig)
    (hμ : Seed μ p) (h37 : μ 0 37 = (header p a).take 37)
    (h96 : μ 96 42 = header p (a ||| (1 <<< 96))) (ho : off+816 ≤ 6772) (hxs : xs.length ≤ 50)
    (hd : Dest program ret.toNat) (hit : packed d = 375)
    (k : ∀ ν : Mem, Seed ν p → Run H c out ret.toNat (chains H sig p a d off :: xs) ν g) :
    Run H c out 0x1aa0 (d :: ptr c off :: ret :: xs) μ (g+20497) := by
  have r39 := final H c out sig p a d ret xs off g hxs hd k
  have r38 := run_2342 H c out hl sig p a d ret xs off _ hc ho hxs r39
  have r37 := run_2308 H c out hl sig p a d ret xs off _ hc ho hxs r38
  have r36 := run_22ce H c out hl sig p a d ret xs off _ hc ho hxs r37
  have r35 := run_2294 H c out hl sig p a d ret xs off _ hc ho hxs r36
  have r34 := run_225a H c out hl sig p a d ret xs off _ hc ho hxs r35
  have r33 := run_2220 H c out hl sig p a d ret xs off _ hc ho hxs r34
  have r32 := run_21e6 H c out hl sig p a d ret xs off _ hc ho hxs r33
  have r31 := run_21ac H c out hl sig p a d ret xs off _ hc ho hxs r32
  have r30 := run_2172 H c out hl sig p a d ret xs off _ hc ho hxs r31
  have r29 := run_2138 H c out hl sig p a d ret xs off _ hc ho hxs r30
  have r28 := run_20fe H c out hl sig p a d ret xs off _ hc ho hxs r29
  have r27 := run_20c4 H c out hl sig p a d ret xs off _ hc ho hxs r28
  have r26 := run_208a H c out hl sig p a d ret xs off _ hc ho hxs r27
  have r25 := run_2050 H c out hl sig p a d ret xs off _ hc ho hxs r26
  have r24 := run_2016 H c out hl sig p a d ret xs off _ hc ho hxs r25
  have r23 := run_1fdc H c out hl sig p a d ret xs off _ hc ho hxs r24
  have r22 := run_1fa2 H c out hl sig p a d ret xs off _ hc ho hxs r23
  have r21 := run_1f68 H c out hl sig p a d ret xs off _ hc ho hxs r22
  have r20 := run_1f2e H c out hl sig p a d ret xs off _ hc ho hxs r21
  have r19 := run_1ef4 H c out hl sig p a d ret xs off _ hc ho hxs r20
  have r18 := run_1eba H c out hl sig p a d ret xs off _ hc ho hxs r19
  have r17 := run_1e80 H c out hl sig p a d ret xs off _ hc ho hxs r18
  have r16 := run_1e46 H c out hl sig p a d ret xs off _ hc ho hxs r17
  have r15 := run_1e0c H c out hl sig p a d ret xs off _ hc ho hxs r16
  have r14 := run_1dd2 H c out hl sig p a d ret xs off _ hc ho hxs r15
  have r13 := run_1d98 H c out hl sig p a d ret xs off _ hc ho hxs r14
  have r12 := run_1d5e H c out hl sig p a d ret xs off _ hc ho hxs r13
  have r11 := run_1d25 H c out hl sig p a d ret xs off _ hc ho hxs r12
  have r10 := run_1cec H c out hl sig p a d ret xs off _ hc ho hxs r11
  have r9 := run_1cb3 H c out hl sig p a d ret xs off _ hc ho hxs r10
  have r8 := run_1c7a H c out hl sig p a d ret xs off _ hc ho hxs r9
  have r7 := run_1c41 H c out hl sig p a d ret xs off _ hc ho hxs r8
  have r6 := run_1c08 H c out hl sig p a d ret xs off _ hc ho hxs r7
  have r5 := run_1bd0 H c out hl sig p a d ret xs off _ hc ho hxs r6
  have r4 := run_1b98 H c out hl sig p a d ret xs off _ hc ho hxs r5
  have r3 := run_1b60 H c out hl sig p a d ret xs off _ hc ho hxs r4
  have r2 := run_1b28 H c out hl sig p a d ret xs off _ hc ho hxs r3
  have r1 := run_1af0 H c out hl sig p a d ret xs off _ hc ho hxs r2
  have r0 := run_1ab8 H c out hl sig p a d ret xs off _ hc ho hxs r1
  refine (first H c out hl sig p a d ret xs off _ hc ho hxs μ h37 hμ.1 hμ.2 h96 r0).more ?_
  have hs := linkCost_sum d hit
  rw [show List.range 40 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,
    26,27,28,29,30,31,32,33,34,35,36,37,38,39] from rfl] at hs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
  linarith

/-- The forty chain calls, `0x1aa0` to `0x2375`. -/
theorem chains_run (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p a d ret : Wd)
    (xs : List Wd) (off g : ℕ) (hc : Calldata c sig) (hμ : Seed μ p)
    (h37 : μ 0 37 = (header p a).take 37) (h96 : μ 96 42 = header p (a ||| (1 <<< 96)))
    (ho : off+816 ≤ 6772) (hxs : xs.length ≤ 50) (hd : Dest program ret.toNat)
    (hit : packed d = 375)
    (k : ∀ ν : Mem, Seed ν p → Run H c out ret.toNat (chains H sig p a d off :: xs) ν g) :
    Run H c out 0x1aa0 (d :: ptr c off :: ret :: xs) μ (g+20497) :=
  chains_run_of H c out (link_run H c out) sig μ p a d ret xs off g hc hμ h37 h96 ho hxs hd hit k

end leanSphincs.Evm
