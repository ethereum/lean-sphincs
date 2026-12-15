module

public import Proof.Evm.Frame
public import Proof.Evm.LinkCost
public import Proof.Evm.Bytes
import Proof.Evm.Reduction

@[expose] public section

/-! The chain dispatch at `0x375`: a comparison tree on the top nibble `x` of the digit word
selects one of sixteen straight-line blocks hashing steps `x … 14` of a WOTS chain. -/

namespace leanSphincs.Evm
open Spec

/-- The seven opcodes after the index push of one chain step: store the index byte at 41 and
the value at 42, then hash the 62 bytes from 0. -/
def linkTail : List Op :=
  [⟨96,41⟩, ⟨82,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨96,62⟩, ⟨95,0⟩, ⟨32,0⟩]

def linkPush (j : ℕ) : Op := if j = 0 then ⟨95,0⟩ else ⟨127, j * 2^248⟩

def linkSeg (j : ℕ) : List Op := linkPush j :: linkTail

def linkChain (x : ℕ) : List Op := (List.range' x (15-x)).flatMap linkSeg

/-- Count the KECCAK256 opcodes in the unrolled leaves selected by the
verified dispatch tree. The digit-sum check fixes the work at 225 per layer. -/
def chainHashes (d : Wd) : ℕ :=
  ((List.range 40).map fun i =>
    ((linkChain (nibble d i)).filter fun op => op.tag == 32).length).sum

theorem chainHashes_eq (d : Wd) (hit : packed d = 375) : chainHashes d = 225 := by
  have one : ∀ i : Fin 16,
      ((linkChain i.val).filter fun op => op.tag == 32).length + i.val = 15 := by decide +kernel
  have sum (l : List ℕ) :
      (l.map fun i => ((linkChain (nibble d i)).filter fun op => op.tag == 32).length).sum +
        (l.map (nibble d)).sum = 15*l.length := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      have e := one ⟨_, nibble_lt d i⟩
      dsimp only at e
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h := sum (List.range 40)
  rw [(packed_eq d).mp hit, List.length_range] at h
  unfold chainHashes
  omega

private theorem length_flatMap_linkSeg : ∀ l : List ℕ, (l.flatMap linkSeg).length = 8 * l.length
  | [] => rfl
  | j :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_linkSeg l, List.length_cons]
    change 8 + _ = _
    omega

private theorem write_off (m : Mem) (a size : ℕ) (data : Bytes) (i n : ℕ)
    (h : i + n ≤ a ∨ a + size ≤ i) : write m a size data i n = m i n := by
  unfold write
  rw [ite_eq_left (by simpa using h)]

private theorem take_one_bytes (j : ℕ) (hj : j < 256) :
    (bytes (BitVec.ofNat 256 (j * 2^248))).take 1 = [UInt8.ofNat j] := by
  have h := bytes_slice (BitVec.ofNat 256 (j * 2^248)) 0 1 (by omega)
  rw [List.drop_zero] at h
  have hlt : j * 2^248 < 2^256 := by
    calc j * 2^248 < 256 * 2^248 := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ = 2^256 := by norm_num
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show 32 - 0 - 1 = 31 from rfl,
    show (256 : ℕ)^31 = 2^248 by norm_num, Nat.mul_div_cancel _ (by positivity)]
  simp [be]

private theorem read_62 (m : Mem) (J w : Wd) :
    store (store m 41 J) 42 w 0 62 = m 0 41 ++ (bytes J).take 1 ++ high w := by
  change (m 0 41 ++ ((bytes J).drop 0).take 1 ++ []) ++ ((bytes w).drop 0).take 20 ++ [] = _
  simp [high]

private theorem push_exec (H : Hashes Id) (c : Input) (j : ℕ) (hj : j < 256) (s : State) :
    ∃ e, e + (if j = 0 then 1 else 0) = 3 ∧ step H c s (linkPush j) =
      some { s with stk := BitVec.ofNat 256 (j * 2^248) :: s.stk, cost := s.cost + e } := by
  by_cases h : j = 0
  · subst h
    exact ⟨2, rfl, rfl⟩
  · refine ⟨3, by simp [h], ?_⟩
    have hlt : j * 2^248 < 256^32 := by
      calc j * 2^248 < 256 * 2^248 := Nat.mul_lt_mul_of_pos_right hj (by positivity)
        _ = 256^32 := by norm_num
    have e : step H c s ⟨127, j * 2^248⟩ =
        some { s with stk := BitVec.ofNat 256 ((j * 2^248) % 256^32) :: s.stk,
                      cost := s.cost + 3 } := rfl
    rw [linkPush, ite_eq_right h, e, Nat.mod_eq_of_lt hlt]

private theorem tail_exec (H : Hashes Id) (c : Input) (J w : Wd) (rest : List Wd) (m : Mem)
    (cost top : ℕ) :
    linkTail.foldlM (step H c) ⟨J :: w :: rest, m, cost, top⟩ =
      some ⟨hash H (store (store m 41 J) 42 w 0 62) :: rest, store (store m 41 J) 42 w,
        cost + 3 + 3 + 3 + 3 + 3 + 2 + 30 + 6 * words 62,
        max (max (max top (41+32)) (42+32)) (0+62)⟩ := by
  block_rfl

/-- The hash steps of a chain on symbolic data: the value is folded with the 41 bytes at 0,
which stay put, as does everything from 96. Each step costs 62, except that a leading
step 0 pushes its index with `PUSH0`. -/
private theorem chain_exec (H : Hashes Id) (c : Input) :
    ∀ (l : List ℕ), (∀ j ∈ l, j < 256) → ∀ (w : Wd) (rest : List Wd) (m : Mem) (cost top : ℕ),
      ∃ m' cost' top', (l.flatMap linkSeg).foldlM (step H c) ⟨w :: rest, m, cost, top⟩ =
        some ⟨l.foldl (fun w j => hash H (m 0 41 ++ [UInt8.ofNat j] ++ high w)) w :: rest,
          m', cost', top'⟩ ∧ (∀ n, n ≤ 41 → m' 0 n = m 0 n) ∧ (∀ n, m' 96 n = m 96 n) ∧
        cost' + (if l.head? = some 0 then 1 else 0) ≤ cost + 62 * l.length ∧
        top' ≤ max top 74
  | [], _, w, rest, m, cost, top =>
    ⟨m, cost, top, rfl, fun _ _ => rfl, fun _ => rfl, by simp, by omega⟩
  | j :: l, hl, w, rest, m, cost, top => by
    have hj := hl j List.mem_cons_self
    obtain ⟨e, he, hpush⟩ := push_exec H c j hj ⟨w :: rest, m, cost, top⟩
    obtain ⟨m', cost', top', hex, h41, h96, hc, ht⟩ :=
      chain_exec H c l (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        (hash H (store (store m 41 (BitVec.ofNat 256 (j * 2^248))) 42 w 0 62)) rest
        (store (store m 41 (BitVec.ofNat 256 (j * 2^248))) 42 w)
        (cost + e + 3 + 3 + 3 + 3 + 3 + 2 + 30 + 6 * words 62)
        (max (max (max top (41+32)) (42+32)) (0+62))
    have f41 : ∀ n, n ≤ 41 →
        store (store m 41 (BitVec.ofNat 256 (j * 2^248))) 42 w 0 n = m 0 n := fun n hn => by
      unfold store
      rw [write_off _ _ _ _ _ _ (by omega), write_off _ _ _ _ _ _ (by omega)]
    have f96 : ∀ n, store (store m 41 (BitVec.ofNat 256 (j * 2^248))) 42 w 96 n = m 96 n :=
      fun n => by
        unfold store
        rw [write_off _ _ _ _ _ _ (by omega), write_off _ _ _ _ _ _ (by omega)]
    rw [f41 41 le_rfl, read_62, take_one_bytes j hj] at hex
    refine ⟨m', cost', top', ?_, fun n hn => (h41 n hn).trans (f41 n hn),
      fun n => (h96 n).trans (f96 n), ?_, ?_⟩
    · rw [List.flatMap_cons, List.foldlM_append, linkSeg, List.foldlM_cons, hpush]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [tail_exec, read_62, take_one_bytes j hj]
      simp only [Option.bind_some]
      exact hex
    · have hh : (if (j :: l).head? = some 0 then 1 else 0) = (if j = 0 then 1 else 0) := by
        simp
      rw [hh, List.length_cons]
      simp only [words] at hc
      omega
    · omega

/-- One leaf of the dispatch: after the prefix `pre`, steps `n … 14` and the return jump.
`P` is the gas the comparisons spent on the way here. -/
private theorem leaf (H : Hashes Id) (c : Input) (out : Bytes) (μ : Mem) (pc n : ℕ)
    (b : Block) (pre : List Op) (st : List Wd) (v ret : Wd) (xs : List Wd) (k0 g P : ℕ)
    (hb : program pc = some b) (hops : b.ops = pre ++ linkChain n ++ [⟨144,0⟩])
    (hexit : b.exit = 86)
    (hpre : pre.foldlM (step H c) ⟨st, μ, 0, 0⟩ = some ⟨v :: ret :: xs, μ, k0, 0⟩)
    (hpl : pre.length ≤ 1) (hst : st.length ≤ 103)
    (hP : P + k0 + 11 + 62 * (15 - n) ≤
      linkCost n + (if (List.range' n (15-n)).head? = some 0 then 1 else 0))
    (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, ν 0 37 = μ 0 37 → ν 0 10 = μ 0 10 → (∀ n, ν 96 n = μ 96 n) →
      Run H c out ret.toNat (links H (μ 0 41) v n :: xs) ν g) :
    Run H c out pc st μ (g + linkCost n - P) := by
  obtain ⟨m', cost', top', hex, h41, h96, hc, ht⟩ :=
    chain_exec H c (List.range' n (15-n)) (fun j hj => by simp at hj; omega) v (ret :: xs) μ k0 0
  have hlen : (List.range' n (15-n)).length = 15 - n := List.length_range'
  have swap : step H c ⟨(List.range' n (15-n)).foldl
      (fun w j => hash H (μ 0 41 ++ [UInt8.ofNat j] ++ high w)) v :: ret :: xs, m', cost', top'⟩
      ⟨144,0⟩ = some ⟨ret :: links H (μ 0 41) v n :: xs, m', cost' + 3, top'⟩ := rfl
  have body : Body program H c 950 pc st μ b (ret :: links H (μ 0 41) v n :: xs) m'
      (cost' + 3) top' := by
    refine ⟨hb, ?_, ?_, by omega⟩
    · rw [hops, List.length_append, List.length_append, linkChain, length_flatMap_linkSeg]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [hops, List.foldlM_append, List.foldlM_append, hpre]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [linkChain, hex]
      simp only [Option.bind_some, List.foldlM_cons, List.foldlM_nil]
      rw [swap]
      rfl
  exact .jump body hexit hd (by omega)
    (k m' (h41 37 (by omega)) (h41 10 (by omega)) h96)

private theorem toNat_lit (n : ℕ) (h : n < 2^256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem lt_iff (d : Wd) (N : ℕ) (hN : N < 16) :
    d < BitVec.ofNat 256 (N * 2^252) ↔ (d >>> 252).toNat < N := by
  have hlt : N * 2^252 < 2^256 := by
    calc N * 2^252 < 16 * 2^252 := Nat.mul_lt_mul_of_pos_right hN (by positivity)
      _ = 2^256 := by norm_num
  rw [BitVec.lt_def, toNat_lit _ hlt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).symm

/-- One comparison of the dispatch, at exact cost `fee + 10`: `d < N·2²⁵²` jumps to `dst`,
otherwise falls through. -/
private theorem cmp (H : Hashes Id) (c : Input) (out : Bytes) (μ : Mem) (d : Wd) (x : ℕ)
    (hx : (d >>> 252).toNat = x) (pc dst nxt N : ℕ) (b : Block) (st xs : List Wd)
    (fee g L P : ℕ) (hb : program pc = some b) (hbl : b.ops.length ≤ 5) (hst : st.length ≤ 103)
    (hexec : b.ops.foldlM (step H c) ⟨st, μ, 0, 0⟩ =
      some ⟨BitVec.ofNat 256 dst :: flag (d < BitVec.ofNat 256 (N * 2^252)) :: xs, μ, fee, 0⟩)
    (hexit : b.exit = 87) (hnxt : pc + b.encode.length = nxt) (hdst : dst < 2^256)
    (hD : Dest program dst) (hN : N < 16) (hL : P + fee + 10 ≤ L)
    (yes : x < N → Run H c out dst xs μ (g + L - (P + fee + 10)))
    (no : N ≤ x → Run H c out nxt xs μ (g + L - (P + fee + 10))) :
    Run H c out pc st μ (g + L - P) := by
  subst hx
  refine .branch ⟨hb, by omega, hexec, by omega⟩ hexit (fun _ => by rwa [toNat_lit _ hdst])
    (by omega : fee + 10 + (g + L - (P + fee + 10)) ≤ g + L - P) ?_
  by_cases hP : d < BitVec.ofNat 256 (N * 2^252)
  · rw [ite_eq_right (by rw [flag, ite_eq_left hP]; decide), toNat_lit _ hdst]
    exact yes ((lt_iff d N hN).1 hP)
  · rw [ite_eq_left (by rw [flag, ite_eq_right hP]), hnxt]
    exact no (Nat.le_of_not_lt fun h => hP ((lt_iff d N hN).2 h))

set_option maxRecDepth 4096 in
theorem link_run (H : Hashes Id) (c : Input) (out : Bytes) (μ : Mem) (d v ret : Wd)
    (xs : List Wd) (g : ℕ) (hxs : xs.length ≤ 100) (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, ν 0 37 = μ 0 37 → ν 0 10 = μ 0 10 → (∀ n, ν 96 n = μ 96 n) →
      Run H c out ret.toNat (links H (μ 0 41) v (d >>> 252).toNat :: xs) ν g) :
    Run H c out 0x375 (d :: v :: ret :: xs) μ (g + linkCost (d >>> 252).toNat) := by
  have hx16 : (d >>> 252).toNat < 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_lt_iff_lt_mul (by positivity)]
    exact d.isLt
  have s3 : (d :: v :: ret :: xs).length ≤ 103 := by simp only [List.length_cons]; omega
  have s2 : (v :: ret :: xs).length ≤ 103 := by simp only [List.length_cons]; omega
  generalize hx : (d >>> 252).toNat = x at k hx16 ⊢
  have hL : 1005 ≤ linkCost x + 62 * x :=
    (show ∀ i : Fin 16, 1005 ≤ linkCost i + 62 * i.val by decide +kernel) ⟨x, hx16⟩
  rw [← Nat.sub_zero (g + linkCost x)]
  -- 0x375: x < 11
  refine cmp H c out μ d x hx 0x375 0x5f4 0x39d 11 b375 (d :: v :: ret :: xs) (d :: v :: ret :: xs) 13 _ _ _ fetch_375
    (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_5f4 (by omega)
    (by omega) (fun h₀ => ?_) (fun h₀ => ?_)
  · -- 0x5f4: x < 7
    refine cmp H c out μ d x hx 0x5f4 0xaf8 0x61c 7 b5f4 (d :: v :: ret :: xs) (d :: v :: ret :: xs) 13 _ _ _ fetch_5f4
      (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_af8 (by omega)
      (by omega) (fun h₁ => ?_) (fun h₁ => ?_)
    · -- 0xaf8: x < 4
      refine cmp H c out μ d x hx 0xaf8 0x1080 0xb20 4 baf8 (d :: v :: ret :: xs) (d :: v :: ret :: xs) 13 _ _ _ fetch_af8
        (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_1080 (by omega)
        (by omega) (fun h₂ => ?_) (fun h₂ => ?_)
      · -- 0x1080: x < 2
        refine cmp H c out μ d x hx 0x1080 0x1506 0x10a8 2 b1080 (d :: v :: ret :: xs) (d :: v :: ret :: xs) 13 _ _ _
          fetch_1080 (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_1506
          (by omega) (by omega) (fun h₃ => ?_) (fun h₃ => ?_)
        · -- 0x1506: x < 1
          refine cmp H c out μ d x hx 0x1506 0x1789 0x152d 1 b1506 (d :: v :: ret :: xs) (v :: ret :: xs) 10 _ _ _
            fetch_1506 (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_1789
            (by omega) (by omega) (fun h₄ => ?_) (fun h₄ => ?_)
          · obtain rfl : x = 0 := by omega
            exact leaf H c out μ 0x1789 0 b1789 [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_1789
              (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
          · obtain rfl : x = 1 := by omega
            exact leaf H c out μ 0x152d 1 b152d [] (v :: ret :: xs) v ret xs 0 g _ fetch_152d
              (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k
        · -- 0x10a8: x < 3
          refine cmp H c out μ d x hx 0x10a8 0x12d4 0x10ce 3 b10a8 (d :: v :: ret :: xs) (v :: ret :: xs) 9 _ _ _
            fetch_10a8 (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_12d4
            (by omega) (by omega) (fun h₄ => ?_) (fun h₄ => ?_)
          · obtain rfl : x = 2 := by omega
            exact leaf H c out μ 0x12d4 2 b12d4 [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_12d4
              (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
          · obtain rfl : x = 3 := by omega
            exact leaf H c out μ 0x10ce 3 b10ce [] (v :: ret :: xs) v ret xs 0 g _ fetch_10ce
              (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k
      · -- 0xb20: x < 6
        refine cmp H c out μ d x hx 0xb20 0xccd 0xb47 6 bb20 (d :: v :: ret :: xs) (d :: v :: ret :: xs) 12 _ _ _
          fetch_b20 (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_ccd
          (by omega) (by omega) (fun h₃ => ?_) (fun h₃ => ?_)
        · -- 0xccd: x < 5
          refine cmp H c out μ d x hx 0xccd 0xea4 0xcf4 5 bccd (d :: v :: ret :: xs) (v :: ret :: xs) 10 _ _ _
            fetch_ccd (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_ea4
            (by omega) (by omega) (fun h₄ => ?_) (fun h₄ => ?_)
          · obtain rfl : x = 4 := by omega
            exact leaf H c out μ 0xea4 4 bea4 [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_ea4
              (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
          · obtain rfl : x = 5 := by omega
            exact leaf H c out μ 0xcf4 5 bcf4 [] (v :: ret :: xs) v ret xs 0 g _ fetch_cf4
              (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k
        · obtain rfl : x = 6 := by omega
          exact leaf H c out μ 0xb47 6 bb47 [⟨80,0⟩] (d :: v :: ret :: xs) v ret xs 2 g _ fetch_b47
            (by block_rfl) rfl (by block_rfl) (by decide) s3 (by decide) hd k
    · -- 0x61c: x < 9
      refine cmp H c out μ d x hx 0x61c 0x847 0x643 9 b61c (d :: v :: ret :: xs) (d :: v :: ret :: xs) 12 _ _ _ fetch_61c
        (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_847 (by omega)
        (by omega) (fun h₂ => ?_) (fun h₂ => ?_)
      · -- 0x847: x < 8
        refine cmp H c out μ d x hx 0x847 0x99d 0x86e 8 b847 (d :: v :: ret :: xs) (v :: ret :: xs) 10 _ _ _
          fetch_847 (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_99d
          (by omega) (by omega) (fun h₃ => ?_) (fun h₃ => ?_)
        · obtain rfl : x = 7 := by omega
          exact leaf H c out μ 0x99d 7 b99d [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_99d
            (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
        · obtain rfl : x = 8 := by omega
          exact leaf H c out μ 0x86e 8 b86e [] (v :: ret :: xs) v ret xs 0 g _ fetch_86e
            (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k
      · -- 0x643: x < 10
        refine cmp H c out μ d x hx 0x643 0x742 0x669 10 b643 (d :: v :: ret :: xs) (v :: ret :: xs) 9 _ _ _
          fetch_643 (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_742
          (by omega) (by omega) (fun h₃ => ?_) (fun h₃ => ?_)
        · obtain rfl : x = 9 := by omega
          exact leaf H c out μ 0x742 9 b742 [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_742
            (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
        · obtain rfl : x = 10 := by omega
          exact leaf H c out μ 0x669 10 b669 [] (v :: ret :: xs) v ret xs 0 g _ fetch_669
            (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k
  · -- 0x39d: x < 14
    refine cmp H c out μ d x hx 0x39d 0x41a 0x3c4 14 b39d (d :: v :: ret :: xs) (d :: v :: ret :: xs) 12 _ _ _ fetch_39d
      (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_41a (by omega)
      (by omega) (fun h₁ => ?_) (fun h₁ => ?_)
    · -- 0x41a: x < 13
      refine cmp H c out μ d x hx 0x41a 0x49b 0x442 13 b41a (d :: v :: ret :: xs) (d :: v :: ret :: xs) 13 _ _ _ fetch_41a
        (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_49b (by omega)
        (by omega) (fun h₂ => ?_) (fun h₂ => ?_)
      · -- 0x49b: x < 12
        refine cmp H c out μ d x hx 0x49b 0x545 0x4c2 12 b49b (d :: v :: ret :: xs) (v :: ret :: xs) 10 _ _ _
          fetch_49b (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_545
          (by omega) (by omega) (fun h₃ => ?_) (fun h₃ => ?_)
        · obtain rfl : x = 11 := by omega
          exact leaf H c out μ 0x545 11 b545 [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_545
            (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
        · obtain rfl : x = 12 := by omega
          exact leaf H c out μ 0x4c2 12 b4c2 [] (v :: ret :: xs) v ret xs 0 g _ fetch_4c2
            (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k
      · obtain rfl : x = 13 := by omega
        exact leaf H c out μ 0x442 13 b442 [⟨80,0⟩] (d :: v :: ret :: xs) v ret xs 2 g _ fetch_442
          (by block_rfl) rfl (by block_rfl) (by decide) s3 (by decide) hd k
    · -- 0x3c4: x < 15
      refine cmp H c out μ d x hx 0x3c4 0x3ec 0x3ea 15 b3c4 (d :: v :: ret :: xs) (v :: ret :: xs) 9 _ _ _ fetch_3c4
        (by decide) s3 (by block_rfl) rfl (by decide) (by norm_num) dest_3ec (by omega)
        (by omega) (fun h₂ => ?_) (fun h₂ => ?_)
      · obtain rfl : x = 14 := by omega
        exact leaf H c out μ 0x3ec 14 b3ec [⟨91,0⟩] (v :: ret :: xs) v ret xs 1 g _ fetch_3ec
          (by block_rfl) rfl (by block_rfl) (by decide) s2 (by decide) hd k
      · obtain rfl : x = 15 := by omega
        exact leaf H c out μ 0x3ea 15 b3ea [] (v :: ret :: xs) v ret xs 0 g _ fetch_3ea
          (by block_rfl) rfl rfl (by decide) s2 (by decide) hd k

end leanSphincs.Evm
