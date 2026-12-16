module

public import Proof.Geas.Run
import Proof.Geas.False
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

namespace Dispatch

/-- The size reported by CALLDATASIZE, including its word-width truncation. -/
def size (c : Input) : ℕ := (BitVec.ofNat 256 c.data.length).toNat

def argLen (c : Input) (i : ℕ) : Wd := load c.data ((load c.data i).toNat + 4)

abbrev inBounds (c : Input) (i : ℕ) : Prop :=
  (load c.data i).toNat + 36 + (argLen c i).toNat ≤ size c

abbrev admitted (c : Input) : Prop :=
  c.value = 0 ∧ 100 ≤ size c ∧ load c.data 0 >>> 224 = 0xde8f50a1

abbrev canonical (c : Input) : Prop :=
  7096 ≤ size c ∧ load c.data 4 = 96 ∧ load c.data 36 = 192 ∧ load c.data 68 = 288 ∧
    load c.data 100 = 40 ∧ load c.data 196 = 40 ∧ load c.data 292 = 6772

abbrev correctLengths (c : Input) : Prop :=
  argLen c 4 = 40 ∧ argLen c 36 = 40 ∧ argLen c 68 = 6772

end Dispatch
open Dispatch

/-- `some true` enters verification. Only fully decodable arguments with wrong
lengths return `some false`; malformed calls and other noncanonical calls revert. -/
def dispatch (c : Input) : Option Bool :=
  if admitted c then
    if canonical c then some true
    else if inBounds c 4 ∧ inBounds c 36 ∧ inBounds c 68 ∧ ¬ correctLengths c then some false
    else none
  else none

theorem dispatch_ok (c : Input) (value : c.value = 0) (size : 7096 ≤ c.data.length)
    (fits : c.data.length < 2^256) (sel : load c.data 0 >>> 224 = 0xde8f50a1)
    (p : load c.data 4 = 96) (m : load c.data 36 = 192) (s : load c.data 68 = 288)
    (lp : load c.data 100 = 40) (lm : load c.data 196 = 40) (ls : load c.data 292 = 6772) :
    dispatch c = some true := by
  have h : 7096 ≤ Dispatch.size c := by
    rwa [Dispatch.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  rw [dispatch, ite_eq_left (show admitted c from ⟨value, le_trans (by decide) h, sel⟩),
    ite_eq_left (show canonical c from ⟨h, p, m, s, lp, lm, ls⟩)]

namespace Dispatch

variable {H : Hashes Id} {c : Input} {pc next stop fee gas g : ℕ}
  {st xs ys : List Wd} {P Q : Prop}

private theorem flag_clear (p : Prop) [Decidable p] : flag p = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [flag, h]

private theorem or_clear {x y : Wd} : x ||| y = 0 ↔ y = 0 ∧ x = 0 :=
  BitVec.or_eq_zero_iff.trans and_comm

private theorem xor_clear {x y : Wd} : x ^^^ y = 0 ↔ y = x :=
  BitVec.xor_eq_zero_iff.trans eq_comm

private theorem branch {d x : Wd}
    (b : Body H c pc st zero next 87 (d :: x :: xs) zero fee)
    (dest : target d.toNat = true) (clear : x = 0 ↔ P) :
    (P → Steps H c pc st zero next xs zero (fee+10)) ∧
    (¬ P → Steps H c pc st zero d.toNat xs zero (fee+10)) := by
  have run := Steps.branch b (fun _ => dest)
  constructor
  · intro h; rwa [ite_eq_left (clear.mpr h)] at run
  · intro h; rwa [ite_eq_right (mt clear.mp h)] at run

private theorem revert_run (H : Hashes Id) (c : Input) (st : List Wd) (room : st.length ≤ 32) :
    Done H c 0x3b12 st zero (.revert []) 5 := by
  have b : Body H c 0x3b12 st zero 0x3b16 253 (0 :: 0 :: st) zero 5 :=
    body (ops := Listing.b3b12.ops) (top := 0) rfl (by change st.length + 3 ≤ 1024; omega)
      (by block_rfl) (by decide)
  exact Done.revert b (by decide)

/-- A sequence of checks either continues with a known stack or reverts. -/
private structure Guard (H : Hashes Id) (c : Input) (pc : ℕ) (st : List Wd)
    (next : ℕ) (xs : List Wd) (P : Prop) (gas : ℕ) : Prop where
  pass : P → Steps H c pc st zero next xs zero gas
  fail : ¬ P → Done H c pc st zero (.revert []) (gas+5)

private theorem guard_branch {x : Wd}
    (b : Body H c pc st zero next 87 (0x3b12 :: x :: xs) zero fee)
    (room : xs.length ≤ 32) (clear : x = 0 ↔ P) : Guard H c pc st next xs P (fee+10) := by
  obtain ⟨pass, fail⟩ := branch b rfl clear
  exact ⟨pass, fun h => .pre (fail h) (revert_run H c xs room)⟩

private theorem Guard.seq (a : Guard H c pc st next xs P gas)
    (b : P → Guard H c next xs stop ys Q g) : Guard H c pc st stop ys (P ∧ Q) (gas+g) := by
  constructor
  · exact fun h => .trans (a.pass h.1) ((b h.1).pass h.2)
  · intro h
    by_cases p : P
    · rw [Nat.add_assoc]
      exact .pre (a.pass p) ((b p).fail (fun q => h ⟨p,q⟩))
    · exact .more (a.fail p) (by omega)

private theorem head_run (H : Hashes Id) (c : Input) : Guard H c 0 [] 0x1c [] (admitted c) 66 := by
  have b₀ : Body H c 0 [] zero 5 87 [0x3b12, c.value] zero 5 :=
    body (ops := Listing.b0.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide)
  have b₁ : Body H c 5 [] zero 0xd 87 [0x3b12, flag (100 > BitVec.ofNat 256 c.data.length)] zero 11 :=
    body (ops := Listing.b5.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide)
  have b₂ : Body H c 0xd [] zero 0x1c 87 [0x3b12, 0xde8f50a1 ^^^ (load c.data 0 >>> 224)] zero 20 :=
    body (ops := Listing.bd.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide)
  have small : flag (100 > BitVec.ofNat 256 c.data.length) = 0 ↔ 100 ≤ size c := by
    rw [flag_clear, GT.gt, BitVec.lt_def, Nat.not_lt]; rfl
  exact (guard_branch b₀ (by decide) Iff.rfl).seq fun _ =>
    (guard_branch b₁ (by decide) small).seq fun _ =>
      guard_branch b₂ (by decide) xor_clear

private theorem fast_run (H : Hashes Id) (c : Input) :
    (canonical c → Steps H c 0x1c [] zero 0x55 [] zero 121) ∧
    (¬ canonical c → Steps H c 0x1c [] zero 0x3a9b [] zero 121) := by
  have b₀ : Body H c 0x1c [] zero 0x25 87 [0x3a9b, flag (BitVec.ofNat 256 c.data.length < 7096)] zero 11 :=
    body (ops := Listing.b1c.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide)
  have small : flag (BitVec.ofNat 256 c.data.length < 7096) = 0 ↔ 7096 ≤ size c := by
    rw [flag_clear, BitVec.lt_def, Nat.not_lt]; rfl
  let diff := (6772 ^^^ load c.data 292) ||| ((40 ^^^ load c.data 196) |||
    ((40 ^^^ load c.data 100) ||| ((288 ^^^ load c.data 68) |||
      ((192 ^^^ load c.data 36) ||| (96 ^^^ load c.data 4)))))
  have b₁ : Body H c 0x25 [] zero 0x55 87 [0x3a9b, diff] zero 90 :=
    body (ops := Listing.b25.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide)
  have full : diff = 0 ↔ load c.data 4 = 96 ∧ load c.data 36 = 192 ∧ load c.data 68 = 288 ∧
      load c.data 100 = 40 ∧ load c.data 196 = 40 ∧ load c.data 292 = 6772 := by
    simp only [diff, or_clear, xor_clear, and_assoc]
  obtain ⟨p, f⟩ := branch b₀ rfl small
  obtain ⟨q, g⟩ := branch b₁ rfl full
  constructor
  · exact fun h => .trans (p h.1) (q h.2)
  · intro h
    by_cases sz : 7096 ≤ size c
    · exact .trans (p sz) (g (fun ok => h ⟨sz,ok⟩))
    · exact .more (f sz) (by decide)

/-- The first bound makes both address additions and the second subtraction exact. -/
private theorem arg_run (head : 100 ≤ size c) (i : ℕ) (room : (1 + xs.length) ≤ 32)
    (first : Body H c pc st zero next 87
      (0x3b12 :: flag (load c.data i > BitVec.ofNat 256 c.data.length - 36) :: load c.data i :: xs) zero fee)
    (second : Body H c next (load c.data i :: xs) zero stop 87
      (0x3b12 :: flag (load c.data (4 + load c.data i).toNat >
        BitVec.ofNat 256 c.data.length - (32 + (4 + load c.data i))) ::
        load c.data (4 + load c.data i).toNat :: xs) zero 35) :
    Guard H c pc st stop (argLen c i :: xs) (inBounds c i) (fee+10+45) := by
  let n := BitVec.ofNat 256 c.data.length
  let o := load c.data i
  change 100 ≤ n.toNat at head
  have bound : flag (o > n - 36) = 0 ↔ o.toNat + 36 ≤ n.toNat := by
    rw [flag_clear, GT.gt, BitVec.lt_def, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def]; change 36 ≤ n.toNat; omega)]
    change ¬ n.toNat - 36 < o.toNat ↔ _
    omega
  have firstCheck := guard_branch first (by simpa only [List.length_cons, Nat.add_comm] using room) bound
  have both : Guard H c pc st stop (argLen c i :: xs)
      (o.toNat + 36 ≤ n.toNat ∧ inBounds c i) (fee+10+45) := by
    refine firstCheck.seq fun ok => ?_
    have lt := n.isLt
    have addr : (4 + o).toNat = o.toNat + 4 := by
      rw [BitVec.toNat_add_of_lt (by change 4 + o.toNat < 2^256; omega)]
      exact Nat.add_comm 4 _
    have endAddr : (32 + (4 + o)).toNat = o.toNat + 36 := by
      rw [BitVec.toNat_add_of_lt (by rw [addr]; change 32 + (o.toNat + 4) < 2^256; omega), addr]
      change 32 + (o.toNat + 4) = _; omega
    change (4 + load c.data i).toNat = _ at addr
    rw [addr] at second
    refine guard_branch second (by simpa only [List.length_cons, Nat.add_comm] using room) ?_
    change flag (argLen c i > n - (32 + (4 + o))) = 0 ↔ o.toNat + 36 + (argLen c i).toNat ≤ n.toNat
    rw [flag_clear, GT.gt, BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, endAddr]; exact ok), endAddr]
    omega
  have imp : inBounds c i → o.toNat + 36 ≤ n.toNat := fun h =>
    le_trans (Nat.le_add_right _ _) h
  rwa [and_iff_right_of_imp imp] at both

private theorem bounds_run (H : Hashes Id) (c : Input) (head : 100 ≤ size c) :
    Guard H c 0x3a9b [] 0x3afd [argLen c 68, (40 ^^^ argLen c 36) ||| (40 ^^^ argLen c 4)]
      (inBounds c 4 ∧ inBounds c 36 ∧ inBounds c 68) 250 := by
  have p := arg_run (H := H) (pc := 0x3a9b) (st := []) (next := 0x3aa9) (stop := 0x3aba)
    (xs := []) (fee := 24) head 4 (by decide)
    (body (ops := Listing.b3a9b.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide))
    (body (ops := Listing.b3aa9.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))
  have m := arg_run (H := H) (pc := 0x3aba) (st := [argLen c 4]) (next := 0x3aca) (stop := 0x3adb)
    (xs := [40 ^^^ argLen c 4]) (fee := 29) head 36 (by simp)
    (body (ops := Listing.b3aba.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))
    (body (ops := Listing.b3aca.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))
  have s := arg_run (H := H) (pc := 0x3adb) (st := [argLen c 36, 40 ^^^ argLen c 4])
    (next := 0x3aec) (stop := 0x3afd) (xs := [(40 ^^^ argLen c 36) ||| (40 ^^^ argLen c 4)])
    (fee := 32) head 68 (by simp)
    (body (ops := Listing.b3adb.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))
    (body (ops := Listing.b3aec.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide))
  exact p.seq fun _ => m.seq fun _ => s

private theorem slow_run (H : Hashes Id) (c : Input) (head : 100 ≤ size c) :
    let bad := inBounds c 4 ∧ inBounds c 36 ∧ inBounds c 68 ∧ ¬ correctLengths c
    (bad → Done H c 0x3a9b [] zero (.ret (answer false)) 285) ∧
    (¬ bad → Done H c 0x3a9b [] zero (.revert []) 288) := by
  let diff := (40 ^^^ argLen c 36) ||| (40 ^^^ argLen c 4)
  have b : Body H c 0x3afd [argLen c 68, diff] zero 0x3b06 87
      [0x3b0a, (6772 ^^^ argLen c 68) ||| diff] zero 12 :=
    body (ops := Listing.b3afd.ops) (top := 0) rfl (of_decide_eq_true rfl) (by block_rfl) (by decide)
  have clear : (6772 ^^^ argLen c 68) ||| diff = 0 ↔ correctLengths c := by
    simp only [diff, or_clear, xor_clear, correctLengths, and_assoc]
  obtain ⟨same, wrong⟩ := branch b rfl clear
  have bounds := bounds_run H c head
  constructor
  · rintro ⟨p,m,s,h⟩
    exact .pre (bounds.pass ⟨p,m,s⟩) (.pre (wrong h) (return_false H c [] zero (by decide)))
  · intro h
    by_cases ok : inBounds c 4 ∧ inBounds c 36 ∧ inBounds c 68
    · have lengths : correctLengths c := by
        by_contra ne; exact h ⟨ok.1, ok.2.1, ok.2.2, ne⟩
      have j : Body H c 0x3b06 [] zero 0x3b0a 86 [0x3b12] zero 3 :=
        body (ops := Listing.b3b06.ops) (top := 0) rfl (by decide) (by block_rfl) (by decide)
      exact .pre (bounds.pass ok) (.pre (same lengths)
        (.pre (.jump j rfl) (revert_run H c [] (by decide))))
    · exact .more (bounds.fail ok) (by decide)

end Dispatch

theorem dispatch_run (H : Hashes Id) (c : Input) :
    (dispatch c = some true → Steps H c 0 [] zero 0x55 [] zero 187 ∧ 7096 ≤ c.data.length) ∧
    (dispatch c = some false → Done H c 0 [] zero (.ret (answer false)) 500) ∧
    (dispatch c = none → Done H c 0 [] zero (.revert []) 500) := by
  have head := head_run H c
  rw [dispatch]
  split
  · next admitted =>
      obtain ⟨fast, slow⟩ := fast_run H c
      split
      · next ok =>
          have sz : size c ≤ c.data.length := Nat.mod_le _ _
          exact ⟨fun _ => ⟨.trans (head.pass admitted) (fast ok), le_trans ok.1 sz⟩,
            by simp, by simp⟩
      · next miss =>
          have start := (head.pass admitted).trans (slow miss)
          obtain ⟨bad, malformed⟩ := slow_run H c admitted.2.1
          split
          · next h => exact ⟨by simp, fun _ => .more (.pre start (bad h)) (by decide), by simp⟩
          · next h => exact ⟨by simp, by simp, fun _ => .more (.pre start (malformed h)) (by decide)⟩
  · next h => exact ⟨by simp, by simp, fun _ => .more (head.fail h) (by decide)⟩

end leanSphincs.Evm.Geas
