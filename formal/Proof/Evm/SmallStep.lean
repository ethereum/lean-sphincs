module

public import Proof.Evm.Reject
public import Proof.Evm.Bytes

@[expose] public section

/-! # Instruction-level execution of the deployed bytes

`Runs` and `Rejects` are certificates over decoded basic blocks. This module executes the raw
code bytes one instruction at a time, the way an EVM interpreter does, and shows that every
certificate is matched by such an execution:

* the opcode is the byte at the program counter (`STOP`, i.e. 0, past the end of the code) and a
  PUSH immediate is read from the bytes after it, zero-padded past the end of the code;
* `JUMP`/`JUMPI` targets must pass the EVM jump-destination analysis (`isDest`) of the whole code,
  metadata included, which skips PUSH data;
* the stack limit of 1024 is checked after every instruction, not per block;
* gas is charged per instruction, memory expansion included, and execution stops if it runs out.

The supported subset is what the deployed runtime uses: the opcodes `step` gives a meaning to,
`JUMP`, `JUMPI`, `RETURN` and `REVERT`. Any other opcode, a stack underflow or overflow, an
invalid jump target or a lack of gas leaves `exec1` without a result: such executions are not
described here, and `Exec` only records runs that halt by `RETURN` or `REVERT`. A valid program
can therefore have no certificate (the certificates are conservative); the converse direction,
from certificates to executions, is what is proved. Because `exec1` is a function, the halting
result of an execution is unique (`Exec.deterministic`). -/

namespace leanSphincs.Evm
open Spec

namespace SmallStep

/-- Immediate width of opcode `k`: PUSH1 to PUSH32 (0x60 to 0x7f) carry 1 to 32 bytes. -/
def width (k : ℕ) : ℕ := if 96 ≤ k ∧ k ≤ 127 then k - 95 else 0

/-- Jump-destination analysis from the start of the code. `skip` counts the PUSH data bytes
still to pass; `d` is the remaining distance to the queried offset. -/
def scan : ℕ → Bytes → ℕ → Bool
  | _, [], _ => false
  | skip+1, _ :: bs, d => if d = 0 then false else scan skip bs (d-1)
  | 0, b :: bs, d => if d = 0 then decide (b.toNat = 91) else scan (width b.toNat) bs (d-1)

/-- `d` is a JUMPDEST byte that is not inside PUSH data. -/
def isDest (code : Bytes) (d : ℕ) : Bool := scan 0 code d

/-- The opcode at `pc`: STOP (0) past the end of the code. -/
def opAt (code : Bytes) (pc : ℕ) : ℕ := ((code.drop pc).headD 0).toNat

/-- The PUSH immediate after `pc`, big-endian, zero-padded past the end of the code. -/
def immAt (code : Bytes) (pc : ℕ) : ℕ := toNat (slice code (pc+1) (width (opAt code pc)))

/-- A machine state of the call frame. `top` is the high-water mark of touched memory, in bytes:
the active memory is `words top` words. -/
structure Cfg where
  pc : ℕ
  stk : List Wd
  mem : Mem
  top : ℕ
  gas : ℕ

inductive Halt where
  | ret (out : Bytes)
  | revert (out : Bytes)

inductive Out where
  | next (s : Cfg)
  | halt (h : Halt)

/-- Gas for raising the memory high-water mark from `t` to `t'`. -/
def expand (t t' : ℕ) : ℕ := memCost t' - memCost t

/-- One instruction. `none` when the instruction is outside the supported subset or halts
exceptionally (stack underflow or overflow, invalid jump target, out of gas). -/
def exec1 (code : Bytes) (H : Hashes Id) (c : Input) (s : Cfg) : Option Out :=
  let k := opAt code s.pc
  if k = 86 then
    match s.stk with
    | d :: xs =>
      if isDest code d.toNat ∧ 8 ≤ s.gas then
        some (.next ⟨d.toNat, xs, s.mem, s.top, s.gas - 8⟩)
      else none
    | _ => none
  else if k = 87 then
    match s.stk with
    | d :: v :: xs =>
      if (v ≠ 0 → isDest code d.toNat) ∧ 10 ≤ s.gas then
        some (.next ⟨if v = 0 then s.pc + 1 else d.toNat, xs, s.mem, s.top, s.gas - 10⟩)
      else none
    | _ => none
  else if k = 243 ∨ k = 253 then
    match s.stk with
    | a :: n :: _ =>
      if expand s.top (if n = 0 then s.top else max s.top (a.toNat + n.toNat)) ≤ s.gas then
        let out := s.mem a.toNat n.toNat
        some (.halt (if k = 243 then .ret out else .revert out))
      else none
    | _ => none
  else
    match step H c ⟨s.stk, s.mem, 0, 0⟩ ⟨k, immAt code s.pc⟩ with
    | none => none
    | some r =>
      let t := max s.top r.top
      let fee := r.cost + expand s.top t
      if r.stk.length ≤ 1024 ∧ fee ≤ s.gas then
        some (.next ⟨s.pc + 1 + width k, r.stk, r.mem, t, s.gas - fee⟩)
      else none

/-- Execution from a state to a `RETURN` or `REVERT`. -/
inductive Exec (code : Bytes) (H : Hashes Id) (c : Input) : Cfg → Halt → Prop where
  | halt {s r} : exec1 code H c s = some (.halt r) → Exec code H c s r
  | next {s s' r} : exec1 code H c s = some (.next s') → Exec code H c s' r → Exec code H c s r

/-- Finitely many instructions from one state to another. -/
inductive Steps (code : Bytes) (H : Hashes Id) (c : Input) : Cfg → Cfg → Prop where
  | refl (s : Cfg) : Steps code H c s s
  | next {s s' s''} : exec1 code H c s = some (.next s') → Steps code H c s' s'' →
      Steps code H c s s''

/-- Frame entry: empty stack, zero memory, all the gas available to the frame. -/
def start (gas : ℕ) : Cfg := ⟨0, [], zero, 0, gas⟩

variable {code : Bytes} {H : Hashes Id} {c : Input}

theorem Exec.deterministic {s : Cfg} {r r' : Halt} (h : Exec code H c s r)
    (h' : Exec code H c s r') : r = r' := by
  induction h with
  | halt e =>
    cases h' with
    | halt e' => rw [e] at e'; cases e'; rfl
    | next e' _ => rw [e] at e'; cases e'
  | next e _ ih =>
    cases h' with
    | halt e' => rw [e] at e'; cases e'
    | next e' k => rw [e] at e'; cases e'; exact ih k

theorem Steps.exec {s s' : Cfg} {r : Halt} (h : Steps code H c s s') (e : Exec code H c s' r) :
    Exec code H c s r := by
  induction h with
  | refl => exact e
  | next h _ ih => exact .next h (ih e)

/-! ### Straight-line opcodes -/

/-- `step` uses the incoming cost and memory mark only to add to them. -/
theorem step_frame (stk : List Wd) (mem : Mem) (cost top k imm : ℕ) :
    step H c ⟨stk, mem, cost, top⟩ ⟨k, imm⟩ = (step H c ⟨stk, mem, 0, 0⟩ ⟨k, imm⟩).map
      fun r => ⟨r.stk, r.mem, cost + r.cost, max top r.top⟩ := by
  unfold step
  dsimp only
  by_cases hp : (95 ≤ k && k ≤ 127) = true
  · simp [hp]
  by_cases hd : (128 ≤ k && k ≤ 143) = true
  · simp only [hp, hd, ite_true, ite_false, Bool.false_eq_true]
    cases stk[k-128]? <;> simp
  simp only [hp, hd, ite_false, Bool.false_eq_true]
  by_cases h91 : k = 91
  · simp [h91]
  by_cases h52 : k = 52
  · simp [h52]
  by_cases h54 : k = 54
  · simp [h54]
  simp only [h91, h52, h54, ite_false]
  rcases stk with _ | ⟨x, xs⟩
  · rfl
  dsimp only
  by_cases h80 : k = 80
  · simp [h80]
  by_cases hs : (144 ≤ k && k ≤ 159) = true
  · simp only [h80, hs, ite_true, ite_false]
    cases swap x (k-144) xs <;> simp
  by_cases h21 : k = 21
  · simp [h21]
  by_cases h53 : k = 53
  · simp [h53]
  simp only [h80, hs, h21, h53, ite_false, Bool.false_eq_true]
  rcases xs with _ | ⟨y, ys⟩
  · rfl
  dsimp only
  by_cases h82 : k = 82
  · simp [h82, touch]
  by_cases h55 : k = 55
  · rcases ys with _ | ⟨n, zs⟩
    · simp [h55]
    · simp [h55, touch]
      split <;> simp [Nat.add_assoc]
  by_cases h32 : k = 32
  · simp [h32, touch]
    split <;> simp [Nat.add_assoc]
  simp only [h82, h55, h32, ite_false]
  cases bin k x y <;> simp

/-- Each opcode pushes at most one word, and changes memory only by a `write`. -/
theorem step_shape {stk : List Wd} {mem : Mem} {cost top : ℕ} {o : Op} {r : State}
    (h : step H c ⟨stk, mem, cost, top⟩ o = some r) :
    r.stk.length ≤ stk.length + 1 ∧ (r.mem = mem ∨ ∃ a n d, r.mem = write mem a n d ∧ d.length = n) := by
  rcases o with ⟨k, imm⟩
  unfold step at h
  dsimp only at h
  by_cases hp : (95 ≤ k && k ≤ 127) = true
  · simp only [hp] at h; cases h; simp
  by_cases hd : (128 ≤ k && k ≤ 143) = true
  · simp only [hp, hd, ite_true, ite_false, Bool.false_eq_true] at h
    rcases e : stk[k-128]? with _ | v <;> simp [e] at h
    cases h; simp
  simp only [hp, hd, ite_false, Bool.false_eq_true] at h
  by_cases h91 : k = 91
  · simp [h91] at h; cases h; simp
  by_cases h52 : k = 52
  · simp [h52] at h; cases h; simp
  by_cases h54 : k = 54
  · simp [h54] at h; cases h; simp
  simp only [h91, h52, h54, ite_false] at h
  rcases stk with _ | ⟨x, xs⟩
  · cases h
  dsimp only at h
  by_cases h80 : k = 80
  · simp [h80] at h; cases h; simp; omega
  by_cases hs : (144 ≤ k && k ≤ 159) = true
  · simp only [h80, hs, ite_true, ite_false] at h
    cases e : swap x (k-144) xs <;> rw [e] at h <;> simp at h
    cases h
    simp only [swap] at e
    cases e' : xs[k-144]? <;> simp [e'] at e
    subst e
    simp
  by_cases h21 : k = 21
  · simp [h21] at h; cases h; simp
  by_cases h53 : k = 53
  · simp [h53] at h; cases h; simp
  simp only [h80, hs, h21, h53, ite_false, Bool.false_eq_true] at h
  rcases xs with _ | ⟨y, ys⟩
  · cases h
  dsimp only at h
  by_cases h82 : k = 82
  · simp [h82] at h; cases h
    exact ⟨by simp; omega, .inr ⟨_, _, _, rfl, length_bytes _⟩⟩
  by_cases h55 : k = 55
  · rcases ys with _ | ⟨n, zs⟩
    · simp [h55] at h
    · simp [h55] at h; cases h
      exact ⟨by simp; omega, .inr ⟨_, _, _, rfl, by simp [slice]; omega⟩⟩
  by_cases h32 : k = 32
  · simp [h32] at h; cases h; simp
  simp only [h82, h55, h32, ite_false] at h
  rcases e : bin k x y with _ | v <;> simp [e] at h
  cases h; simp

private theorem step_split {st : List Wd} {m : Mem} {f t : ℕ} {o : Op} {s : State}
    (h : step H c ⟨st, m, f, t⟩ o = some s) :
    ∃ r, step H c ⟨st, m, 0, 0⟩ o = some r ∧ s = ⟨r.stk, r.mem, f + r.cost, max t r.top⟩ := by
  rcases o with ⟨k, imm⟩
  rw [step_frame, Option.map_eq_some_iff] at h
  obtain ⟨r, e, rfl⟩ := h
  exact ⟨r, e, rfl⟩

private theorem fold_mono : ∀ {ops : List Op} {s s' : State},
    ops.foldlM (step H c) s = some s' → s.cost ≤ s'.cost ∧ s.top ≤ s'.top
  | [], s, s', h => by cases h; omega
  | o :: os, ⟨st, m, f, t⟩, s', h => by
    simp only [List.foldlM_cons] at h
    rcases e : step H c ⟨st, m, f, t⟩ o with _ | s1 <;> rw [e] at h
    · cases h
    obtain ⟨r, _, rfl⟩ := step_split e
    have := fold_mono h
    dsimp only at this ⊢
    omega

/-- Memory reads of length zero are empty. -/
def Empty (m : Mem) : Prop := ∀ i, m i 0 = []

private theorem write_empty {m : Mem} (h : Empty m) (a n : ℕ) (d : Bytes) : Empty (write m a n d) := by
  intro i
  unfold write
  split
  · exact h i
  · rename_i hc
    simp only [Nat.add_zero, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hc
    have h1 : ¬ i ≤ a := by omega
    have h2 : i ≤ a + n := by omega
    simp [Nat.max_def, h1, h2]

private theorem fold_empty : ∀ {ops : List Op} {s s' : State},
    ops.foldlM (step H c) s = some s' → Empty s.mem → Empty s'.mem
  | [], s, s', h, hm => by cases h; exact hm
  | o :: os, ⟨st, m, f, t⟩, s', h, hm => by
    simp only [List.foldlM_cons] at h
    rcases e : step H c ⟨st, m, f, t⟩ o with _ | s1 <;> rw [e] at h
    · cases h
    refine fold_empty h ?_
    rcases (step_shape e).2 with e' | ⟨a, n, d, e', _⟩ <;> rw [e']
    · exact hm
    · exact write_empty hm a n d

theorem memCost_mono {a b : ℕ} (h : a ≤ b) : memCost a ≤ memCost b := by
  have w : words a ≤ words b := Nat.div_le_div_right (by omega)
  exact Nat.add_le_add (by omega) (Nat.div_le_div_right (Nat.pow_le_pow_left w 2))

/-! ### Decoding -/

/-- Segments laid out from offset 0, followed by arbitrary bytes (the metadata). -/
structure Laid (xs : List Segment) (raw : Bytes) : Prop where
  formed : ∀ s ∈ xs, wellFormed s.block = true
  rest : ∃ tail : Bytes, raw = xs.flatMap (fun s => s.block.encode) ++ tail

theorem Laid.of_encodes {xs : List Segment} {raw : Bytes} (h : Encodes xs raw) : Laid xs raw :=
  ⟨fun s hs => List.all_eq_true.mp h.1 s hs, h.2.2⟩

private theorem assemble_some : ∀ {xs : List Segment} {pc : ℕ} {b : Block},
    assemble xs pc = some b → ∃ pre s post, xs = pre ++ s :: post ∧
      pc = (pre.flatMap fun s => s.block.encode).length ∧ s.block = b
  | [], _, _, h => by simp [assemble] at h
  | s :: ss, pc, b, h => by
    unfold assemble at h
    by_cases h0 : pc = 0
    · simp only [h0, ite_true, Option.some.injEq] at h
      exact ⟨[], s, ss, rfl, by simp [h0], h⟩
    by_cases hl : pc < s.size
    · simp [h0, hl] at h
    simp only [h0, hl, ite_false] at h
    obtain ⟨pre, t, post, e, hp, hb⟩ := assemble_some h
    refine ⟨s :: pre, t, post, by simp [e], ?_, hb⟩
    rw [List.flatMap_cons, List.length_append, s.checked]
    omega

private theorem formed_parts {b : Block} (h : wellFormed b = true) :
    (∀ o ∈ b.ops, o.tag < 256 ∧ o.tag ≠ 86 ∧ o.tag ≠ 87 ∧ o.tag ≠ 243 ∧ o.tag ≠ 253 ∧
      o.imm < 256^o.width) ∧ (b.exit = 86 ∨ b.exit = 87 ∨ b.exit = 243 ∨ b.exit = 253 ∨ b.exit = 254) := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_eq_false_iff,
    Bool.or_false, Bool.or_eq_true, beq_eq_false_iff_ne, beq_iff_eq] at h
  refine ⟨fun o ho => ?_, h.2⟩
  obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, h7⟩ := h.1 o ho
  exact ⟨h1, h2, h3, h4, h5, h7⟩

private theorem Laid.fetch {xs : List Segment} {raw : Bytes} {pc : ℕ} {b : Block}
    (lay : Laid xs raw) (h : assemble xs pc = some b) :
    wellFormed b = true ∧ ∃ r, raw.drop pc = b.encode ++ r := by
  obtain ⟨pre, s, post, rfl, rfl, rfl⟩ := assemble_some h
  obtain ⟨tail, rfl⟩ := lay.rest
  refine ⟨lay.formed s (by simp), (post.flatMap fun s => s.block.encode) ++ tail, ?_⟩
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  exact List.drop_left

private theorem byte_toNat {k : ℕ} (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp [Nat.mod_eq_of_lt h]

theorem width_tag (o : Op) : width o.tag = o.width := by
  unfold width Op.width
  split_ifs <;> omega

private theorem scan_skip (l r : Bytes) (d : ℕ) : scan l.length (l ++ r) (l.length + d) = scan 0 r d := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons, List.cons_append, show l.length + 1 + d = (l.length + d) + 1 by omega]
    simp only [scan, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ih]

private theorem scan_op {o : Op} (ho : o.tag < 256) (r : Bytes) (d : ℕ) :
    scan 0 (o.encode ++ r) (o.encode.length + d) = scan 0 r d := by
  have e := scan_skip (be o.width o.imm) r d
  rw [length_be] at e
  simp only [Op.encode, List.cons_append, List.length_cons, length_be,
    show o.width + 1 + d = (o.width + d) + 1 by omega, scan, Nat.add_one_ne_zero, ite_false,
    Nat.add_sub_cancel, byte_toNat ho, width_tag, e]

theorem scan_ops : ∀ {ops : List Op}, (∀ o ∈ ops, o.tag < 256) → ∀ r d,
    scan 0 (ops.flatMap Op.encode ++ r) ((ops.flatMap Op.encode).length + d) = scan 0 r d
  | [], _, r, d => by simp
  | o :: os, h, r, d => by
    rw [List.flatMap_cons, List.append_assoc, List.length_append, Nat.add_assoc,
      scan_op (h o (by simp)), scan_ops (fun o' ho' => h o' (by simp [ho']))]

private theorem scan_block {b : Block} (hb : wellFormed b = true) (r : Bytes) (d : ℕ) :
    scan 0 (b.encode ++ r) (b.encode.length + d) = scan 0 r d := by
  obtain ⟨hops, hexit⟩ := formed_parts hb
  have hw : width (UInt8.ofNat b.exit).toNat = 0 := by
    rcases hexit with h | h | h | h | h <;> rw [h] <;> decide
  rw [Block.encode, List.append_assoc, List.length_append, Nat.add_assoc,
    scan_ops (fun o ho => (hops o ho).1)]
  simp only [List.singleton_append, List.length_singleton, show 1 + d = d + 1 by omega, scan,
    Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, hw]

private theorem scan_segments : ∀ {pre : List Segment}, (∀ s ∈ pre, wellFormed s.block = true) →
    ∀ r d, scan 0 ((pre.flatMap fun s => s.block.encode) ++ r)
      ((pre.flatMap fun s => s.block.encode).length + d) = scan 0 r d
  | [], _, r, d => by simp
  | s :: ss, h, r, d => by
    rw [List.flatMap_cons, List.append_assoc, List.length_append, Nat.add_assoc,
      scan_block (h s (by simp)), scan_segments (fun s' hs' => h s' (by simp [hs']))]

/-- Certified jump targets pass the analysis of the whole code, metadata included. -/
theorem Laid.dest {xs : List Segment} {raw : Bytes} {d : ℕ} (lay : Laid xs raw)
    (h : Dest (assemble xs) d) : isDest raw d = true := by
  obtain ⟨b, hb, hd⟩ := h
  obtain ⟨pre, s, post, rfl, rfl, rfl⟩ := assemble_some hb
  obtain ⟨tail, rfl⟩ := lay.rest
  have e := scan_segments (pre := pre) (fun s hs => lay.formed s (by simp [hs]))
    (s.block.encode ++ (post.flatMap fun s => s.block.encode) ++ tail) 0
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, Nat.add_zero] at e ⊢
  rw [isDest, e]
  rcases hops : s.block.ops with _ | ⟨o, os⟩
  · simp [hops] at hd
  · simp only [hops, List.head?_cons, Option.some.injEq] at hd
    subst hd
    simp [Block.encode, hops, Op.encode, scan]

theorem drop_after {raw a b : Bytes} {P : ℕ} (h : raw.drop P = a ++ b) :
    raw.drop (P + a.length) = b := by
  rw [← List.drop_drop, h, List.drop_left]

theorem opAt_of {raw r : Bytes} {P k : ℕ} (h : raw.drop P = UInt8.ofNat k :: r)
    (hk : k < 256) : opAt raw P = k := by
  rw [opAt, h, List.headD_cons, byte_toNat hk]

theorem decode {raw r : Bytes} {P : ℕ} {o : Op} (h : raw.drop P = o.encode ++ r)
    (ht : o.tag < 256) (hi : o.imm < 256^o.width) : opAt raw P = o.tag ∧ immAt raw P = o.imm := by
  have hop : opAt raw P = o.tag := opAt_of h ht
  refine ⟨hop, ?_⟩
  have h1 : raw.drop (P+1) = be o.width o.imm ++ r := drop_after (a := [UInt8.ofNat o.tag]) h
  have hl : raw.length - (P+1) = o.width + r.length := by
    rw [← List.length_drop, h1, List.length_append, length_be]
  rw [immAt, hop, width_tag, slice, h1, List.take_left' (length_be _ _), hl,
    show o.width - (o.width + r.length) = 0 by omega, List.replicate_zero, List.append_nil,
    toNat_be, Nat.mod_eq_of_lt hi]

/-! ### Blocks -/

private theorem exec1_plain {raw r : Bytes} {P G X : ℕ} {st : List Wd} {m : Mem} {o : Op} {r0 : State}
    (h : raw.drop P = o.encode ++ r) (ht : o.tag < 256) (hi : o.imm < 256^o.width)
    (h86 : o.tag ≠ 86) (h87 : o.tag ≠ 87) (h243 : o.tag ≠ 243) (h253 : o.tag ≠ 253)
    (hs : step H c ⟨st, m, 0, 0⟩ o = some r0) (hl : r0.stk.length ≤ 1024)
    (hg : r0.cost + expand X (max X r0.top) ≤ G) :
    exec1 raw H c ⟨P, st, m, X, G⟩ = some (.next ⟨P + o.encode.length, r0.stk, r0.mem,
      max X r0.top, G - (r0.cost + expand X (max X r0.top))⟩) := by
  obtain ⟨hop, him⟩ := decode h ht hi
  have hlen : o.encode.length = 1 + width o.tag := by
    simp [Op.encode, length_be, width_tag]; omega
  rcases o with ⟨k, imm⟩
  dsimp only at hop him h86 h87 h243 h253 hlen
  simp only [exec1, hop, him, h86, h87, h243, h253, or_self, ite_false, hs, hl, hg, and_self,
    ite_true, hlen, Nat.add_assoc]

private theorem ops_steps {raw r : Bytes} : ∀ {ops : List Op} {P : ℕ} {st : List Wd} {m : Mem}
    {f t X G : ℕ} {ys : List Wd} {u : Mem} {fee top : ℕ},
    raw.drop P = ops.flatMap Op.encode ++ r →
    (∀ o ∈ ops, o.tag < 256 ∧ o.tag ≠ 86 ∧ o.tag ≠ 87 ∧ o.tag ≠ 243 ∧ o.tag ≠ 253 ∧
      o.imm < 256^o.width) →
    ops.foldlM (step H c) ⟨st, m, f, t⟩ = some ⟨ys, u, fee, top⟩ →
    st.length + ops.length ≤ 1024 → t ≤ X → fee - f + expand X (max X top) ≤ G →
    Steps raw H c ⟨P, st, m, X, G⟩ ⟨P + (ops.flatMap Op.encode).length, ys, u, max X top,
      G - (fee - f + expand X (max X top))⟩
  | [], P, st, m, f, t, X, G, ys, u, fee, top, _, _, run, _, ht, _ => by
    cases run
    have e : (⟨P + (List.flatMap Op.encode ([] : List Op)).length, st, m, max X t,
        G - (f - f + expand X (max X t))⟩ : Cfg) = ⟨P, st, m, X, G⟩ := by
      simp [expand, Nat.max_eq_left ht]
    rw [e]
    exact .refl _
  | o :: os, P, st, m, f, t, X, G, ys, u, fee, top, lay, formed, run, depth, ht, hg => by
    simp only [List.foldlM_cons] at run
    rcases e : step H c ⟨st, m, f, t⟩ o with _ | s1 <;> rw [e] at run
    · cases run
    obtain ⟨r0, hs, rfl⟩ := step_split e
    obtain ⟨hcost, htop⟩ := fold_mono run
    dsimp only at hcost htop
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := formed o (by simp)
    rw [List.flatMap_cons, List.append_assoc] at lay
    have hl := (step_shape hs).1
    simp only [List.length_cons] at depth
    have m1 := memCost_mono (le_max_left X r0.top)
    have m2 := memCost_mono (show max X r0.top ≤ max X top by omega)
    have hM : max (max X r0.top) top = max X top := by omega
    simp only [expand] at hg
    have step1 := exec1_plain (X := X) (G := G) lay t1 t6 t2 t3 t4 t5 hs (by omega)
      (by simp only [expand]; omega)
    have rest := ops_steps (drop_after lay) (fun o' ho' => formed o' (by simp [ho'])) run
      (by omega) (by omega) (X := max X r0.top) (G := G - (r0.cost + expand X (max X r0.top)))
      (by simp only [expand, hM]; omega)
    have e2 : (⟨P + o.encode.length + (os.flatMap Op.encode).length, ys, u,
        max (max X r0.top) top, G - (r0.cost + expand X (max X r0.top)) -
          (fee - (f + r0.cost) + expand (max X r0.top) (max (max X r0.top) top))⟩ : Cfg) =
        ⟨P + (o.encode ++ os.flatMap Op.encode).length, ys, u, max X top,
          G - (fee - f + expand X (max X top))⟩ := by
      simp only [List.length_append, hM, expand, Cfg.mk.injEq, true_and]
      omega
    rw [List.flatMap_cons, ← e2]
    exact .next step1 rest

private theorem body_steps {xs : List Segment} {raw : Bytes} {cap pc T G : ℕ} {st ys : List Wd}
    {m u : Mem} {b : Block} {fee top : ℕ} (lay : Laid xs raw)
    (body : Body (assemble xs) H c cap pc st m b ys u fee top) (hT : T ≤ cap)
    (hG : fee + memCost cap ≤ G + memCost T) :
    ∃ r, raw.drop (pc + (b.ops.flatMap Op.encode).length) = UInt8.ofNat b.exit :: r ∧
      pc + (b.ops.flatMap Op.encode).length + 1 = pc + b.encode.length ∧
      Steps raw H c ⟨pc, st, m, T, G⟩ ⟨pc + (b.ops.flatMap Op.encode).length, ys, u, max T top,
        G - (fee + expand T (max T top))⟩ ∧
      max T top ≤ cap ∧ G - (fee + expand T (max T top)) + memCost (max T top) + fee = G + memCost T := by
  obtain ⟨hb, r, hr⟩ := lay.fetch body.fetch
  obtain ⟨hops, -⟩ := formed_parts hb
  rw [Block.encode, List.append_assoc] at hr
  have hM : max T top ≤ cap := by have := body.fits; omega
  have m1 := memCost_mono (le_max_left T top)
  have m2 := memCost_mono hM
  refine ⟨r, drop_after hr, by simp [Block.encode]; omega, ?_, hM, by simp only [expand]; omega⟩
  have := ops_steps (X := T) (G := G) hr hops body.exec (by have := body.depth; omega) (Nat.zero_le _)
    (by simp only [expand]; omega)
  simpa using this

private theorem exit_byte {raw r : Bytes} {P k : ℕ} (h : raw.drop P = UInt8.ofNat k :: r) (hk : k ∈ [86, 87, 243, 253]) :
    opAt raw P = k := opAt_of h (by simp at hk; omega)

/-! ### Certificates -/

/-- A `Runs` certificate over laid-out segments yields an instruction-level execution of the
bytes that returns the certified output, from any gas covering the credit and memory up to `cap`. -/
theorem exec_of_runs {xs : List Segment} {raw : Bytes} {cap : ℕ} {out : Bytes} {pc : ℕ} {st : List Wd}
    {m : Mem} {credit : ℕ} (lay : Laid xs raw) (run : Runs (assemble xs) H c cap out pc st m credit) :
    ∀ {T G : ℕ}, T ≤ cap → credit + memCost cap ≤ G + memCost T →
      Exec raw H c ⟨pc, st, m, T, G⟩ (.ret out) := by
  induction run with
  | @jump pc st m gas b xs' u fee top d rest body exit dest paid _ ih =>
    intro T G hT hG
    obtain ⟨r, hr, -, steps, hM, hG'⟩ := body_steps (G := G) lay body hT (by omega)
    have mM := memCost_mono hM
    have mM := memCost_mono hM
    rw [exit] at hr
    refine steps.exec (.next ?_ (ih hM (G := G - (fee + expand T (max T top)) - 8) (by omega)))
    simp only [exec1, exit_byte hr (by simp), ite_true, lay.dest dest, true_and]
    rw [ite_eq_left (by omega)]
  | @branch pc st m gas b xs' u fee top d v rest body exit dest paid _ ih =>
    intro T G hT hG
    obtain ⟨r, hr, hlen, steps, hM, hG'⟩ := body_steps (G := G) lay body hT (by omega)
    have mM := memCost_mono hM
    rw [exit] at hr
    refine steps.exec (.next ?_ (ih hM (G := G - (fee + expand T (max T top)) - 10) (by omega)))
    simp only [exec1, exit_byte hr (by simp), ite_true, show (87 : ℕ) ≠ 86 by decide, ite_false,
      hlen]
    rw [ite_eq_left ⟨fun hv => lay.dest (dest hv), by omega⟩]
  | @ret pc st m gas b xs' u fee top a n body exit fits paid result =>
    intro T G hT hG
    obtain ⟨r, hr, -, steps, hM, hG'⟩ := body_steps (G := G) lay body hT (by omega)
    have mM := memCost_mono hM
    rw [exit] at hr
    refine steps.exec (.halt ?_)
    have ht : (if n = 0 then max T top else max (max T top) (a.toNat + n.toNat)) ≤ cap := by
      split
      · omega
      · rcases fits with h0 | h0
        · contradiction
        · omega
    have := memCost_mono ht
    have := memCost_mono (show max T top ≤ (if n = 0 then max T top else
      max (max T top) (a.toNat + n.toNat)) by split <;> omega)
    simp only [exec1, exit_byte hr (by simp), show (243 : ℕ) ≠ 86 by decide,
      show (243 : ℕ) ≠ 87 by decide, true_or, ite_false, ite_true, result]
    rw [ite_eq_left (by simp only [expand]; omega)]

/-- A `Rejects` certificate yields an instruction-level execution of the deployed bytes that
reverts with empty output. -/
theorem exec_of_rejects {pc : ℕ} {st : List Wd} {m : Mem} {credit : ℕ}
    (rej : Rejects H c pc st m credit) :
    ∀ {T G : ℕ}, Empty m → T ≤ 950 → credit + memCost 950 ≤ G + memCost T →
      Exec runtime H c ⟨pc, st, m, T, G⟩ (.revert []) := by
  have lay : Laid image runtime := .of_encodes runtime_encoded
  induction rej with
  | @branch pc st m gas b xs' u fee top d v rest body exit dest paid _ ih =>
    intro T G hm hT hG
    obtain ⟨r, hr, hlen, steps, hM, hG'⟩ := body_steps (G := G) lay body hT (by omega)
    have mM := memCost_mono hM
    rw [exit] at hr
    refine steps.exec (.next ?_ (ih (fold_empty body.exec hm) hM
      (G := G - (fee + expand T (max T top)) - 10) (by omega)))
    simp only [exec1, exit_byte hr (by simp), ite_true, show (87 : ℕ) ≠ 86 by decide, ite_false,
      hlen]
    rw [ite_eq_left ⟨fun hv => lay.dest (dest hv), by omega⟩]
  | @revert pc st m gas b xs' u fee top body exit paid =>
    intro T G hm hT hG
    obtain ⟨r, hr, -, steps, hM, hG'⟩ := body_steps (G := G) lay body hT (by omega)
    have mM := memCost_mono hM
    rw [exit] at hr
    refine steps.exec (.halt ?_)
    simp only [exec1, exit_byte hr (by simp), show (253 : ℕ) ≠ 86 by decide,
      show (253 : ℕ) ≠ 87 by decide, show (253 : ℕ) ≠ 243 by decide, or_true, ite_false,
      ite_true, expand, Nat.sub_self, Nat.zero_le]
    have hu : u 0 0 = [] := fold_empty body.exec hm 0
    change some (Out.halt (.revert (u 0 0))) = _
    rw [hu]

/-! ### Frame entry -/

/-- Every `Returns` certificate is an execution of the encoded bytes that returns `out`. -/
theorem returns_exec {xs : List Segment} {raw : Bytes} {gas : ℕ} {out : Bytes}
    (enc : Encodes xs raw) (h : Returns xs H c gas out) : Exec raw H c (start gas) (.ret out) := by
  obtain ⟨cap, credit, hg, run⟩ := h
  exact exec_of_runs (.of_encodes enc) run (Nat.zero_le _) (by omega)

/-- The halting result of the encoded bytes is the certified output, and nothing else. -/
theorem returns_unique {xs : List Segment} {raw : Bytes} {gas : ℕ} {out : Bytes}
    (enc : Encodes xs raw) (h : Returns xs H c gas out) (r : Halt) :
    Exec raw H c (start gas) r ↔ r = .ret out :=
  ⟨fun e => e.deterministic (returns_exec enc h), fun e => e ▸ returns_exec enc h⟩

/-- A rejection certificate from frame entry, with gas for its credit and memory up to the run's
bound, is an execution of the deployed bytes that reverts with empty output. -/
theorem rejects_exec {gas credit : ℕ} (h : Rejects H c 0 [] zero credit)
    (hg : credit + memCost 950 ≤ gas) : Exec runtime H c (start gas) (.revert []) :=
  exec_of_rejects h (fun _ => rfl) (Nat.zero_le _) (by omega)

theorem rejects_unique {gas credit : ℕ} (h : Rejects H c 0 [] zero credit)
    (hg : credit + memCost 950 ≤ gas) (r : Halt) :
    Exec runtime H c (start gas) r ↔ r = .revert [] :=
  ⟨fun e => e.deterministic (rejects_exec h hg), fun e => e ▸ rejects_exec h hg⟩

end SmallStep
end leanSphincs.Evm
