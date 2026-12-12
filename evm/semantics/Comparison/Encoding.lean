module

public import Comparison.Local

@[expose] public section
namespace Comparison
open leanSphincs leanSphincs.Evm

private def boundary (tag : Nat) := [86,87,243,253,254].contains tag

private theorem byte_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (e : UInt8.ofNat a = UInt8.ofNat b) : a = b := by
  have h := congrArg UInt8.toNat e
  simpa only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

private theorem exit_lt {n : Nat} (h : boundary n = true) : n < 256 := by
  simp [boundary] at h
  omega

private theorem head_op {o : Op} (h : o.tag < 256 ∧ boundary o.tag = false ∧ o.imm < 256^o.width)
    {r : Spec.Bytes} (e : o.encode ++ r = code) :
    o = ⟨0x60,4⟩ ∧ r = [0x56,0x5f,0x5b,0x5f,0x5f,0xf3,0xfe] := by
  rcases o with ⟨t,v⟩
  change UInt8.ofNat t :: _ = _ :: _ at e
  have ht := byte_inj (a := t) (b := 96) h.1 (by decide) (List.cons.inj e).1
  subst t
  have hv : v < 256 := h.2.2
  change (96 : UInt8) :: (Spec.be 1 v ++ r) = _ at e
  rw [show Spec.be 1 v = [UInt8.ofNat v] by simp [Spec.be, List.range_succ, Nat.toUInt8]] at e
  have ev := List.cons.inj (List.cons.inj e).2
  have eq := byte_inj (b := 4) hv (by decide) ev.1
  exact ⟨by rw [eq], ev.2⟩

private theorem first {b : Block} {r : Spec.Bytes} (hb : wellFormed b = true)
    (e : b.encode ++ r = code) : b = entry ∧ r = [0x5f,0x5b,0x5f,0x5f,0xf3,0xfe] := by
  rcases b with ⟨ops,k⟩
  have hk : boundary k = true := (Bool.and_eq_true_iff.mp hb).2
  have ok : ∀ o ∈ ops, o.tag < 256 ∧ boundary o.tag = false ∧ o.imm < 256^o.width := by
    have a := (Bool.and_eq_true_iff.mp hb).1
    simpa only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      boundary, and_assoc] using a
  cases ops with
  | nil =>
    change UInt8.ofNat k :: r = _ at e
    have he := byte_inj (b := 96) (exit_lt hk) (by decide) (List.cons.inj e).1
    subst k
    contradiction
  | cons o ops =>
    simp only [Block.encode, List.flatMap_cons, List.append_assoc] at e
    obtain ⟨rfl, t⟩ := head_op (ok o (by simp)) e
    cases ops with
    | nil =>
      change UInt8.ofNat k :: r = _ at t
      have he := byte_inj (b := 86) (exit_lt hk) (by decide) (List.cons.inj t).1
      subst k
      exact ⟨rfl, (List.cons.inj t).2⟩
    | cons x xs =>
      have ox := ok x (by simp)
      change UInt8.ofNat x.tag :: _ = _ at t
      have he := byte_inj (b := 86) ox.1 (by decide) (List.cons.inj t).1
      have hf := ox.2.1
      rw [he] at hf
      contradiction

private theorem no_entry_one (xs : List Segment) (suffix : Spec.Bytes)
    (valid : (xs.all fun s => wellFormed s.block) = true)
    (raw : xs.flatMap (fun s => s.block.encode) ++ suffix = [0x5f,0x5b,0x5f,0x5f,0xf3,0xfe]) :
    assemble xs 1 = none := by
  cases xs with
  | nil => rfl
  | cons s ss =>
    have good := (Bool.and_eq_true_iff.mp valid).1
    have hs : 1 < s.size := by
      rw [← s.checked]
      rcases s with ⟨⟨ops,k⟩,len,chk⟩
      cases ops with
      | nil =>
        change UInt8.ofNat k :: _ = _ at raw
        have hx : boundary k = true := (Bool.and_eq_true_iff.mp good).2
        have he := byte_inj (b := 95) (exit_lt hx) (by decide) (List.cons.inj raw).1
        subst k
        contradiction
      | cons o os => simp [Block.encode, Op.encode]
    simp [assemble, hs]

/-- A different partition into `Segment`s cannot rescue the execution: pc 3 is
PUSH0, which cannot terminate a well-formed block immediately before pc 4. -/
theorem no_encoding_returns {xs : List Segment} (h : Encodes xs code)
    (H : Spec.Hashes Id) (c : Input) (g : Nat) (out : Spec.Bytes) : ¬ Returns xs H c g out := by
  obtain ⟨good, last, suffix, raw⟩ := h
  cases xs with
  | nil => contradiction
  | cons s ss =>
    have hg := Bool.and_eq_true_iff.mp good
    rw [List.flatMap_cons, List.append_assoc] at raw
    have ⟨start, rest⟩ := first hg.1 raw.symm
    have size : s.size = 3 := s.checked.symm.trans (by rw [start]; rfl)
    have hf : assemble (s :: ss) 0 = some entry := by simp [assemble, start]
    have hole : assemble (s :: ss) 4 = none := by
      rw [assemble, size]
      exact no_entry_one ss suffix hg.2 rest
    rintro ⟨_, _, _, run⟩
    cases run with
    | jump body _ dest _ _ =>
      have hb := Option.some.inj (hf.symm.trans body.fetch)
      subst_vars
      have ex := body.exec
      change some (State.mk [4] zero 3 0) = _ at ex
      cases ex
      obtain ⟨b, fetch, _⟩ := dest
      cases hole.symm.trans fetch
    | branch body exit _ _ _ | ret body exit _ _ _ =>
      have hb := Option.some.inj (hf.symm.trans body.fetch)
      rw [← hb] at exit
      contradiction

/-- Normal return observations even if the local proof can choose any valid
segmentation of the raw program, not just the one used by the disassembler. -/
def localReturns : Observation := fun raw g out =>
  ∃ xs, Encodes xs raw ∧ Returns xs concrete ⟨[],0⟩ g out

theorem local_rejects : ¬ accepts localReturns := by
  rintro ⟨xs, h, ret⟩
  exact no_encoding_returns h _ _ _ _ ret

def Agrees (external : Observation) : Prop :=
  ∀ raw, (∃ xs, Encodes xs raw) → ∀ g out, localReturns raw g out ↔ external raw g out

theorem not_agrees {external : Observation} (h : accepts external) : ¬ Agrees external :=
  fun agree => local_rejects ((agree code ⟨segments, encoded⟩ gas []).mpr h)

end Comparison
