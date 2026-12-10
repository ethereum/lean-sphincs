import Evm.Proof.Mem

/-! Simp lemmas for running the verifier's Yul symbolically. -/

namespace leanSphincs.Evm

@[simp] theorem State.write_env (s : State) (p : ℕ) (b : Bytes) : (s.write p b).env = s.env := rfl
@[simp] theorem State.set_mem (s : State) (x : ℕ) (v : Word) : (s.set x v).mem = s.mem := rfl
@[simp] theorem State.set_env_self (s : State) (x : ℕ) (v : Word) : (s.set x v).env x = v := by simp [State.set]
@[simp] theorem State.set_env_ne (s : State) {x y : ℕ} (v : Word) (h : y ≠ x) :
    (s.set x v).env y = s.env y := by simp [State.set, h]
@[simp] theorem State.read_set (s : State) (x : ℕ) (v : Word) (p n : ℕ) : (s.set x v).read p n = s.read p n := rfl
@[simp] theorem State.read_zero' (s : State) (p : ℕ) : s.read p 0 = [] := rfl

@[simp] theorem Ctx.cd_length (c : Ctx) (p n : ℕ) : (c.cd p n).length = n := by simp [Ctx.cd]

@[simp] theorem Word.bytes_length (v : Word) : v.bytes.length = 32 := by simp [Word.bytes, Spec.be]

@[simp] theorem Word.bytes_take (v : Word) : v.bytes.take 32 = v.bytes :=
  List.take_of_length_le (by simp)
@[simp] theorem Ctx.cd_take (c : Ctx) (p n : ℕ) : (c.cd p n).take n = c.cd p n :=
  List.take_of_length_le (by simp)

theorem Ctx.cd_take_le (c : Ctx) (p : ℕ) {m n : ℕ} (h : m ≤ n) : (c.cd p n).take m = c.cd p m := by
  simp [Ctx.cd, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- The comparisons of `chain`: a word against a multiple of `2^252` is its top nibble against the
multiple. -/
theorem lt_top_nibble (d : Word) (C : ℕ) (hC : C % 2 ^ 252 = 0) :
    d.toNat < C ↔ d.toNat / 2 ^ 252 < C / 2 ^ 252 := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hC
  rw [Nat.mul_div_cancel_left _ (by positivity), mul_comm, Nat.div_lt_iff_lt_mul (by positivity)]

/-! ### Words and the spec's byte encodings -/

theorem toNat_concat (l : Bytes) (b : UInt8) : Spec.toNat (l ++ [b]) = 256 * Spec.toNat l + b.toNat := by
  simp [Spec.toNat]

theorem toNat_lt (l : Bytes) : Spec.toNat l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [Spec.toNat]
  | append_singleton l b ih =>
    rw [toNat_concat, List.length_append, List.length_singleton, pow_succ]
    have := b.toNat_lt; omega

theorem be_succ (n x : ℕ) : Spec.be (n + 1) x = Spec.be n (x / 256) ++ [x.toUInt8] := by
  simp only [Spec.be, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse,
    List.map_map]
  congr 2
  · apply List.map_congr_left; intro i _; simp [pow_succ, Nat.div_div_eq_div_mul, mul_comm]
  · simp

theorem be_toNat (l : Bytes) : Spec.be l.length (Spec.toNat l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, be_succ, toNat_concat]
    have hb := b.toNat_lt
    have h1 : (256 * Spec.toNat l + b.toNat) / 256 = Spec.toNat l := by omega
    rw [h1, ih]
    congr 2
    apply UInt8.toNat_inj.1
    simp

/-- The word of 32 bytes has these bytes. -/
theorem ofBytes_bytes (b : Bytes) (hb : b.length = 32) : (ofBytes b).bytes = b := by
  have h := toNat_lt b
  rw [hb] at h
  simp only [ofBytes, Word.bytes, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa using h), ← hb, be_toNat]

end leanSphincs.Evm
