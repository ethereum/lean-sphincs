module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

/-- Fixed offsets for `verify(bytes,bytes,bytes)`. Each 40-byte argument
is followed by 24 bytes supplied verbatim. `extra` may include final padding. -/
def callDataWithPadding (pk msg sig extra padPk padMsg : Bytes) : Input :=
  ⟨[0xde,0x8f,0x50,0xa1] ++ (be 32 96 ++ (be 32 192 ++ (be 32 288 ++
    (be 32 pk.length ++ (pk ++ (padPk ++
    (be 32 msg.length ++ (msg ++ (padMsg ++
    (be 32 sig.length ++ (sig ++ extra))))))))))), 0⟩

/-- The standard encoding with zero padding after the public key and message. -/
def callData (pk msg sig extra : Bytes) : Input :=
  callDataWithPadding pk msg sig extra (List.replicate 24 0) (List.replicate 24 0)

private theorem selector {b rest : Bytes}
    (layout : b = [0xde,0x8f,0x50,0xa1] ++ (be 32 96 ++ rest)) :
    load b 0 >>> 224 = 0xde8f50a1 ∧ b.drop 4 = be 32 96 ++ rest := by
  subst b
  refine ⟨?_, by rfl⟩
  rw [← List.append_assoc, load, List.drop_zero,
    List.take_append_of_le_length (by simp [length_be]),
    (List.replicate_eq_nil_iff _).mpr (by simp [length_be]; omega), List.append_nil]
  decide +kernel

private theorem read_word {b rest : Bytes} {i x : ℕ}
    (layout : b.drop i = be 32 x ++ rest) :
    load b i = BitVec.ofNat 256 x ∧ b.drop (i + 32) = rest := by
  constructor
  · rw [load, layout, List.take_left' (length_be _ _), List.length_append, length_be,
      (List.replicate_eq_nil_iff _).mpr (by omega), List.append_nil, word, toNat_be]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 256 ^ 32 = 2 ^ 256 by rfl, Nat.mod_mod])
  · rw [← List.drop_drop, layout, List.drop_left' (length_be _ _)]

private theorem bytes_load (b : Bytes) (i : ℕ) (fit : i + 32 ≤ b.length) :
    bytes (load b i) = (b.drop i).take 32 := by
  rw [load, List.length_drop, (List.replicate_eq_nil_iff _).mpr (by omega),
    List.append_nil, bytes_word _ (by rw [List.length_take, List.length_drop]; omega)]

/-- The key is read in two 20-byte pieces, the message in 32 and 8 bytes. -/
private theorem read_pair {b arg pad rest : Bytes} {i : ℕ} (x y : ℕ)
    (hx : x ≤ 32) (hy : y ≤ 32) (hxy : x + y = 40) (len : arg.length = 40)
    (padding : pad.length = 24) (layout : b.drop i = arg ++ (pad ++ rest)) :
    (bytes (load b i)).take x ++ (bytes (load b (i + x))).take y = arg ∧
      b.drop (i + 64) = rest := by
  have size := congrArg List.length layout
  simp only [List.length_drop, List.length_append, padding, len] at size
  constructor
  · rw [bytes_load _ _ (by omega), bytes_load _ _ (by omega), List.take_take,
      List.take_take, Nat.min_eq_left hx, Nat.min_eq_left hy, ← List.drop_drop,
      ← List.take_add, hxy, layout, List.take_left' len]
  · rw [← List.drop_drop, layout, ← List.append_assoc,
      List.drop_left' (by rw [List.length_append, len, padding])]

theorem callDataWithPadding_ok (pk msg sig extra padPk padMsg : Bytes)
    (hp : pk.length = 40) (hm : msg.length = 40) (hs : sig.length = 6772)
    (hpp : padPk.length = 24) (hpm : padMsg.length = 24) :
    let c := callDataWithPadding pk msg sig extra padPk padMsg
    c.value = 0 ∧ c.data.length = 7096 + extra.length ∧ load c.data 0 >>> 224 = 0xde8f50a1 ∧
    load c.data 4 = 96 ∧ load c.data 36 = 192 ∧ load c.data 68 = 288 ∧
    load c.data 100 = 40 ∧ load c.data 196 = 40 ∧ load c.data 292 = 6772 ∧
    high (load c.data 132) ++ high (load c.data 152) = pk ∧
    bytes (load c.data 228) ++ (bytes (load c.data 260)).take 8 = msg ∧
    (c.data.drop 324).take 6772 = sig := by
  let c := callDataWithPadding pk msg sig extra padPk padMsg
  obtain ⟨sel, d4⟩ := selector (b := c.data) (by rfl)
  obtain ⟨p, d36⟩ := read_word d4
  obtain ⟨m, d68⟩ := read_word d36
  obtain ⟨s, d100⟩ := read_word d68
  obtain ⟨lp, d132⟩ := read_word d100
  obtain ⟨key, d196⟩ := read_pair 20 20 (by decide) (by decide) rfl hp hpp d132
  obtain ⟨lm, d228⟩ := read_word d196
  obtain ⟨message, d292⟩ := read_pair 32 8 (by decide) (by decide) rfl hm hpm d228
  obtain ⟨ls, d324⟩ := read_word d292
  rw [hp] at lp
  rw [hm] at lm
  rw [hs] at ls
  rw [List.take_of_length_le (by rw [length_bytes])] at message
  refine ⟨rfl, ?_, sel, p, m, s, lp, lm, ls, key, message, ?_⟩
  · simp only [callDataWithPadding, List.length_append, List.length_cons, List.length_nil,
      length_be, hpp, hpm, hp, hm, hs]
    omega
  · exact (congrArg (List.take 6772) d324).trans (List.take_left' hs)

theorem callData_ok (pk msg sig extra : Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) :
    let c := callData pk msg sig extra
    c.value = 0 ∧ c.data.length = 7096 + extra.length ∧ load c.data 0 >>> 224 = 0xde8f50a1 ∧
    load c.data 4 = 96 ∧ load c.data 36 = 192 ∧ load c.data 68 = 288 ∧
    load c.data 100 = 40 ∧ load c.data 196 = 40 ∧ load c.data 292 = 6772 ∧
    high (load c.data 132) ++ high (load c.data 152) = pk ∧
    bytes (load c.data 228) ++ (bytes (load c.data 260)).take 8 = msg ∧
    (c.data.drop 324).take 6772 = sig :=
  callDataWithPadding_ok pk msg sig extra (List.replicate 24 0) (List.replicate 24 0)
    hp hm hs List.length_replicate List.length_replicate

/-- In-bounds signature reads agree with the extracted bytes, even for a
20-byte read whose EVM word extends past the end of the signature. -/
theorem data_of_size (c : Input) (size : 7096 ≤ c.data.length) :
    Data c ((c.data.drop 324).take 6772) := by
  constructor
  · rw [List.length_take, List.length_drop]; omega
  · intro i hi
    unfold load
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    simp only [List.length_take, List.length_drop]
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]
  · intro i hi
    rw [high_load _ _ (by omega), List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]
  · intro i n hi
    rw [slice, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
      (List.replicate_eq_nil_iff _).mpr (by omega), List.append_nil]

end leanSphincs.Evm.Geas
