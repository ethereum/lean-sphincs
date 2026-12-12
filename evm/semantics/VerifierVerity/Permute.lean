import VerifierVerity.PermuteTrace
import VerifierVerity.PermuteTape
import Comparison.HashPerm

/-!
# Verity's Keccak-f[1600] circuit and the local permutation

`permute_eq` shows that `KeccakEngine.keccakF1600`, the unrolled straight-line circuit behind
Verity's executable Keccak-256, computes the local `keccakF1600` on the lanes of every state.

Each of the 24 segments of the circuit is checked by the kernel against `symRnd`, the terms of a
round over the 25 lanes it reads (`allOk`, by `seg_sound`); `symRnd` evaluates to EthLib's round
(`symRnd_eval`), which is the local round (`Comparison.Hash.round_toState`).
-/

namespace Comparison.Ve
open leanSphincs leanSphincs.Keccak Model Comparison.Hash
open EthLib.Cryptography.Hash.Keccak (State rotl theta rho pi chi)
open KeccakEngine (Instr kernelEvalInstr)

/-- The lanes of a local state, as the circuit's tape holds them. -/
def lanes (v : KeccakState) : Array (BitVec 64) := v.toArray.map UInt64.toBitVec

/-! ### A round as terms -/

/-- A round with the round constant `rc` on the lanes `Sym.var 0` to `Sym.var 24`, in the order of
the circuit's instructions. -/
def symRnd (rc : BitVec 64) : List Sym :=
  let c0 := (((((Sym.var 0).xor (.var 5)).xor (.var 10)).xor (.var 15)).xor (.var 20))
  let c1 := (((((Sym.var 1).xor (.var 6)).xor (.var 11)).xor (.var 16)).xor (.var 21))
  let c2 := (((((Sym.var 2).xor (.var 7)).xor (.var 12)).xor (.var 17)).xor (.var 22))
  let c3 := (((((Sym.var 3).xor (.var 8)).xor (.var 13)).xor (.var 18)).xor (.var 23))
  let c4 := (((((Sym.var 4).xor (.var 9)).xor (.var 14)).xor (.var 19)).xor (.var 24))
  let d0 := c4.xor (c1.rotl 1)
  let d1 := c0.xor (c2.rotl 1)
  let d2 := c1.xor (c3.rotl 1)
  let d3 := c2.xor (c4.rotl 1)
  let d4 := c3.xor (c0.rotl 1)
  let t0 := (Sym.var 0).xor d0
  let t1 := (Sym.var 1).xor d1
  let t2 := (Sym.var 2).xor d2
  let t3 := (Sym.var 3).xor d3
  let t4 := (Sym.var 4).xor d4
  let t5 := (Sym.var 5).xor d0
  let t6 := (Sym.var 6).xor d1
  let t7 := (Sym.var 7).xor d2
  let t8 := (Sym.var 8).xor d3
  let t9 := (Sym.var 9).xor d4
  let t10 := (Sym.var 10).xor d0
  let t11 := (Sym.var 11).xor d1
  let t12 := (Sym.var 12).xor d2
  let t13 := (Sym.var 13).xor d3
  let t14 := (Sym.var 14).xor d4
  let t15 := (Sym.var 15).xor d0
  let t16 := (Sym.var 16).xor d1
  let t17 := (Sym.var 17).xor d2
  let t18 := (Sym.var 18).xor d3
  let t19 := (Sym.var 19).xor d4
  let t20 := (Sym.var 20).xor d0
  let t21 := (Sym.var 21).xor d1
  let t22 := (Sym.var 22).xor d2
  let t23 := (Sym.var 23).xor d3
  let t24 := (Sym.var 24).xor d4
  let b0 := t0
  let b1 := t6.rotl 44
  let b2 := t12.rotl 43
  let b3 := t18.rotl 21
  let b4 := t24.rotl 14
  let b5 := t3.rotl 28
  let b6 := t9.rotl 20
  let b7 := t10.rotl 3
  let b8 := t16.rotl 45
  let b9 := t22.rotl 61
  let b10 := t1.rotl 1
  let b11 := t7.rotl 6
  let b12 := t13.rotl 25
  let b13 := t19.rotl 8
  let b14 := t20.rotl 18
  let b15 := t4.rotl 27
  let b16 := t5.rotl 36
  let b17 := t11.rotl 10
  let b18 := t17.rotl 15
  let b19 := t23.rotl 56
  let b20 := t2.rotl 62
  let b21 := t8.rotl 55
  let b22 := t14.rotl 39
  let b23 := t15.rotl 41
  let b24 := t21.rotl 2
  [(b0.xor (b1.not.and b2)).xorc rc,
   b1.xor (b2.not.and b3),
   b2.xor (b3.not.and b4),
   b3.xor (b4.not.and b0),
   b4.xor (b0.not.and b1),
   b5.xor (b6.not.and b7),
   b6.xor (b7.not.and b8),
   b7.xor (b8.not.and b9),
   b8.xor (b9.not.and b5),
   b9.xor (b5.not.and b6),
   b10.xor (b11.not.and b12),
   b11.xor (b12.not.and b13),
   b12.xor (b13.not.and b14),
   b13.xor (b14.not.and b10),
   b14.xor (b10.not.and b11),
   b15.xor (b16.not.and b17),
   b16.xor (b17.not.and b18),
   b17.xor (b18.not.and b19),
   b18.xor (b19.not.and b15),
   b19.xor (b15.not.and b16),
   b20.xor (b21.not.and b22),
   b21.xor (b22.not.and b23),
   b22.xor (b23.not.and b24),
   b23.xor (b24.not.and b20),
   b24.xor (b20.not.and b21)]

def bvs (s : State) : List (BitVec 64) :=
  [s.a0.toBitVec, s.a1.toBitVec, s.a2.toBitVec, s.a3.toBitVec, s.a4.toBitVec, s.a5.toBitVec,
   s.a6.toBitVec, s.a7.toBitVec, s.a8.toBitVec, s.a9.toBitVec, s.a10.toBitVec, s.a11.toBitVec,
   s.a12.toBitVec, s.a13.toBitVec, s.a14.toBitVec, s.a15.toBitVec, s.a16.toBitVec,
   s.a17.toBitVec, s.a18.toBitVec, s.a19.toBitVec, s.a20.toBitVec, s.a21.toBitVec,
   s.a22.toBitVec, s.a23.toBitVec, s.a24.toBitVec]

theorem rotl_zero (v : UInt64) : rotl v 0 = v :=
  (rot_eq_rotl v 0 (by decide)).symm.trans (by simp only [rot, ↓reduceIte])

theorem rotl_bv (v n : UInt64) (h0 : n ≠ 0) (h : n.toNat < 64) :
    (rotl v n).toBitVec = v.toBitVec.rotateLeft n.toNat := by
  have h0 : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with hz | hz
    · exact absurd (UInt64.toNat_inj.mp (by rw [hz]; rfl)) h0
    · exact hz
  rw [rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.rotateLeft_def, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  congr 2
  simp only [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_sub,
    show (64 : BitVec 64).toNat = 64 from rfl, show (64 : UInt64).toNat = 64 from rfl]
  omega

theorem symRnd_eval (rc : UInt64) (s : State) :
    (symRnd rc.toBitVec).map (Sym.eval (bvs s)) = bvs (rnd rc s) := by
  cases s
  simp (disch := decide) only [symRnd, bvs, rnd, theta, rho, pi, chi, List.map_cons, List.map_nil,
    Sym.eval, List.getD_cons_succ, List.getD_cons_zero, rotl_zero, rotl_bv, UInt64.reduceToNat,
    UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not]

theorem lanes_toList (a : KeccakState) : (lanes a).toList = bvs (toState a) := by
  apply List.ext_getElem (by simp [lanes, bvs])
  intro i h _
  simp only [lanes, Array.toList_map, List.length_map, Array.length_toList, Vector.size_toArray] at h
  simp only [lanes, bvs, toState]
  interval_cases i <;> simp [lane_eq _ _ h]

theorem symRnd_round (rc : UInt64) (a : KeccakState) :
    (symRnd rc.toBitVec).map (Sym.eval (lanes a).toList) = (lanes (Keccak.round a rc)).toList := by
  rw [lanes_toList, symRnd_eval, ← round_toState, lanes_toList]

/-! ### The circuit, segment by segment -/

/-- Where a round leaves its lanes, from the first address it writes. -/
def offs : List Nat :=
  [154, 96, 111, 126, 141, 84, 99, 114, 129, 144, 87, 102, 117, 132, 147, 90, 105, 120, 135, 150,
   93, 108, 123, 138, 153]

/-- The addresses of the lanes before round `r`. -/
def vpos : Nat → List Nat
  | 0 => List.range 25
  | r + 1 => offs.map (· + (25 + 155 * r))

open KeccakEngine in
def rounds : List (Array Instr) :=
  [sha3_round_0, sha3_round_1, sha3_round_2, sha3_round_3, sha3_round_4, sha3_round_5,
   sha3_round_6, sha3_round_7, sha3_round_8, sha3_round_9, sha3_round_10, sha3_round_11,
   sha3_round_12, sha3_round_13, sha3_round_14, sha3_round_15, sha3_round_16, sha3_round_17,
   sha3_round_18, sha3_round_19, sha3_round_20, sha3_round_21, sha3_round_22, sha3_round_23]

/-- Segments `cs`, from round `r`, each of 155 instructions and computing a round on the lanes
before it with the round constants `rcs`. -/
def allOk : Nat → List (Array Instr) → List UInt64 → Bool
  | r, c :: cs, rc :: rcs =>
    c.size == 155 && segOk c (25 + 155 * r) (vpos r) (vpos (r + 1)) (symRnd rc.toBitVec) &&
      allOk (r + 1) cs rcs
  | _, [], [] => true
  | _, _, _ => false

theorem allOk_rounds : allOk 0 rounds keccakRC = true := by decide +kernel

/-- A run of segments. -/
def runs (m : Array (BitVec 64)) (cs : List (Array Instr)) : Array (BitVec 64) :=
  cs.foldl (fun m c => c.foldl kernelEvalInstr m) m

theorem runs_sound : ∀ (cs : List (Array Instr)) (rcs : List UInt64) (r : Nat)
    (m : Array (BitVec 64)) (a : KeccakState), allOk r cs rcs = true → m.size = 25 + 155 * r →
    (vpos r).map (m.getD · 0) = (lanes a).toList →
    (vpos (r + cs.length)).map ((runs m cs).getD · 0) = (lanes (rcs.foldl Keccak.round a)).toList
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, _, ok, _, _ => nomatch ok
  | _ :: _, [], _, _, _, ok, _, _ => nomatch ok
  | c :: cs, rc :: rcs, r, m, a, ok, hs, h => by
    simp only [allOk, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨hsz, hseg⟩, hrest⟩ := ok
    obtain ⟨hs', hv⟩ := seg_sound hseg hs
    rw [h, symRnd_round] at hv
    have := runs_sound cs rcs (r + 1) _ (Keccak.round a rc) hrest
      (by rw [hs', hsz, Nat.mul_succ, Nat.add_assoc]) hv
    rw [Nat.add_right_comm] at this
    simp only [runs, List.foldl_cons, List.length_cons, ← Nat.add_assoc] at this ⊢
    exact this

/-! ### The permutation -/

theorem replicate25 : Array.replicate 25 (0#64) =
    #[0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := rfl

/-- The lanes the circuit reads, with `g` the tape, at the addresses `fv`. -/
def extract (g : Nat → BitVec 64) (fv : Array Nat) : Array (BitVec 64) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24].foldl
    (fun s i => s.set! i (g (fv.getD i 0))) (Array.replicate 25 0#64)

theorem keccakF_runs (s : Array (BitVec 64)) :
    KeccakEngine.keccakF1600 s =
      extract ((runs s rounds).getD · 0#64) KeccakEngine.final_vstate := by
  unfold KeccakEngine.keccakF1600 extract runs rounds
  simp only [List.foldl_cons, List.foldl_nil]

theorem extract_eq (g : Nat → BitVec 64) :
    extract g KeccakEngine.final_vstate = ((vpos 24).map g).toArray := by
  rw [final_vstate_eq]
  simp only [extract, vpos, offs, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceMul, replicate25, Array.set!_eq_setIfInBounds,
    List.setIfInBounds_toArray, List.set_cons_succ, List.set_cons_zero,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]

theorem range_getD (a : Array (BitVec 64)) : (List.range a.size).map (a.getD · 0) = a.toList := by
  apply List.ext_getElem (by simp)
  intro i h _
  simp only [List.length_map, List.length_range] at h
  simp [Array.getD, h]

/-- Verity's Keccak-f[1600] circuit is the local `keccakF1600` on the lanes of every state. -/
theorem permute_eq (v : KeccakState) :
    KeccakEngine.keccakF1600 (lanes v) = lanes (Keccak.keccakF1600 v) := by
  have hs : (lanes v).size = 25 := by simp [lanes]
  have h := runs_sound rounds keccakRC 0 (lanes v) v allOk_rounds hs
    (by rw [vpos, ← hs, range_getD])
  rw [keccakF_runs, extract_eq]
  exact (congrArg List.toArray h).trans Array.toArray_toList

end Comparison.Ve
