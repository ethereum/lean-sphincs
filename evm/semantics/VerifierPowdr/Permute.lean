module

public import EvmSemantics.Crypto.Keccak256
public import Comparison.HashPerm

/-!
# Keccak-f[1600]: powdr's executable permutation and the local one

`permute_eq` shows that `EvmSemantics.Crypto.Keccak.permute`, the array permutation behind powdr's
executable Keccak-256, is the local `keccakF1600` on every state. Each phase of a powdr round is
computed on the 25 lanes of an EthLib state, and the rounds agree by `Comparison.Hash.round_toState`.
-/

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Keccak Model Comparison.Hash
open EthLib.Cryptography.Hash.Keccak (State rotl theta rho pi chi)
open EvmSemantics.Crypto.Keccak (rotl64 rotOff RC)

/-- The 25 lanes of an EthLib state, as an array. -/
def ofState (s : State) : Array UInt64 :=
  #[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10, s.a11, s.a12, s.a13, s.a14,
    s.a15, s.a16, s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24]

/-! ### The phases of a powdr round -/

/-- θ: the column parities. -/
def pC (A : Array UInt64) : Array UInt64 := Id.run do
  let mut C : Array UInt64 := Array.replicate 5 0
  for x in [0:5] do
    C := C.set! x (A[x]! ^^^ A[x+5]! ^^^ A[x+10]! ^^^ A[x+15]! ^^^ A[x+20]!)
  return C

/-- θ: the column effects. -/
def pD (C : Array UInt64) : Array UInt64 := Id.run do
  let mut D : Array UInt64 := Array.replicate 5 0
  for x in [0:5] do
    D := D.set! x (C[(x + 4) % 5]! ^^^ rotl64 C[(x + 1) % 5]! 1)
  return D

/-- θ: each lane XORed with its column effect. -/
def pB (A D : Array UInt64) : Array UInt64 := Id.run do
  let mut B : Array UInt64 := A
  for x in [0:5] do
    for y in [0:5] do
      B := B.set! (x + 5*y) (B[x + 5*y]! ^^^ D[x]!)
  return B

/-- ρ and π. -/
def pRP (B : Array UInt64) : Array UInt64 := Id.run do
  let mut B' : Array UInt64 := Array.replicate 25 0
  for x in [0:5] do
    for y in [0:5] do
      let src := x + 5*y
      let dst := y + 5 * ((2 * x + 3 * y) % 5)
      B' := B'.set! dst (rotl64 B[src]! rotOff[src]!)
  return B'

/-- χ. -/
def pChi (B' : Array UInt64) : Array UInt64 := Id.run do
  let mut A' : Array UInt64 := Array.replicate 25 0
  for y in [0:5] do
    for x in [0:5] do
      A' := A'.set! (x + 5*y)
              (B'[x + 5*y]! ^^^
                ((B'[((x + 1) % 5) + 5*y]! ^^^ 0xffffffffffffffff) &&&
                 B'[((x + 2) % 5) + 5*y]!))
  return A'

theorem round_phases (A : Array UInt64) (rc : UInt64) :
    EvmSemantics.Crypto.Keccak.round A rc =
      (pChi (pRP (pB A (pD (pC A))))).set! 0 ((pChi (pRP (pB A (pD (pC A)))))[0]! ^^^ rc) :=
  rfl

/-! ### Each phase on the lanes of a state -/

theorem replicate5 : Array.replicate 5 (0 : UInt64) = #[0, 0, 0, 0, 0] := rfl

theorem replicate25 : Array.replicate 25 (0 : UInt64) =
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- Unrolls the loops of a phase on the literal lanes of a state. -/
local macro "unroll" : tactic => `(tactic| simp only [pB, pD, pC, pRP, pChi, ofState,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure_comp, map_pure, Id.run_pure, Id.run_map, Id.run_bind, List.range'_succ,
    List.range'_zero, List.foldl_cons, List.foldl_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceSub, Nat.reduceDiv, Nat.reduceLT, replicate5, replicate25,
    Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray, List.set_cons_succ, List.set_cons_zero,
    List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem!_pos,
    List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero])

theorem rotl64_eq (x : UInt64) (n : ℕ) (h : n < 64) : rotl64 x n = rotl x n.toUInt64 :=
  rot_eq_rotl x n h

theorem theta_ofState (s : State) : pB (ofState s) (pD (pC (ofState s))) = ofState (theta s) := by
  cases s; unroll; simp (disch := decide) only [theta, rotl64_eq]; rfl

/-- ρ with `rotl64`. -/
def rhoR (s : State) : State :=
  ⟨rotl64 s.a0 0, rotl64 s.a1 1, rotl64 s.a2 62, rotl64 s.a3 28, rotl64 s.a4 27, rotl64 s.a5 36,
    rotl64 s.a6 44, rotl64 s.a7 6, rotl64 s.a8 55, rotl64 s.a9 20, rotl64 s.a10 3, rotl64 s.a11 10,
    rotl64 s.a12 43, rotl64 s.a13 25, rotl64 s.a14 39, rotl64 s.a15 41, rotl64 s.a16 45,
    rotl64 s.a17 15, rotl64 s.a18 21, rotl64 s.a19 8, rotl64 s.a20 18, rotl64 s.a21 2,
    rotl64 s.a22 61, rotl64 s.a23 56, rotl64 s.a24 14⟩

theorem rhoR_eq (s : State) : rhoR s = rho s := by
  simp (disch := decide) only [rhoR, rho, rotl64_eq]
  rfl

theorem rhoPi_ofState (s : State) : pRP (ofState s) = ofState (pi (rho s)) := by
  rw [← rhoR_eq]
  cases s; unroll; rfl

/-- χ with the complement as an XOR. -/
def chiR (s : State) : State :=
  ⟨s.a0 ^^^ ((s.a1 ^^^ 0xffffffffffffffff) &&& s.a2),
   s.a1 ^^^ ((s.a2 ^^^ 0xffffffffffffffff) &&& s.a3),
   s.a2 ^^^ ((s.a3 ^^^ 0xffffffffffffffff) &&& s.a4),
   s.a3 ^^^ ((s.a4 ^^^ 0xffffffffffffffff) &&& s.a0),
   s.a4 ^^^ ((s.a0 ^^^ 0xffffffffffffffff) &&& s.a1),
   s.a5 ^^^ ((s.a6 ^^^ 0xffffffffffffffff) &&& s.a7),
   s.a6 ^^^ ((s.a7 ^^^ 0xffffffffffffffff) &&& s.a8),
   s.a7 ^^^ ((s.a8 ^^^ 0xffffffffffffffff) &&& s.a9),
   s.a8 ^^^ ((s.a9 ^^^ 0xffffffffffffffff) &&& s.a5),
   s.a9 ^^^ ((s.a5 ^^^ 0xffffffffffffffff) &&& s.a6),
   s.a10 ^^^ ((s.a11 ^^^ 0xffffffffffffffff) &&& s.a12),
   s.a11 ^^^ ((s.a12 ^^^ 0xffffffffffffffff) &&& s.a13),
   s.a12 ^^^ ((s.a13 ^^^ 0xffffffffffffffff) &&& s.a14),
   s.a13 ^^^ ((s.a14 ^^^ 0xffffffffffffffff) &&& s.a10),
   s.a14 ^^^ ((s.a10 ^^^ 0xffffffffffffffff) &&& s.a11),
   s.a15 ^^^ ((s.a16 ^^^ 0xffffffffffffffff) &&& s.a17),
   s.a16 ^^^ ((s.a17 ^^^ 0xffffffffffffffff) &&& s.a18),
   s.a17 ^^^ ((s.a18 ^^^ 0xffffffffffffffff) &&& s.a19),
   s.a18 ^^^ ((s.a19 ^^^ 0xffffffffffffffff) &&& s.a15),
   s.a19 ^^^ ((s.a15 ^^^ 0xffffffffffffffff) &&& s.a16),
   s.a20 ^^^ ((s.a21 ^^^ 0xffffffffffffffff) &&& s.a22),
   s.a21 ^^^ ((s.a22 ^^^ 0xffffffffffffffff) &&& s.a23),
   s.a22 ^^^ ((s.a23 ^^^ 0xffffffffffffffff) &&& s.a24),
   s.a23 ^^^ ((s.a24 ^^^ 0xffffffffffffffff) &&& s.a20),
   s.a24 ^^^ ((s.a20 ^^^ 0xffffffffffffffff) &&& s.a21)⟩

theorem xor_ones (x : UInt64) : x ^^^ 0xffffffffffffffff = ~~~x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_not,
    show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]

theorem chiR_eq (s : State) : chiR s = chi s := by
  simp only [chiR, chi, xor_ones]

theorem chi_ofState (s : State) : pChi (ofState s) = ofState (chi s) := by
  rw [← chiR_eq]
  cases s; unroll; simp only [chiR]

theorem iota_ofState (s : State) (rc : UInt64) :
    (ofState s).set! 0 ((ofState s)[0]! ^^^ rc) = ofState { s with a0 := s.a0 ^^^ rc } := by
  cases s; unroll

theorem round_ofState (s : State) (rc : UInt64) :
    EvmSemantics.Crypto.Keccak.round (ofState s) rc = ofState (rnd rc s) := by
  rw [round_phases, theta_ofState, rhoPi_ofState, chi_ofState, iota_ofState]
  rfl

/-! ### Rounds and the permutation on local states -/

theorem ofState_toState (a : KeccakState) : ofState (toState a) = a.toArray := by
  apply Array.ext (by simp [ofState])
  intro i h _
  simp only [ofState, List.size_toArray, List.length_cons, List.length_nil] at h
  simp only [ofState, toState]
  interval_cases i <;> simp [lane, Array.getD]

theorem round_eq (a : KeccakState) (rc : UInt64) :
    EvmSemantics.Crypto.Keccak.round a.toArray rc = (Keccak.round a rc).toArray := by
  rw [← ofState_toState a, round_ofState, ← round_toState, ofState_toState]

theorem foldl_round (l : List UInt64) (a : KeccakState) :
    l.foldl EvmSemantics.Crypto.Keccak.round a.toArray = (l.foldl Keccak.round a).toArray := by
  induction l generalizing a with
  | nil => rfl
  | cons rc l ih => simp only [List.foldl_cons, round_eq, ih]

theorem RC_map : (List.range' 0 24).map (fun i => RC[i]!) = keccakRC := by
  decide

theorem permute_eq (a : KeccakState) :
    EvmSemantics.Crypto.Keccak.permute a.toArray = (keccakF1600 a).toArray := by
  simp only [EvmSemantics.Crypto.Keccak.permute, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, keccakF1600]
  rw [← foldl_round, ← RC_map, List.foldl_map]

end Comparison.Pw
