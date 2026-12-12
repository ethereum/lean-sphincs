module

public import Scheme.Keccak
public import EthLib.Cryptography.Hash.Keccak

/-!
# Keccak-f[1600]: the local permutation and EthLib's

`toState` reads the 25 lanes of a local Keccak state as an EthLib state; `keccakF1600_toState`
shows the two permutations agree on every state.
-/

@[expose] public section

namespace Comparison.Hash

open leanSphincs leanSphincs.Keccak Model
open EthLib.Cryptography.Hash.Keccak (State rotl theta rho pi chi)

/-- The 25 lanes of a local state, as an EthLib state. -/
def toState (a : KeccakState) : State :=
  ⟨lane a 0, lane a 1, lane a 2, lane a 3, lane a 4, lane a 5, lane a 6, lane a 7, lane a 8,
    lane a 9, lane a 10, lane a 11, lane a 12, lane a 13, lane a 14, lane a 15, lane a 16,
    lane a 17, lane a 18, lane a 19, lane a 20, lane a 21, lane a 22, lane a 23, lane a 24⟩

theorem rot_eq_rotl (x : UInt64) (n : ℕ) (h : n < 64) : rot x n = rotl x n.toUInt64 := by
  unfold rot rotl
  split
  · subst n
    have : (64 : UInt64) - (0 : ℕ).toUInt64 = 64 := by decide
    rw [this, show ((0 : ℕ).toUInt64) = 0 from rfl, UInt64.shiftLeft_zero,
      show x >>> (64 : UInt64) = x by simp [← UInt64.toBitVec_inj], UInt64.or_self]
  · congr 2
    apply UInt64.toBitVec_inj.mp
    simp [Nat.toUInt64, UInt64.ofNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega

theorem lane_eq (a : KeccakState) (i : ℕ) (h : i < 25) : lane a i = a[i] := by
  simp [lane, Array.getD, h]

theorem range25 : List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24] := by decide

theorem lane_ofFn (f : Fin 25 → UInt64) (i : ℕ) (h : i < 25) : lane (Vector.ofFn f) i = f ⟨i, h⟩ := by
  simp [lane, Array.getD, h]

theorem getD_ofFn5 (f : Fin 5 → UInt64) (i : ℕ) (h : i < 5) :
    (Vector.ofFn f).toArray.getD i 0 = f ⟨i, h⟩ := by
  simp [Array.getD, h]

theorem lane_setIfInBounds (b : KeccakState) (j i : ℕ) (x : UInt64) (h : i < 25) :
    lane (b.setIfInBounds j x) i = if j = i then x else lane b i := by
  rw [lane_eq _ _ h, lane_eq _ _ h, Vector.getElem_setIfInBounds h]

theorem lane_replicate (i : ℕ) : lane (Vector.replicate 25 0) i = 0 := by
  simp [lane, Array.getD]

/-- The θ step of `linear`. -/
def thetaL (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  Vector.ofFn fun i ↦ lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1

/-- The ρ and π steps of `linear`. -/
def rhoPiL (a : KeccakState) : KeccakState :=
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

theorem linear_eq (a : KeccakState) : linear a = rhoPiL (thetaL a) := rfl

theorem thetaL_toState (v : KeccakState) : toState (thetaL v) = theta (toState v) := by
  simp (disch := decide) only [toState, theta, thetaL, State.mk.injEq, lane_ofFn, getD_ofFn5, Nat.reduceAdd, Nat.reduceMod, rot_eq_rotl, UInt64.xor_assoc]
  and_intros <;> rfl

theorem rhoPiL_toState (v : KeccakState) : toState (rhoPiL v) = pi (rho (toState v)) := by
  simp (disch := decide) only [toState, pi, rho, rhoPiL, State.mk.injEq, range25,
    List.foldl_cons, List.foldl_nil, lane_setIfInBounds,
    keccakPi, keccakRho, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, List.getD_cons_succ, List.getD_cons_zero, rot_eq_rotl, Nat.reduceEqDiff, ↓reduceIte]
  and_intros <;> rfl

theorem linear_toState (v : KeccakState) : toState (linear v) = pi (rho (theta (toState v))) := by
  rw [linear_eq, rhoPiL_toState, thetaL_toState]

/-- The χ step of `round`. -/
def chiL (b : KeccakState) : KeccakState :=
  Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))

theorem chiL_toState (v : KeccakState) : toState (chiL v) = chi (toState v) := by
  simp (disch := decide) only [toState, chi, chiL, lane_ofFn, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceSub]

/-- A round with the round constant `rc`, on EthLib states. -/
def rnd (rc : UInt64) (A : State) : State :=
  let B := chi (pi (rho (theta A)))
  { B with a0 := B.a0 ^^^ rc }

theorem round_toState (a : KeccakState) (rc : UInt64) :
    toState (Keccak.round a rc) = rnd rc (toState a) := by
  have h : Keccak.round a rc = (chiL (linear a)).setIfInBounds 0 (lane (chiL (linear a)) 0 ^^^ rc) :=
    rfl
  rw [h, rnd, ← linear_toState, ← chiL_toState]
  generalize chiL (linear a) = b
  simp (disch := decide) only [toState, lane_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]

theorem RC_eq : ∀ i : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS,
    EthLib.Cryptography.Hash.Keccak.RC[i] = keccakRC.getD i 0 := by
  decide

theorem round_eth (i : ℕ) (h : i < EthLib.Cryptography.Hash.Keccak.ROUNDS) (A : State) :
    EthLib.Cryptography.Hash.Keccak.round ⟨i, h⟩ A = rnd (keccakRC.getD i 0) A := by
  rw [EthLib.Cryptography.Hash.Keccak.round, EthLib.Cryptography.Hash.Keccak.iota, rnd,
    RC_eq ⟨i, h⟩]

open EthLib.Cryptography.Hash.Keccak in
theorem keccakF1600_toState (a : KeccakState) : toState (keccakF1600 a) = keccakF (toState a) := by
  rw [keccakF, keccakF.roundsFrom, dite_eq_left (by decide), keccakF.roundsFrom, dite_eq_left (by decide),
    keccakF.roundsFrom, dite_eq_left (by decide), keccakF.roundsFrom, dite_eq_right (by decide),
    dite_eq_right (by decide)]
  simp only [round_eth, keccakF1600, keccakRC, List.foldl_cons, List.foldl_nil, round_toState]
  rfl

end Comparison.Hash
