module

public import Model.Quantum.Oracles
public import Proof.Quantum.Sponge.Assembly.Collision
public import Proof.Quantum.Sponge.Target

@[expose] public section

open scoped ENNReal
open Finset

namespace Quantum.Sponge

open Quantum.Qrom

/-- A one-block chain/leaf input: 18-byte parameter, 22-byte address and
18-byte payload. Keccak's pad10*1 begins at bit 464 and ends at bit 1087. -/
def addressedBlock (p : Bits 144) (a : Bits 176) (m : Bits 144) : KeccakRate :=
  Fin.append p (Fin.append a (Fin.append m (fun i : Fin 624 ↦
    if i.val = 0 ∨ i.val = 623 then 1 else 0)))

/-- The first 18 bytes of the output rate. -/
def truncate144 (x : KeccakRate) : Bits 144 := fun i ↦ x (Fin.castAdd 944 i)

theorem card_truncate144_fiber (y : Bits 144) :
    #(univ.filter fun x : KeccakRate ↦ truncate144 x = y) = 2 ^ 944 := by
  calc #(univ.filter fun x : KeccakRate ↦ truncate144 x = y)
      = #(univ.filter fun p : Bits 144 × Bits 944 ↦ p.1 = y) :=
        card_equiv (Fin.appendEquiv (α := ZMod 2) 144 944).symm fun x ↦ by
          simp only [mem_filter, mem_univ, true_and]
          rfl
    _ = Fintype.card (Bits 944) := card_filter_fst_eq y
    _ = 2 ^ 944 := card_bits _

open scoped Classical in
/-- Per-tail targets may vary with the address. Each tail has at most one. -/
theorem freshBound_truncate144 {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
    (hπ : PermGood π 18) (targets : List KeccakRate → Option (Bits 144)) (T : ℕ) :
    FreshBound (TargetBad π truncate144 targets) T
      (preimageRateBound (X := KeccakRate) (Z := KeccakCapacity) T 18 (2 ^ 944)) :=
  freshBound_targetBad (out := truncate144) hπ (fun y ↦ by convert (card_truncate144_fiber y).le) T

/-- For the internal `2^65`-query range, the 144-bit output rate dominates
all three port bounds, including the two capacity ports. -/
theorem preimageRateBound_truncate144_le {T : ℕ} (hT : T ≤ 2 ^ 68) :
    preimageRateBound (X := KeccakRate) (Z := KeccakCapacity) T 18 (2 ^ 944) ≤
      (2 ^ 144 : ℝ≥0∞)⁻¹ := by
  refine (preimageRateBound_le_cube (by decide : 2 ≤ 18) T (2 ^ 944)).trans ?_
  rw [card_keccakRate, card_keccakCapacity]
  have cap : 3 * 18 * (T + 1) ^ 3 * 2 ^ 144 ≤ 2 ^ 512 := by
    calc 3 * 18 * (T + 1) ^ 3 * 2 ^ 144
        ≤ 3 * 18 * (2 ^ 68 + 1) ^ 3 * 2 ^ 144 := by gcongr
      _ ≤ 2 ^ 512 := by decide +kernel
  have hpow : (2 ^ 144 : ℝ≥0∞)⁻¹ = ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 144 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  exact max_le (natCast_div_le_natCast_div (by positivity) (by rw [← pow_add, mul_one]))
    (natCast_div_le_natCast_div (by positivity) (by rw [mul_one]; exact cap))

universe u

/-- A fixed public target and address, with adversarially chosen payload. Both
permutation directions are available. The final three classical reads are not
part of the adversary's budget, and their measurement error is retained. -/
theorem addressed_preimage_le {L : LocalSig.{u, 0}} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (x : QuantumComp L (qrpmSpec (KeccakRate × KeccakCapacity)) W A)
    {q : ℕ} (hx : x.IsTotalQueryBound q) (hq : q ≤ 2 ^ 65) (ρ : SubState A)
    (p : Bits 144) (a : Bits 176) (payload : (Σ u, W u) → Bits 144) (target : Bits 144) :
    qrpmEvalDistMap I x ρ (fun φ leaf ↦ decide
      (truncate144 (spongeHash φ [addressedBlock p a (payload leaf)]) = target)) {true} ≤
      ENNReal.ofReal (1 / 2 ^ 777) +
        (6 * ((6 * q + 3 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ 144)⁻¹ +
          ENNReal.ofReal (2 * (1 / 2 ^ 1088 + 2 / 2 ^ 512))) := by
  have h := qrpm_sponge_preimage_le_permBadFrac I x hx ρ
    (fun leaf ↦ [addressedBlock p a (payload leaf)]) (l := 1) (fun _ ↦ List.cons_ne_nil _ _)
    (fun _ ↦ le_rfl) truncate144 (fun y ↦ (card_truncate144_fiber y).le) target 18
  rw [card_keccakRate, card_keccakCapacity, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.mul_one, mul_one] at h
  refine h.trans (add_le_add keccak256_permBadFrac_le (add_le_add ?_ le_rfl))
  gcongr
  exact preimageRateBound_truncate144_le (by omega)

end Quantum.Sponge

end
