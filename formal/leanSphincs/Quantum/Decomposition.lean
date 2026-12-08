module

public import leanSphincs.Quantum.Model
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# The sponge decomposition: a uniform permutation as Feistel rounds around a uniform permutation

Slice T1 of `quantum-security/qrpm-design.md` (§3.2, G2). The first step of Alagic, Carolan,
Majenz and Tokat, *The Sponge is Quantum Indifferentiable* (ePrint 2025/731, §2.1, eq. (5)).

**The rounds.** On the sponge state `Rate × Capacity` (for Keccak, `RateBits × CapacityBits` of
`Quantum/SpongeState.lean`), a *capacity key* `capacityKey : Rate → Capacity` and a *rate key*
`rateKey : Capacity → Rate` give the Feistel rounds

```
capacityRound capacityKey (x, z) = (x, z + capacityKey x),     the paper's σ_k,
rateRound rateKey (x, z)         = (x + rateKey z, z),         the paper's ω_h.
```

Each is a bijection of the state (its inverse subtracts the same key). For a permutation `π` of
the state and three keys, `spongePerm keys π` is

```
rateRound keys.rateKey ∘ capacityRound keys.capacityKeyOut ∘ π ∘ capacityRound keys.capacityKeyIn,
```

the paper's `φ = ω_h ∘ σ_k' ∘ π ∘ σ_k` with `k = capacityKeyIn`, `k' = capacityKeyOut` and
`h = rateKey`.

**Uniformity.** For fixed keys, `π ↦ spongePerm keys π` is a bijection of the permutations
(`spongePermEquivOfKeys`), so `(keys, π) ↦ (spongePerm keys π, keys)` is a bijection of
`SpongeKeys × Perm` onto `Perm × SpongeKeys` (`spongePermEquiv`). Hence, when the three keys and
`π` are drawn uniformly and independently, `spongePerm keys π` is a uniform permutation, and the
keys are uniform and independent of it. This is `qrpmEvalDistMap_eq_spongePerm`: a program in the
QRPM observes exactly the same distribution against `spongePerm keys π` with uniform `keys` and
`π` as against a uniform permutation, observations of the permutation itself included.

**Why.** After this step, the oracle the adversary calls is `spongePerm keys π`, and the keys are
uniformly random *functions*: a table `capacityKeyIn` on the rate, a table `capacityKeyOut` on the
rate and a table `rateKey` on the capacity. An honest sponge evaluation, block by block, then reads
one cell of `capacityKeyIn` and one of `capacityKeyOut` per absorbed block and one cell of `rateKey`
for the output, so "the cell of this hash call" becomes a position in these tables that the
adversary's superposition queries may or may not touch; the later slices (T2, T3) represent the
tables by compressed oracles and record which cells the adversary has queried. Nothing in this
file depends on the scheme.

## Main statements

* `spongePerm_apply`, `spongePerm_symm_apply`: the decomposed permutation and its inverse,
  pointwise.
* `spongePermEquiv`: the bijection `(keys, π) ↦ (spongePerm keys π, keys)`.
* `sampledEvalDistMap_reparam`: sampling along a bijection with fibres of one size changes no
  observed distribution.
* `qrpmEvalDistMap_eq_spongePerm`: **the decomposition is exact** for every program and every
  observation in the QRPM.
-/

open MeasureTheory Quantum
open scoped ENNReal

universe u v w

namespace leanSphincs.Quantum

/-! ## Sampling along a bijection -/

section reparam

variable {spec : QuantumOracleSpec.{0, 0}} {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
  {β : Type*} {Ω Ω' Fibre : Type} [Fintype Ω] [Fintype Ω'] [Fintype Fibre] [Nonempty Fibre]

/-- **Sampling along a bijection with fibres of one size.** When `e : Ω' ≃ Ω × Fibre`, drawing
`ω'` uniformly from `Ω'` and running against `R (e ω').1` observes the same distribution as drawing
`ω` uniformly from `Ω` and running against `R ω`: every `ω` has exactly `|Fibre|` preimages. -/
theorem sampledEvalDistMap_reparam [MeasurableSpace β] (e : Ω' ≃ Ω × Fibre)
    (R : Ω → QuantumRuntime spec) (I : L.Interp) (x : QuantumComp L spec W A) (ρ : SubState A)
    (f : Ω → (Σ u, W u) → β) :
    sampledEvalDistMap (fun ω' ↦ R (e ω').1) I x ρ (fun ω' ↦ f (e ω').1) =
      sampledEvalDistMap R I x ρ f := by
  rw [sampledEvalDistMap_eq_sum, sampledEvalDistMap_eq_sum, ← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← Finset.smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end reparam

/-! ## The Feistel rounds -/

variable {Rate Capacity : Type}

/-- **The capacity round** `σ_k`: add the key of the rate part into the capacity part,
`(x, z) ↦ (x, z + capacityKey x)`. -/
def capacityRound [AddCommGroup Capacity] (capacityKey : Rate → Capacity) :
    Equiv.Perm (Rate × Capacity) :=
  Equiv.prodShear (Equiv.refl Rate) fun x ↦ Equiv.addRight (capacityKey x)

/-- **The rate round** `ω_h`: add the key of the capacity part into the rate part,
`(x, z) ↦ (x + rateKey z, z)`. -/
def rateRound [AddCommGroup Rate] (rateKey : Capacity → Rate) : Equiv.Perm (Rate × Capacity) :=
  ((Equiv.prodComm Rate Capacity).trans
    (Equiv.prodShear (Equiv.refl Capacity) fun z ↦ Equiv.addRight (rateKey z))).trans
    (Equiv.prodComm Capacity Rate)

section rounds

variable [AddCommGroup Rate] [AddCommGroup Capacity]

@[simp]
theorem capacityRound_apply (capacityKey : Rate → Capacity) (s : Rate × Capacity) :
    capacityRound capacityKey s = (s.1, s.2 + capacityKey s.1) :=
  rfl

@[simp]
theorem capacityRound_symm_apply (capacityKey : Rate → Capacity) (s : Rate × Capacity) :
    (capacityRound capacityKey).symm s = (s.1, s.2 - capacityKey s.1) :=
  (Equiv.symm_apply_eq _).mpr (Prod.ext rfl (sub_add_cancel s.2 (capacityKey s.1)).symm)

@[simp]
theorem rateRound_apply (rateKey : Capacity → Rate) (s : Rate × Capacity) :
    rateRound rateKey s = (s.1 + rateKey s.2, s.2) :=
  rfl

@[simp]
theorem rateRound_symm_apply (rateKey : Capacity → Rate) (s : Rate × Capacity) :
    (rateRound rateKey).symm s = (s.1 - rateKey s.2, s.2) :=
  (Equiv.symm_apply_eq _).mpr (Prod.ext (sub_add_cancel s.1 (rateKey s.2)).symm rfl)

/-- A capacity round leaves the rate part alone. -/
theorem fst_capacityRound (capacityKey : Rate → Capacity) (s : Rate × Capacity) :
    (capacityRound capacityKey s).1 = s.1 :=
  rfl

/-- A rate round leaves the capacity part alone. -/
theorem snd_rateRound (rateKey : Capacity → Rate) (s : Rate × Capacity) :
    (rateRound rateKey s).2 = s.2 :=
  rfl

/-- The capacity round with the zero key is the identity. -/
theorem capacityRound_zero : capacityRound (fun _ : Rate ↦ (0 : Capacity)) = 1 :=
  Equiv.ext fun s ↦ Prod.ext rfl (add_zero s.2)

/-- The rate round with the zero key is the identity. -/
theorem rateRound_zero : rateRound (fun _ : Capacity ↦ (0 : Rate)) = 1 :=
  Equiv.ext fun s ↦ Prod.ext (add_zero s.1) rfl

end rounds

/-! ## The decomposition -/

/-- **The keys of the three rounds**: `capacityKeyIn` is added into the capacity before `π`
(the paper's `k`), `capacityKeyOut` after it (`k'`), and `rateKey` is added into the rate at the
end (`h`). -/
structure SpongeKeys (Rate Capacity : Type) where
  /-- The key of the first capacity round, applied before `π`: the paper's `k`. -/
  capacityKeyIn : Rate → Capacity
  /-- The key of the second capacity round, applied after `π`: the paper's `k'`. -/
  capacityKeyOut : Rate → Capacity
  /-- The key of the rate round, applied last: the paper's `h`. -/
  rateKey : Capacity → Rate

/-- The keys as a triple of tables. -/
def SpongeKeys.equivProd :
    SpongeKeys Rate Capacity ≃ (Rate → Capacity) × (Rate → Capacity) × (Capacity → Rate) where
  toFun keys := (keys.capacityKeyIn, keys.capacityKeyOut, keys.rateKey)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Capacity]

instance : Fintype (SpongeKeys Rate Capacity) :=
  Fintype.ofEquiv _ SpongeKeys.equivProd.symm

instance : DecidableEq (SpongeKeys Rate Capacity) :=
  SpongeKeys.equivProd.decidableEq

instance : Nonempty (SpongeKeys Rate Capacity) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩⟩

/-- **The decomposed permutation** `φ = ω_h ∘ σ_k' ∘ π ∘ σ_k`: the capacity round with
`capacityKeyIn`, then `π`, then the capacity round with `capacityKeyOut`, then the rate round
with `rateKey`. -/
def spongePerm (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity)) :
    Equiv.Perm (Rate × Capacity) :=
  rateRound keys.rateKey * capacityRound keys.capacityKeyOut * π * capacityRound keys.capacityKeyIn

/-- The decomposed permutation, pointwise: with `(x', z') = π (x, z + capacityKeyIn x)`, the
image of `(x, z)` is `(x' + rateKey (z' + capacityKeyOut x'), z' + capacityKeyOut x')`. -/
theorem spongePerm_apply (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))
    (s : Rate × Capacity) :
    spongePerm keys π s =
      ((π (s.1, s.2 + keys.capacityKeyIn s.1)).1 +
          keys.rateKey ((π (s.1, s.2 + keys.capacityKeyIn s.1)).2 +
            keys.capacityKeyOut (π (s.1, s.2 + keys.capacityKeyIn s.1)).1),
        (π (s.1, s.2 + keys.capacityKeyIn s.1)).2 +
          keys.capacityKeyOut (π (s.1, s.2 + keys.capacityKeyIn s.1)).1) :=
  rfl

/-- The inverse of the decomposed permutation, pointwise: undo the rate round, the second capacity
round, `π` and the first capacity round, in that order. -/
theorem spongePerm_symm_apply (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))
    (s : Rate × Capacity) :
    (spongePerm keys π).symm s =
      ((π.symm (s.1 - keys.rateKey s.2, s.2 - keys.capacityKeyOut (s.1 - keys.rateKey s.2))).1,
        (π.symm (s.1 - keys.rateKey s.2, s.2 - keys.capacityKeyOut (s.1 - keys.rateKey s.2))).2 -
          keys.capacityKeyIn
            (π.symm (s.1 - keys.rateKey s.2, s.2 - keys.capacityKeyOut (s.1 - keys.rateKey s.2))).1) := by
  rw [Equiv.symm_apply_eq, spongePerm_apply]
  simp

/-- With all keys zero, the decomposed permutation is `π` itself. -/
theorem spongePerm_zero (π : Equiv.Perm (Rate × Capacity)) :
    spongePerm ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ π = π := by
  simp only [spongePerm, capacityRound_zero, rateRound_zero, one_mul, mul_one]

/-- **For fixed keys, `π ↦ spongePerm keys π` is a bijection** of the permutations: multiplying by
fixed permutations on the left and on the right. -/
def spongePermEquivOfKeys (keys : SpongeKeys Rate Capacity) :
    Equiv.Perm (Rate × Capacity) ≃ Equiv.Perm (Rate × Capacity) :=
  (Equiv.mulLeft (rateRound keys.rateKey * capacityRound keys.capacityKeyOut)).trans
    (Equiv.mulRight (capacityRound keys.capacityKeyIn))

theorem spongePermEquivOfKeys_apply (keys : SpongeKeys Rate Capacity)
    (π : Equiv.Perm (Rate × Capacity)) : spongePermEquivOfKeys keys π = spongePerm keys π :=
  rfl

/-- **The keys and `π` determine `φ` and the keys, bijectively**: `(keys, π) ↦ (spongePerm keys π,
keys)`. So drawing `keys` and `π` uniformly and independently draws `(φ, keys)` uniformly: `φ` is
a uniform permutation and the keys are uniform and independent of it. -/
def spongePermEquiv (Rate Capacity : Type) [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
    [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity] :
    SpongeKeys Rate Capacity × Equiv.Perm (Rate × Capacity) ≃
      Equiv.Perm (Rate × Capacity) × SpongeKeys Rate Capacity :=
  (Equiv.prodShear (Equiv.refl _) spongePermEquivOfKeys).trans (Equiv.prodComm _ _)

theorem spongePermEquiv_apply (ω : SpongeKeys Rate Capacity × Equiv.Perm (Rate × Capacity)) :
    spongePermEquiv Rate Capacity ω = (spongePerm ω.1 ω.2, ω.1) :=
  rfl

theorem spongePermEquiv_fst (ω : SpongeKeys Rate Capacity × Equiv.Perm (Rate × Capacity)) :
    (spongePermEquiv Rate Capacity ω).1 = spongePerm ω.1 ω.2 :=
  rfl

/-- **The fibre of `φ`**: the pairs `(keys, π)` with `spongePerm keys π = φ` are exactly one per
choice of keys, `π = spongePermEquivOfKeys keys ⁻¹ φ`. -/
def spongePermFibreEquiv (φ : Equiv.Perm (Rate × Capacity)) :
    {ω : SpongeKeys Rate Capacity × Equiv.Perm (Rate × Capacity) // spongePerm ω.1 ω.2 = φ} ≃
      SpongeKeys Rate Capacity where
  toFun ω := ω.1.1
  invFun keys := ⟨(keys, (spongePermEquivOfKeys keys).symm φ),
    (spongePermEquivOfKeys keys).apply_symm_apply φ⟩
  left_inv ω := Subtype.ext (Prod.ext rfl ((Equiv.symm_apply_eq _).mpr ω.2.symm))
  right_inv _ := rfl

/-- The decomposed permutations of all `(keys, π)` cover each permutation exactly `|SpongeKeys|`
times: `φ` is uniform. -/
theorem card_spongePerm_fibre (φ : Equiv.Perm (Rate × Capacity)) :
    Fintype.card {ω : SpongeKeys Rate Capacity × Equiv.Perm (Rate × Capacity) //
        spongePerm ω.1 ω.2 = φ} =
      Fintype.card (SpongeKeys Rate Capacity) :=
  Fintype.card_congr (spongePermFibreEquiv φ)

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg} {β : Type*}

/-- **The decomposition is exact.** Drawing the keys and `π` uniformly and independently and
running against `spongePerm keys π` is the QRPM: the observer sees the same distribution, for
every program `x` and every observation `f` of the permutation and the leaf. -/
theorem qrpmEvalDistMap_eq_spongePerm [MeasurableSpace β] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) (ρ : SubState A)
    (f : Equiv.Perm (Rate × Capacity) → (Σ u, W u) → β) :
    sampledEvalDistMap (fun ω : SpongeKeys Rate Capacity × Equiv.Perm (Rate × Capacity) ↦
        permutationRuntime (spongePerm ω.1 ω.2)) I x ρ (fun ω ↦ f (spongePerm ω.1 ω.2)) =
      qrpmEvalDistMap I x ρ f :=
  sampledEvalDistMap_reparam (spongePermEquiv Rate Capacity) permutationRuntime I x ρ f

end leanSphincs.Quantum
