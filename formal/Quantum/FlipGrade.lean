module

public import Quantum.FlipCount
public import Quantum.HeadWeight

@[expose] public section

/-!
# The program flips at small databases

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the count `κ` of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). The counts of `Quantum/FlipCount.lean` bound the
program flips at runtime states whose databases have at most `M` entries each. Every step of the
hardwired runtime adds at most one entry, and the runtime starts empty, so a program with at most
`n` calls makes every call at a state of grade below `n`. Charging each program call the
potential of a set `X port` or of its part of grade at most `n` then gives the same total weight.

* `isTotalQueryBound_of_isChargeBound`: a charge of at least one per call bounds the calls.
* `hardwiredProjector_congr`: the projector on a set does not depend on how membership is
  decided.
* `potential_hardwiredProjector_le_inter_grade`: on states of grade at most `M`, the potential of
  a set is that of its part of grade at most `M`.
* `totalWeight_hardwiredCost_le_grade`: the total weight charging the program calls by `X port`
  is at most that charging them by the part of `X port` of grade at most `n`.

**Status.** No security theorem is proved here.
-/

open IPFunctor Matrix Finset
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

/-! ## Charges bound the calls -/

section charge

universe u v w u₁ v₁

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}} {W : QReg → Type w}

/-- **A charge of at least one per call bounds the number of calls.** -/
theorem isTotalQueryBound_of_isChargeBound (c : spec.Port → ℕ) (hc : ∀ port, 1 ≤ c port)
    {A : QReg} (x : QuantumComp L spec W A) {n : ℕ}
    (h : IFreeM.IsChargeBound x (portCharge c) n) : x.IsTotalQueryBound n := by
  suffices ∀ m, n ≤ m → x.IsTotalQueryBound m from this n le_rfl
  induction x using QuantumComp.inductionOn generalizing n with
  | pure B y => exact fun m _ ↦ QuantumComp.isTotalQueryBound_pure y m
  | primBind B o k ih =>
    rw [isChargeBound_portCharge_primBind_iff] at h
    intro m hm
    rw [QuantumComp.isTotalQueryBound_primBind_iff]
    exact fun b ↦ ih b (h b) m hm
  | queryBind B port E ℓ k ih =>
    rw [isChargeBound_portCharge_queryBind_iff] at h
    intro m hm
    have h1 := hc port
    rw [QuantumComp.isTotalQueryBound_queryBind_iff]
    exact ⟨by omega, fun r ↦ ih r (h.2 r) (m - 1) (by omega)⟩

end charge

/-! ## Potentials at small databases -/

section potential

variable {Rate Capacity Memory : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [Fintype Memory] [DecidableEq Memory]

/-- The projector on a set does not depend on how its membership is decided. -/
theorem hardwiredProjector_congr {S T : Set (HardwiredRegister Rate Capacity Memory)} (h : S = T)
    (i₁ : DecidablePred (· ∈ S)) (i₂ : DecidablePred (· ∈ T)) :
    @hardwiredProjector Rate Capacity _ _ _ _ Memory _ S i₁ =
      @hardwiredProjector Rate Capacity _ _ _ _ Memory _ T i₂ := by
  subst h
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  rfl

/-- **On states of grade at most `M`, the potential of a set is that of its part of grade at most
`M`.** -/
theorem potential_hardwiredProjector_le_inter_grade
    (X : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ X)] (M : ℕ)
    {A : Type} [Fintype A]
    [DecidableEq A] {σ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef)
    (hgrade : QuerySupportedOn (fun m : A × HardwiredRegister Rate Capacity Memory ↦
      databaseGrade m.2.1) (Set.Iic M) σ) :
    potential (hardwiredProjector X) σ ≤
      potential (hardwiredProjector {s | s ∈ X ∧ databaseGrade s.1 ≤ M}) σ := by
  rw [potential_hardwiredProjector_eq _ hσ, potential_hardwiredProjector_eq _ hσ]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases hq : σ q q = 0
  · simp [Set.indicator_apply, hq]
  · have hM : databaseGrade q.2.1 ≤ M := (hgrade q q hq).1
    by_cases hX : q.2 ∈ X
    · simp [hX, hM]
    · simp [hX]

end potential

/-! ## The total weight -/

section total

variable [Params] (hardwired₀ : HardwiredCells RateBits CapacityBits)

/-- **The program flips at small databases.** For a program with at most `n` calls, run from the
empty databases, the total weight charging each program call the potential of a set `X port`, and
nothing at the other ports, is at most that charging it the potential of the part of `X port` of
grade at most `n`. -/
theorem totalWeight_hardwiredCost_le_grade
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    [∀ port, DecidablePred (· ∈ X port)] {W : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments HardwiredSpec W A) {n : ℕ}
    (hx : x.IsTotalQueryBound n)
    {ρ : Matrix (A × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (A × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hρ : ρ.PosSemidef)
    (hρ₀ : QuerySupportedOn (fun m : A × HardwiredRegister RateBits CapacityBits Unit ↦
      databaseGrade m.2.1) (Set.Iic 0) ρ) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments
        (hardwiredCost (fun _ _ ↦ 0) fun port σ ↦ potential (hardwiredProjector (X port)) σ) x ρ ≤
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments
        (hardwiredCost (fun _ _ ↦ 0) fun port σ ↦
          potential (hardwiredProjector {s | s ∈ X port ∧ databaseGrade s.1 ≤ n}) σ) x ρ := by
  refine tsum_le_tsum fun j ↦ ?_
  rcases le_or_gt n j with hj | hj
  · rw [queryWeight_eq_zero_of_isTotalQueryBound _ _ hx hj]
    exact bot_le
  refine queryWeight_mono_of_grade _ _ (fun d : HardwiredRegister RateBits CapacityBits Unit ↦
      databaseGrade d.1)
    (fun port r t σ hσ ↦ querySupportedOn_spongeHardwiredRuntime_step hardwired₀ () port r t σ hσ)
    x hρ 0 j (by exact hρ₀) ?_
  rintro ((port | port) | port) σ hσ hgrade
  · simp only [hardwiredCost, le_refl]
  · simp only [hardwiredCost, le_refl]
  · exact potential_hardwiredProjector_le_inter_grade _ n hσ
      (hgrade.mono (Set.Iic_subset_Iic.mpr (by omega)))

end total

end leanSphincs.Quantum

end
