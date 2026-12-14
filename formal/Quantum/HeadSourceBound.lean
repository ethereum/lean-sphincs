module

public import Quantum.HeadInvariant
public import Quantum.TupleSources

@[expose] public section

/-!
# The head weights averaged over their capacity sources

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the sources of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). The head weights of the ideal game, restricted to the
states where the capacity part of the head label is undisclosed (`disjSet`,
`Quantum/HeadInvariant.lean`), are averaged over the bits of the coins at a fixed assignment of
the base by the tuple lemma (`sum_queryWeight_adaptive_le_tuple_of_admissible`,
`Quantum/TupleSources.lean`) under the lazy sampling of the bits for the head families
(`lazilySampledFor_bitsOutcomeAt`, `Quantum/PairedBitAgreement.lean`).

* **The averaged head weights** (`sum_queryWeight_headFamily_le`): for head sets `H bits ℒ` keyed
  by the label and candidate sources `sources ℒ` inside the capacity part of the label, the head
  weights summed over the bits are at most `κ` per bit assignment, where `κ` bounds, for every
  state and every assignment, the fraction of the values of the sources that put the state into
  the head set.

**Status.** No security theorem is proved here; the count `κ` is a hypothesis.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

section bound

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
  (baseBits : (s : bitsOf base) → ZMod 2)
  (H : (BitSlot → ZMod 2) → Finset BitSlot → Set (HardwiredRegister RateBits CapacityBits Unit))
  (sources : Finset BitSlot → Finset (Finset BitSlot))

/-- **The head family of the head sets restricted to the undisclosed states**, at the
parameter of a base assignment. -/
noncomputable def disjHeadFamily (bits : BitSlot → ZMod 2) :
    ∀ port : HardwiredSpec.Port,
      Set (HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit) :=
  headFamily fun b ↦ H bits (cellBitsAt (baseParameter seed baseBits) b) ∩
    disjSet (baseParameter seed baseBits) (cellBitsAt (baseParameter seed baseBits) b)

/-- The candidate sources of a call: those of the label of its cell at a head port. -/
noncomputable def portSources : ∀ port : HardwiredSpec.Port,
    HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit →
      Finset (Finset BitSlot)
  | .inr (.programCapacityKeyIn b _), _ => sources (cellBitsAt (baseParameter seed baseBits) b)
  | _, _ => ∅

open scoped Classical in
/-- The tuples of a source putting a call into the restricted head family, the other bits
fixed. -/
noncomputable def sourceTuples (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit)
    (S : Finset BitSlot) (bits : BitSlot → ZMod 2) : Finset ((s : S) → ZMod 2) :=
  univ.filter fun t ↦ p ∈ disjHeadFamily seed baseBits H (updateOn S bits t) port

open scoped Classical in
/-- **The head weights averaged over the bits at a fixed base assignment.** Let the candidate
sources of a label lie in its capacity part, let a state of a head set have a candidate source,
and let `κ` bound, for every state, label and bit assignment, the sum over the candidate sources
of the fraction of their values that put the state into the head set. Then the weights of the
restricted head family summed over the bits are at most `κ` times the traces. -/
theorem sum_queryWeight_headFamily_le
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (j : ℕ)
    (hsources : ∀ ℒ, ∀ S ∈ sources ℒ, S ⊆ capPart ℒ)
    (hne : ∀ bits ℒ s, s ∈ H bits ℒ → (sources ℒ).Nonempty)
    (κ : ℝ≥0∞)
    (hκ : ∀ ℒ s (bits : BitSlot → ZMod 2), ∑ S ∈ sources ℒ,
      ((univ.filter fun t : (x : S) → ZMod 2 ↦ s ∈ H (updateOn S bits t) ℒ).card : ℝ≥0∞) *
        (Fintype.card ((x : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ bits : BitSlot → ZMod 2,
        (programmedRuntime RateBits CapacityBits ()).queryWeight .instruments
          (fun port ↦ diagonalMass (disjHeadFamily seed baseBits H bits port))
          (bitsOutcomeAt π seed A baseBits bits) ρ₀ j ≤
      κ * ∑ _bits : BitSlot → ZMod 2, ENNReal.ofReal ρ₀.trace.re := by
  refine sum_queryWeight_adaptive_le_tuple_of_admissible (Slot := BitSlot)
    (Value := fun _ ↦ ZMod 2) (programmedRuntime RateBits CapacityBits ()) .instruments
    (fun s ↦ coinBitsAt (baseParameter seed baseBits) s.2.1) (bitsOutcomeAt π seed A baseBits)
    (fun _ ↦ ρ₀) (fun _ ↦ hρ₀) j _ (lazilySampledFor_bitsOutcomeAt .instruments π seed A baseBits
      ρ₀ hρ₀ j) (disjHeadFamily seed baseBits H)
    (fun bits disclosed ↦ headAdmissibleBy_headFamily_inter _
      (fun ℒ ↦ H bits ℒ ∩ disjSet (baseParameter seed baseBits) ℒ)
      {s | coinBitsAt (baseParameter seed baseBits) s.2.1 = disclosed})
    (portSources seed baseBits sources) (sourceTuples seed baseBits H)
    (fun port p S bits tuple ↦ by
      unfold sourceTuples
      simp only [updateOn_updateOn])
    (fun bits port p hp ↦ ?_) κ (fun port p bits ↦ ?_)
  · rcases port with port | port
    · exact absurd hp (Set.notMem_empty p)
    rcases port with ⟨b, v⟩ | ⟨b, v⟩ | ⟨b, v⟩
    · obtain ⟨hH, hdisj⟩ := hp
      obtain ⟨S, hS⟩ := hne _ _ _ hH
      refine ⟨S, hS, fun s hs hlab ↦ ?_, ?_⟩
      · exact Finset.disjoint_left.1 hdisj (hsources _ S hS hs) hlab
      · unfold sourceTuples
        rw [Finset.mem_filter, updateOn_restrictOn]
        exact ⟨Finset.mem_univ _, hH, hdisj⟩
    · exact absurd hp (Set.notMem_empty p)
    · exact absurd hp (Set.notMem_empty p)
  · rcases port with port | port
    · simp [portSources]
    rcases port with ⟨b, v⟩ | ⟨b, v⟩ | ⟨b, v⟩
    · refine le_trans (Finset.sum_le_sum fun S _ ↦ mul_le_mul' ?_ le_rfl) (hκ _ p.2 bits)
      unfold sourceTuples
      exact_mod_cast Finset.card_le_card fun t ht ↦ by
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2.1⟩
    · simp [portSources]
    · simp [portSources]

end bound

end leanSphincs.Quantum

end
