module

public import Proof.Qrpm.Parallel.Round

@[expose] public section

/-!
# The graded comparison of the mixed sublayers

The two grouped runtimes `mix1R` and `mixR` differ, at a sublayer with ports `b`, only where some
lane queries a hidden cell of **its own** port that is not hardwired (`layerSet`): no gate changes
the address vector or the hardwired cells, and off this set every lane reads the same value in
both runtimes. The bound is on the norm of the difference of the **whole layer operators**, with
one bad-support union, not a sum of `P` scalar distances; lanes may repeat addresses, mix the
three ports and query related inputs. Only the union bound on masses (`layerMass_le_sum`) is
linear in the lanes.

* **Layer difference** (`tsum_layer_sub_le`): `‖(V₂ - V₁) σ‖² ≤ 4 · mass(⋃ⱼ Eⱼ, σ)`.
* **Lane masses do not see the ports** (`laneMass_conj_hwPort`): a lane set reads only the
  addresses and the hardwired cells, which every port keeps.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-! ## Union of the lanes -/

section sets

variable {M : Type} [Fintype M] [DecidableEq M]

theorem layerSet_eq_iUnion (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) :
    layerSet (M := M) Hh Hk Hk' b = ⋃ j, laneSet Hh Hk Hk' b j := by
  ext p
  simp [layerSet, laneSet]

/-- **The union bound**: the layer mass is at most the sum of the lane masses, even when lanes
repeat addresses or mix ports. -/
theorem layerMass_le_sum (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ) :
    layerMass Hh Hk Hk' b σ ≤ ∑ j, laneMass Hh Hk Hk' b j σ := by
  rw [layerMass, layerSet_eq_iUnion]
  exact diagMass_iUnion_le _ σ

/-- Lane sets depend only on the addresses and the hardwired cells. -/
theorem mem_laneSet_congr (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (j : Fin P) (q q' : Lane X Z b × HwReg X Z M) (h1 : q.1.1 = q'.1.1) (h2 : q.2.2 = q'.2.2) :
    q ∈ laneSet Hh Hk Hk' b j ↔ q' ∈ laneSet Hh Hk Hk' b j := by
  simp [laneSet, h1, h2]

theorem mem_layerSet_congr (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (q q' : Lane X Z b × HwReg X Z M) (h1 : q.1.1 = q'.1.1) (h2 : q.2.2 = q'.2.2) :
    q ∈ layerSet Hh Hk Hk' b ↔ q' ∈ layerSet Hh Hk Hk' b := by
  simp [layerSet, h1, h2]

end sets

variable [AddCommGroup X] [AddCommGroup Z]

/-! ## The difference of the layer operators -/

section layer

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Off the hidden cells that are not hardwired, both runtimes read the same value. -/
theorem read2_eq_read1 {Hh : Set Z} {Hk Hk' : Set X} {L : Hw X Z} (hL : Covers L Hh Hk Hk')
    (i : SpongePort) (s : HwReg X Z M) (a : Addr X Z i) (h : ¬ hidAt Hh Hk Hk' i a s.2.1) :
    read2 i s a = read1 L i s a := by
  obtain ⟨hLh, hLk, hLk'⟩ := hL
  cases i with
  | h => simp only [read2, read1, hwView, hwView_or_eq (w := s.2.1.1) (a := a) hLh h]; rfl
  | k => simp only [read2, read1, hwView, hwView_or_eq (w := s.2.1.2.1) (a := a) hLk h]; rfl
  | k' => simp only [read2, read1, hwView, hwView_or_eq (w := s.2.1.2.2) (a := a) hLk' h]; rfl

/-- **The layer difference.** The layer operators of runtime 2 and runtime 1 agree off the layer
set, so the weight of their difference is at most `4` times the layer mass. -/
theorem tsum_layer_sub_le {Hh : Set Z} {Hk Hk' : Set X} (L : Hw X Z) (hL : Covers L Hh Hk Hk')
    {P : ℕ} (b : Fin P → SpongePort)
    {σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    ∑' _ : Unit, ENNReal.ofReal (MatrixMap.conj
      (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M)) b) -
        hwPort (layerRead (read1 (M := M) L) b)) σ).trace.re ≤ 4 * layerMass Hh Hk Hk' b σ := by
  have hu : ∀ read : HwReg X Z M → ((j : Fin P) → Addr X Z (b j)) → (j : Fin P) → Resp X Z (b j),
      ∑ _ : Unit, (hwPort read)ᴴ * hwPort read = 1 := fun read ↦ by
    have h := Matrix.mem_unitaryGroup_iff'.mp (hwPort_mem_unitaryGroup read)
    rw [star_eq_conjTranspose] at h
    simpa using h
  refine tsum_ofReal_trace_conj_sub_le _ _ (hu _) (hu _) (layerSet Hh Hk Hk' b)
    (fun _ ↦ hwPort_sub_eq _ _ _ (fun q q' h1 h2 ↦
      mem_layerSet_congr Hh Hk Hk' b q q' (congrArg Prod.fst h1) h2)
      fun q hq ↦ funext fun j ↦ ?_) hσ
  exact read2_eq_read1 hL (b j) q.2 (q.1.1 j) fun h ↦ hq ⟨j, h⟩

/-- **A lane mass does not see the ports.** Conjugation by any port on the layer register, in
particular by the other lanes, keeps the mass of lane `j`. -/
theorem laneMass_conj_hwPort (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (j : Fin P)
    (read : HwReg X Z M → ((j : Fin P) → Addr X Z (b j)) → (j : Fin P) → Resp X Z (b j))
    {σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    laneMass Hh Hk Hk' b j (MatrixMap.conj (hwPort read) σ) = laneMass Hh Hk Hk' b j σ :=
  diagMass_conj_hwPort read _ (mem_laneSet_congr Hh Hk Hk' b j) hσ

end layer

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
