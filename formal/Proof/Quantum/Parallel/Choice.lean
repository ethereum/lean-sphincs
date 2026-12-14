module

public import Proof.Quantum.Choice.Basic
public import Proof.Quantum.Parallel.Width

@[expose] public section

/-!
# A coherently chosen layer from two direct layers of the same width

Every slot of a coherent-choice layer of width `P` is a register `C` split by an arbitrary
bijection `e : C ≃ R false ⊕ R true`; each slot carries its own quantum summand tag, so a basis
state may select port `false` on some slots and port `true` on others, and a superposition may
mix all patterns.

One such layer is simulated by two direct layers of width `P` (`layer`): first every lane at port
`false`, then every lane at port `true`. In the first layer lane `j` is routed by `e`: a slot in
the summand `R false` goes to wire `j`, a slot in `R true` stays in workspace slot `j` while wire
`j` holds the dummy of port `false`. The second layer is the converse. Nothing is measured, the
workspace returns clean, and the two layers apply exactly the coherent-choice action, on
arbitrary entangled inputs (`run₂_layer`), whenever every port fixes its dummy.

The game-level statements, through the compiler of `Proof.Quantum.Compile.Basic`: `law_compile`
and `win_compile` (exact law, including the signing log), `bounded_compile` (`q` coherent layers
become `2 q` direct layers of the same width, the same signing requests), and `secure_choice`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Choice

open _root_.Quantum

variable {R : Bool → QReg} {C : QReg} {P : ℕ}

/-- The two lane-routed direct layers simulating one coherent-choice layer at `bs`. -/
noncomputable def layer (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    (bs : Fin P → Unit) : Block (reg P R) (reg P (fun _ : Unit ↦ C) bs) :=
  (Width.laneBlock (Rs := fun _ : Unit ↦ C) (R := R) (N := fun _ ↦ R true) bs (fun _ ↦ false)
      (fun _ ↦ e) (fun _ ↦ e.injective) (fun _ ↦ D.d false) (fun _ ↦ D.norm false)
      (fun _ ↦ Equiv.refl _)).bind fun _ ↦
    Width.laneBlock (Rs := fun _ : Unit ↦ C) (R := R) (N := fun _ ↦ R false) bs (fun _ ↦ true)
      (fun _ ↦ e.trans (Equiv.sumComm _ _)) (fun _ ↦ (e.trans (Equiv.sumComm _ _)).injective)
      (fun _ ↦ D.d true) (fun _ ↦ D.norm true) (fun _ ↦ Equiv.refl _)

/-- A simulated coherent-choice layer makes two direct layers. -/
theorem layer_cost (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    (bs : Fin P → Unit) : (layer e D bs).IsTotalQueryBound 2 := by
  refine QuantumComp.IsTotalQueryBound.bind (n := 1) (m := 1) (Width.laneBlock_cost ..)
    fun _ p ↦ ?_
  obtain ⟨rfl, _⟩ := p
  exact Width.laneBlock_cost ..

/-- **Channel equality.** Against the direct layers of `act`, the two simulated layers are the
coherent-choice layer, for every (possibly entangled) input. -/
theorem run₂_layer (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {act : Action R} (hD : D.Fixed act) (bs : Fin P → Unit) :
    (unitaryOracle (Parallel.act P act)).run₂ .instruments (layer e D bs) =
      (unitaryOracle (Parallel.act P (QuantumGame.Choice.choiceAct e act))).step bs := by
  change _ = (SubInstrument.relabel
    (Parallel.act P (QuantumGame.Choice.choiceAct e act) bs)).frame Unit
  rw [layer, QuantumRuntime.run₂_bind,
    Width.run₂_laneBlock (Rs := fun _ : Unit ↦ C) (R := R) (N := fun _ ↦ R true) act bs
      (fun _ ↦ false) (fun _ ↦ e) (fun _ ↦ e.injective) (fun _ ↦ D.d false)
      (fun _ ↦ D.norm false) (fun _ ↦ Equiv.refl _)
      (Equiv.piCongrRight fun _ ↦ (e.trans (Equiv.sumCongr (act false) (Equiv.refl _))).trans
        e.symm) (fun _ ↦ hD false) (fun s j ↦ by
          show e (e.symm (Equiv.sumCongr (act false) (Equiv.refl _) (e (s j)))) = _
          rw [Equiv.apply_symm_apply]
          rfl),
    Width.run₂_laneBlock (Rs := fun _ : Unit ↦ C) (R := R) (N := fun _ ↦ R false) act bs
      (fun _ ↦ true) (fun _ ↦ e.trans (Equiv.sumComm _ _))
      (fun _ ↦ (e.trans (Equiv.sumComm _ _)).injective) (fun _ ↦ D.d true)
      (fun _ ↦ D.norm true) (fun _ ↦ Equiv.refl _)
      (Equiv.piCongrRight fun _ ↦ (e.trans (Equiv.sumCongr (Equiv.refl _) (act true))).trans
        e.symm) (fun _ ↦ hD true) (fun s j ↦ by
          show Equiv.sumComm _ _ (e (e.symm (Equiv.sumCongr (Equiv.refl _) (act true)
            (e (s j))))) = Sum.map (act true) (Equiv.refl _) (Equiv.sumComm _ _ (e (s j)))
          rw [Equiv.apply_symm_apply]
          cases e (s j) <;> rfl)]
  refine (SubInstrument.frame_bind Unit _ _).symm.trans ?_
  rw [SubInstrument.relabel_bind_relabel]
  congr 2
  refine Equiv.ext fun s ↦ funext fun j ↦ ?_
  show e.symm (Equiv.sumCongr (Equiv.refl _) (act true) (e (e.symm (Equiv.sumCongr (act false)
    (Equiv.refl _) (e (s j)))))) = e.symm (Equiv.sumCongr (act false) (act true) (e (s j)))
  rw [Equiv.apply_symm_apply]
  cases e (s j) <;> rfl

/-- The compiler replacing each coherent-choice layer by `layer`. -/
noncomputable def compiler (P : ℕ) (e : C ≃ R false ⊕ R true)
    (D : QuantumGame.Choice.Dummies R) : Compiler (reg P (fun _ : Unit ↦ C)) (reg P R) 2 where
  blk := layer e D
  cost := layer_cost e D

/-- The compiled direct oracle of width `P` is the coherent-choice oracle of width `P`. -/
theorem oracle_compiler (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {act : Action R} (hD : D.Fixed act) :
    (compiler P e D).oracle (oracle P act) = oracle P (QuantumGame.Choice.choiceAct e act) :=
  (compiler P e D).oracle_unitary (run₂_layer e D hD)

/-- **Exact reduction.** The compiled adversary has the same output law (forgery and signing log)
against the direct layers as the coherent-choice adversary against the coherent layers. -/
theorem law_compile (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {act : Action R} (hD : D.Fixed act) (h : Honest) (a : Adversary P (fun _ : Unit ↦ C)) :
    law (Parallel.act P act) h ((compiler P e D).compile a) =
      law (Parallel.act P (QuantumGame.Choice.choiceAct e act)) h a := by
  change lawOf _ h _ = lawOf _ h a
  rw [Compiler.lawOf_compile]
  exact congrArg (lawOf · h a) (oracle_compiler e D hD)

/-- The winning masses agree as well. -/
theorem win_compile (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {act : Action R} (hD : D.Fixed act) (h : Honest) (a : Adversary P (fun _ : Unit ↦ C)) :
    win (Parallel.act P act) h ((compiler P e D).compile a) =
      win (Parallel.act P (QuantumGame.Choice.choiceAct e act)) h a :=
  (compiler P e D).win_compile (run₂_layer e D hD) h a

/-- `q` coherent-choice layers of width `P` become `2 q` direct layers of width `P`; signing
requests are unchanged. -/
theorem bounded_compile (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {a : Adversary P (fun _ : Unit ↦ C)} {q s : ℕ} (h : Bounded a q s) :
    Bounded ((compiler P e D).compile a) (2 * q) s :=
  (compiler P e D).bounded h

/-- The sampled success masses agree, for every sampled family of actions fixing the dummies. -/
theorem sampledWin_compile (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {Ω : Type} (μ : Distribution Ω) {act : Ω → Action R} (hD : ∀ ω, D.Fixed (act ω))
    (h : Ω → Honest) (a : Adversary P (fun _ : Unit ↦ C)) :
    sampledWin μ (fun ω ↦ oracle P (act ω)) h ((compiler P e D).compile a) =
      sampledWin μ (fun ω ↦ oracle P (QuantumGame.Choice.choiceAct e (act ω))) h a := by
  rw [sampledWin, sampledWin, Compiler.sampledWin_compile]
  exact congrArg (fun O ↦ QuantumGame.sampledWin μ O h a)
    (funext fun ω ↦ oracle_compiler e D (hD ω))

/-- **Security transfer.** Security of the direct game of width `P` at `2 q` layers gives
security of the coherent-choice game of width `P` at `q` layers, with the same signing limit,
provided every sampled action fixes the dummies. -/
theorem secure_choice (e : C ≃ R false ⊕ R true) (D : QuantumGame.Choice.Dummies R)
    {Ω : Type} {μ : Distribution Ω} {act : Ω → Action R} (hD : ∀ ω, D.Fixed (act ω))
    {h : Ω → Honest} {limit : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure P R μ (fun ω ↦ oracle P (act ω)) h limit bound) :
    Secure P (fun _ : Unit ↦ C) μ (fun ω ↦ oracle P (QuantumGame.Choice.choiceAct e (act ω))) h
      limit fun q ↦ bound (2 * q) :=
  (compiler P e D).secure_of_compile hs fun ω ↦ oracle_compiler e D (hD ω)

end leanSphincs.QuantumGame.Parallel.Choice

end
