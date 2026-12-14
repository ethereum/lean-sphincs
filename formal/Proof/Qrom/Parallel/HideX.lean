module

public import Model.Quantum.Parallel.SufCma
public import Proof.Qrom.Parallel.Instances
public import Proof.Qrom.Simulate
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Parallel.Width
public import Proof.Quantum.Width.Rom

@[expose] public section

/-!
# Simulating a coherently chosen layer with one private H layer

Each slot of a coherent-choice layer is `(D × DigestResponse) ⊕ (D × ExpansionResponse)`, and the
source oracle answers it with the composed tables `Sum.elim H hE ∘ r` and `Xd`, where
`r : D ↪ Address ⊕ E` routes an input either to an internal address or to the complement.
Only `H` on the internal addresses is a query of the target game; `hE` and `Xd` are fixed and
known to the reduction.

Lane `j` is classified separately (`lane`): an H lane with `r x = inl a` goes to wire `j` of the
target call as `(a, y)`; an H lane with `r x = inr e` and every X lane stay in the workspace slot
`j`, where `hE` resp. `Xd` is XORed in by a local permutation (`lanePerm`) while wire `j` holds
the dummy `|0⟩ ⊗ |+⟩`. The summand tag is never measured. One source layer is one target layer of
the same width `P` (`hideX`), on arbitrary entangled inputs, including superpositions of missing,
duplicate, H and X inputs (`hideX_correct`), and the empty layer.

* `law_hideX`, `win_hideX`: exact per-table equality of the output law and success mass.
* `bounded_hideX`: the same `q` and `s`.
* `detached_le`: a uniform bound for the private H-only game (`privateWin`) at `(q, s)` bounds
  the detached coherent-choice experiment with fixed complements and fixed X at `(q, s)`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrom

open _root_.Quantum _root_.Quantum.Routing _root_.Quantum.Qrom QuantumBridge Spec Private
open QuantumGame.Qrom

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- The local labels of a lane: an H input outside the internal addresses, or an X input. -/
abbrev Local (D E : Type) := (E × DigestResponse) ⊕ (D × ExpansionResponse)

/-- Classify one coherent-choice slot: internal H inputs go to the wire, the rest stay local. -/
def lane (r : D ↪ Address ⊕ E) :
    (D × DigestResponse) ⊕ (D × ExpansionResponse) → (Address × DigestResponse) ⊕ Local D E :=
  Sum.elim (fun p ↦ Sum.map id Sum.inl (Width.split r p)) fun p ↦ .inr (.inr p)

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
theorem lane_injective (r : D ↪ Address ⊕ E) : Function.Injective (lane r) := by
  have hm : Function.Injective (Sum.map (id : Address × DigestResponse → _)
      (Sum.inl : E × DigestResponse → Local D E)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩
  rintro (p | p) (p' | p') h
  · exact congrArg Sum.inl (Width.split_injective r (hm h))
  · simp only [lane, Sum.elim_inl, Sum.elim_inr] at h
    generalize Width.split r p = z at h
    rcases z with _ | _ <;> simp at h
  · simp only [lane, Sum.elim_inl, Sum.elim_inr] at h
    generalize Width.split r p' = z at h
    rcases z with _ | _ <;> simp at h
  · simpa [lane] using h

/-- The local answers: `hE` on H inputs outside the internal addresses, `Xd` on X inputs. -/
def lanePerm (hE : E → DigestResponse) (Xd : D → ExpansionResponse) : Equiv.Perm (Local D E) :=
  Equiv.sumCongr (oracleEquiv hE) (oracleEquiv Xd)

/-- A coherent-choice call of the composed tables is the H call on the wire and the local
answer in the workspace. -/
theorem lane_perm (r : D ↪ Address ⊕ E) (H : Digests) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) (s : (D × DigestResponse) ⊕ (D × ExpansionResponse)) :
    lane r (Choice.perm (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) Xd) s) =
      Sum.map (oracleEquiv H) (lanePerm hE Xd) (lane r s) := by
  rcases s with p | p
  · change Sum.map id Sum.inl (Width.split r (oracleEquiv (Sum.elim H hE ∘ r) p)) =
      Sum.map (oracleEquiv H) (lanePerm hE Xd) (Sum.map id Sum.inl (Width.split r p))
    rw [Width.split_oracleEquiv]
    rcases Width.split r p with _ | _ <;> rfl
  · rfl

/-- One coherent-choice layer of width `P` becomes one private H layer of width `P`. -/
noncomputable def hideX (P : ℕ) (r : D ↪ Address ⊕ E) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) :
    Compiler (reg P (choiceReg D)) (reg P OnlyH) 1 where
  blk b := Width.laneBlock (Rs := choiceReg D) (R := OnlyH)
    (N := fun _ ↦ Local D E) b b (fun _ ↦ lane r) (fun _ ↦ lane_injective r)
    (fun _ ↦ plus Width.dummyInput) (fun _ ↦ plus_norm Width.dummyInput)
    (fun _ ↦ lanePerm hE Xd)
  cost _ := Width.laneBlock_cost ..

variable {P : ℕ}

/-- **Exact channel.** Against the private H layer, every compiled layer is the coherent-choice
layer of the composed tables. -/
theorem hideX_correct (r : D ↪ Address ⊕ E) (H : Digests) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) (b : Fin P → Unit) :
    (unitaryOracle (act P (hAct H))).run₂ .instruments ((hideX P r hE Xd).blk b) =
      (unitaryOracle (act P (Choice.choiceAct (Choice.romSplit D)
        (romAct (Sum.elim H hE ∘ r) Xd)))).step b :=
  Width.run₂_laneBlock (Rs := choiceReg D) (R := OnlyH)
    (N := fun _ ↦ Local D E) (hAct H) b b _ (fun _ ↦ lane_injective r) _
    (fun _ ↦ plus_norm Width.dummyInput) _
    (act P (Choice.choiceAct (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) Xd)) b)
    (fun _ t ↦ plus_oracleEquiv Width.dummyInput H t)
    (fun s j ↦ lane_perm r H hE Xd (s j))

theorem oracle_hideX (r : D ↪ Address ⊕ E) (H : Digests) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) :
    (hideX P r hE Xd).oracle (unitaryOracle (act P (hAct H))) =
      unitaryOracle (act P (Choice.choiceAct (Choice.romSplit D)
        (romAct (Sum.elim H hE ∘ r) Xd))) :=
  Compiler.oracle_unitary _ (hideX_correct r H hE Xd)

/-- Per-table equality of the output law, including the chronological signing log. -/
theorem law_hideX (r : D ↪ Address ⊕ E) (H : Digests) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) (h : Honest)
    (a : Adversary P (choiceReg D)) :
    law (act P (hAct H)) h ((hideX P r hE Xd).compile a) =
      law (act P (Choice.choiceAct (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) Xd))) h a := by
  rw [law, law, Compiler.lawOf_compile, oracle_hideX]

/-- Per-table equality of the success mass. -/
theorem win_hideX (r : D ↪ Address ⊕ E) (H : Digests) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) (h : Honest)
    (a : Adversary P (choiceReg D)) :
    win (act P (hAct H)) h ((hideX P r hE Xd).compile a) =
      win (act P (Choice.choiceAct (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) Xd))) h a :=
  Compiler.win_compile _ (hideX_correct r H hE Xd) h a

/-- The same width, number of layers and signing requests. -/
theorem bounded_hideX (r : D ↪ Address ⊕ E) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) {q s : ℕ}
    {a : Adversary P (choiceReg D)} (ha : Bounded a q s) :
    Bounded ((hideX P r hE Xd).compile a) q s := by
  simpa using (hideX P r hE Xd).bounded ha

/-- The private H-only game of width `P`: the signer uses detached material, and the only
oracle is the layer of `H` on the internal addresses. -/
noncomputable def privateWin (p : Profile) (b : Adversary P OnlyH) : ℝ≥0∞ :=
  avg fun H : Digests ↦ avg fun W ↦ avg fun T ↦ avg fun R ↦
    win (act P (hAct H)) (detached p (publicH H) W T R) b

/-- The detached coherent-choice experiment with fixed complement `hE` and fixed X-side `Xd` is
the private game of the compiled adversary. -/
theorem detached_eq (p : Profile) (r : D ↪ Address ⊕ E) (hE : E → DigestResponse)
    (Xd : D → ExpansionResponse) (a : Adversary P (choiceReg D)) :
    (avg fun H : Digests ↦ avg fun W ↦ avg fun T ↦ avg fun R ↦
      win (act P (Choice.choiceAct (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) Xd)))
        (detached p (publicH H) W T R) a) =
      privateWin p ((hideX P r hE Xd).compile a) := by
  simp only [privateWin, win_hideX]

/-- **Transfer.** A uniform bound for the private H-only game at `(q, s)` bounds the detached
coherent-choice experiment at the same `(P, q, s)`. -/
theorem detached_le (p : Profile) {q s : ℕ} {ε : ℝ≥0∞}
    (inner : ∀ b : Adversary P OnlyH, Bounded b q s → privateWin p b ≤ ε)
    (r : D ↪ Address ⊕ E) (hE : E → DigestResponse) (Xd : D → ExpansionResponse)
    {a : Adversary P (choiceReg D)} (ha : Bounded a q s) :
    (avg fun H : Digests ↦ avg fun W ↦ avg fun T ↦ avg fun R ↦
      win (act P (Choice.choiceAct (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) Xd)))
        (detached p (publicH H) W T R) a) ≤ ε := by
  rw [detached_eq]
  exact inner _ (bounded_hideX r hE Xd ha)

end leanSphincs.QuantumGame.Parallel.Qrom

end
