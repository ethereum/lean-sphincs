module

public import Proof.Qrom.Material
public import Proof.Qrom.Parallel.Instances
public import Proof.Quantum.Private.Agreement
public import Proof.Quantum.Games.Orthogonal
public import Proof.Quantum.Parallel.Compare

@[expose] public section

/-!
# Both hidden-key comparisons on coherent product slots

The short tables and their complements are sampled once, outside the whole game
(`avg_route_honest`); the adversary stays on its own input type `D` and every lane acts by the
composed tables `Sum.elim H hE ∘ r` and `Sum.elim X xE ∘ r` (`routed`). The two hops, the SHAKE
expansion first and then the PRF, compare the whole batch as one basis input: a lane changes only
if it carries the single hidden seed, so the batch density is `P / 2^256` and each hop costs
`2 q √P / 2^128` (`routed_root`). Nothing is routed into internal ports before comparing.

What remains is the detached experiment for fixed `X` and fixed complements (`detachedWin`): the
original adversary against the same routed batch, signing from detached expansion material and
memoized bases. `choiceDecouple` turns a uniform bound on it into a bound on the coherent game.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrom

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec Private Compare QuantumGame.Qrom
open scoped ENNReal

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] {P : ℕ}

/-- Every lane reads the short tables through `r` and the complements elsewhere. -/
noncomputable def routed (P : ℕ) (r : D ↪ Address ⊕ E) (H : Digests) (hE : E → DigestResponse)
    (X : Expansions) (xE : E → ExpansionResponse) : QuantumGame.Action (reg P (choiceReg D)) :=
  act P (Choice.choiceAct (Choice.romSplit D) (romAct (Sum.elim H hE ∘ r) (Sum.elim X xE ∘ r)))

/-- The detached experiment at fixed `X` and fixed complements. -/
noncomputable def detachedWin (p : Profile) (r : D ↪ Address ⊕ E) (hE : E → DigestResponse)
    (X : Expansions) (xE : E → ExpansionResponse) (a : Adversary P (choiceReg D)) : ℝ≥0∞ :=
  avg fun H : Digests ↦ avg fun W ↦ avg fun T ↦ avg fun R ↦
    win (routed P r H hE X xE) (detached p (publicH H) W T R) a

/-- `r` is a fixed injection of addresses. The honest algorithms read only short inputs, which
it sends to their exact internal addresses; the complements are never conditioned on. -/
theorem avg_route_honest (enc : Bytes → D) (r : D ↪ Address ⊕ E)
    (hr : ∀ m : Bytes, m.length ≤ 688 → r (enc m) = .inl (address m)) (p : Profile)
    (f : (D → DigestResponse) → (D → ExpansionResponse) → Honest → ℝ≥0∞) :
    (avg fun H ↦ avg fun X ↦ avg fun s ↦ f H X (honest p s (romHashes enc H X))) =
      avg fun hE : E → DigestResponse ↦ avg fun xE : E → ExpansionResponse ↦
        avg fun H : Digests ↦ avg fun X : Expansions ↦ avg fun s ↦
          f (Sum.elim H hE ∘ r) (Sum.elim X xE ∘ r) (honest p s (romHashes address H X)) := by
  rw [avg_route r]
  apply avg_congr
  intro h
  conv_rhs => rw [avg_comm]
  apply avg_congr
  intro H
  rw [avg_route r]
  refine avg_congr fun x ↦ avg_congr fun X ↦ avg_congr fun s ↦ ?_
  refine congrArg (f _ _) ?_
  exact honest_rom_eq p s enc address (fun m hm ↦ by rw [Function.comp_apply, hr m hm]; rfl)
    (fun m hm ↦ by rw [Function.comp_apply, hr m hm]; rfl)

/-- Exchange the decoded key material for the full extracted expansion, for any payoff. -/
theorem middle_eq (p : Profile) (F : Digests → Expansions → Honest → ℝ≥0∞) :
    (avg fun X : Expansions ↦ avg fun W ↦ avg fun T ↦ avg fun H : Digests ↦ avg fun k ↦
      F H X (middle p (publicH H) W k T)) =
      avg fun H ↦ avg fun X ↦ avg fun v ↦ F H X (extracted p v H) := by
  conv_rhs => rw [avg_comm]
  refine avg_congr fun X ↦ ?_
  let G := fun H W k T ↦ F H X (middle p (publicH H) W k T)
  have eq (H : Digests) : (avg fun v ↦ F H X (extracted p v H)) =
      avg fun W ↦ avg fun T ↦ avg fun k ↦ G H W k T := by
    refine (avg_keys (G H)).trans (avg_congr fun W ↦ ?_)
    rw [avg_comm]
  rw [avg_congr eq]
  conv_rhs => rw [avg_comm]
  exact avg_congr fun W ↦ avg_comm _

theorem perm_inl {F : Type} [Fintype F] [DecidableEq F] (H : F → DigestResponse)
    (X : F → ExpansionResponse) (d : F) (y : DigestResponse) :
    Choice.perm (Choice.romSplit F) (romAct H X) (Sum.inl (d, y) : Choice.romChoiceReg F) =
      Sum.inl (d, y + H d) := rfl

theorem perm_inr {F : Type} [Fintype F] [DecidableEq F] (H : F → DigestResponse)
    (X : F → ExpansionResponse) (d : F) (y : ExpansionResponse) :
    Choice.perm (Choice.romSplit F) (romAct H X) (Sum.inr (d, y) : Choice.romChoiceReg F) =
      Sum.inr (d, y + X d) := rfl

theorem romAct_false (H : Digests) (X : Expansions) (z : Address) (y : DigestResponse) :
    romAct H X false ((z, y) : Address × DigestResponse) = (z, y + H z) := rfl

theorem romAct_true (H : Digests) (X : Expansions) (z : Address) (y : ExpansionResponse) :
    romAct H X true ((z, y) : Address × ExpansionResponse) = (z, y + X z) := rfl

/-- One lane: an external address never changes, an internal one changes only when the scalar
port at its internal address does. -/
theorem avg_changed_slot {Θ : Type} [Fintype Θ] (r : D ↪ Address ⊕ E) (H : Digests)
    (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    (H' : Θ → Digests) (X' : Θ → Expansions) {δ : ℝ≥0∞}
    (hb : ∀ i z, avg (fun t ↦ flag (romAct H X i z ≠ romAct (H' t) (X' t) i z)) ≤ δ)
    (c : Choice.romChoiceReg D) :
    avg (fun t ↦ flag (Choice.perm (Choice.romSplit D)
        (romAct (Sum.elim H hE ∘ r) (Sum.elim X xE ∘ r)) c ≠
      Choice.perm (Choice.romSplit D)
        (romAct (Sum.elim (H' t) hE ∘ r) (Sum.elim (X' t) xE ∘ r)) c)) ≤ δ := by
  have h0 : avg (fun _ : Θ ↦ (0 : ℝ≥0∞)) ≤ δ := by simp [avg]
  rcases c with ⟨d, y⟩ | ⟨d, y⟩ <;> rcases hd : r d with z | e
  · refine (avg_mono fun t ↦ flag_mono ?_).trans (hb false (z, y))
    rw [perm_inl, perm_inl, romAct_false, romAct_false]
    simp [hd]
    exact fun hne e ↦ hne (add_left_cancel (congrArg Prod.snd e))
  · refine (avg_mono fun t ↦ (flag_false ?_).le).trans h0
    rw [perm_inl, perm_inl]
    simp [hd]
  · refine (avg_mono fun t ↦ flag_mono ?_).trans (hb true (z, y))
    rw [perm_inr, perm_inr, romAct_true, romAct_true]
    simp [hd]
    exact fun hne e ↦ hne (add_left_cancel (congrArg Prod.snd e))
  · refine (avg_mono fun t ↦ (flag_false ?_).le).trans h0
    rw [perm_inr, perm_inr]
    simp [hd]

/-- The whole batch, as one basis input: lane density `δ` gives `P * δ`. -/
theorem avg_changed_routed {Θ : Type} [Fintype Θ] (r : D ↪ Address ⊕ E) (H : Digests)
    (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    (H' : Θ → Digests) (X' : Θ → Expansions) {δ : ℝ≥0∞}
    (hb : ∀ i z, avg (fun t ↦ flag (romAct H X i z ≠ romAct (H' t) (X' t) i z)) ≤ δ)
    (i : Fin P → Unit) (v : reg P (choiceReg D) i) :
    avg (fun t ↦ flag (routed P r H hE X xE i v ≠ routed P r (H' t) hE (X' t) xE i v)) ≤
      P * δ :=
  avg_changed_act (Choice.choiceAct (Choice.romSplit D)
      (romAct (Sum.elim H hE ∘ r) (Sum.elim X xE ∘ r)))
    (fun t ↦ Choice.choiceAct (Choice.romSplit D)
      (romAct (Sum.elim (H' t) hE ∘ r) (Sum.elim (X' t) xE ∘ r)))
    (fun _ c ↦ avg_changed_slot r H hE X xE H' X' hb c) i v

/-- **Both hops** at fixed complements, against one and the same batched adversary. -/
theorem routed_root (p : Profile) (r : D ↪ Address ⊕ E) (hE : E → DigestResponse)
    (xE : E → ExpansionResponse) {q s : ℕ} {a : Adversary P (choiceReg D)} (ha : Bounded a q s) :
    (avg fun H : Digests ↦ avg fun X : Expansions ↦ avg fun k ↦
      win (routed P r H hE X xE) (honest p k (romHashes address H X)) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun X ↦ detachedWin p r hE X xE a) ^ (2⁻¹ : ℝ) +
        4 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 128 := by
  have shake := avg_shift _ (fun H ↦ avg fun X ↦ avg fun v ↦
      win (routed P r H hE X xE) (extracted p v H) a) _ fun H ↦
    compare_fill (fun X ↦ routed P r H hE X xE) (fun k X ↦ honest p k (romHashes address H X))
      (fun v _ ↦ extracted p v H) (fillX p) ha (avg_fillX p)
      (fun k v X ↦ (matchX p k v H X).honest_eq)
      (fun v X i x ↦ avg_changed_routed r H hE X xE (fun _ ↦ H) (fun k ↦ fillX p k v X)
        (fun i z ↦ avg_changed_fillX p v H X i z) i x)
  have prf : (avg fun H ↦ avg fun X ↦ avg fun v ↦
      win (routed P r H hE X xE) (extracted p v H) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun X : Expansions ↦ avg fun W ↦ avg fun T ↦ avg fun H : Digests ↦ avg fun R ↦
        win (routed P r H hE X xE) (detached p (publicH H) W T R) a) ^ (2⁻¹ : ℝ) +
        2 * q * ((P : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) := by
    rw [← middle_eq p (fun H X g ↦ win (routed P r H hE X xE) g a)]
    refine avg_shift _ _ _ fun X ↦ avg_shift _ _ _ fun W ↦ avg_shift _ _ _ fun T ↦ ?_
    let V := fun H R ↦ win (routed P r H hE X xE) (detached p (publicH H) W T R) a
    have e : (avg fun H ↦ avg fun w ↦ V H (Rof w)) = avg fun H ↦ avg (V H) :=
      avg_congr fun H ↦ avg_bases (V H)
    refine le_trans ?_ (le_of_eq (congrArg (fun z ↦ z ^ (2⁻¹ : ℝ) +
      2 * q * ((P : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) e))
    exact compare_fill (fun H ↦ routed P r H hE X xE) (fun k H ↦ middle p (publicH H) W k T)
      (fun w H ↦ detached p (publicH H) W T (Rof w)) (fillH W) ha (avg_fillH W)
      (fun k w H ↦ (middle_masked p W k w H T).trans (matchH p W k w H T).honest_eq)
      (fun w H i x ↦ avg_changed_routed r H hE X xE (fun k ↦ fillH W k w H) (fun _ ↦ X)
        (fun i z ↦ avg_changed_fillH W w H X i z) i x)
  have reorder : (avg fun X : Expansions ↦ avg fun W ↦ avg fun T ↦ avg fun H : Digests ↦
      avg fun R ↦ win (routed P r H hE X xE) (detached p (publicH H) W T R) a) =
      avg fun X ↦ detachedWin p r hE X xE a := by
    refine avg_congr fun X ↦ ?_
    unfold detachedWin
    conv_rhs => rw [avg_comm]
    exact avg_congr fun W ↦ avg_comm _
  refine shake.trans ((add_le_add_left prf _).trans_eq ?_)
  rw [reorder, hop_width, add_assoc, div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  ring

/-- **Q1 for coherent product slots, any finite `D`.** A bound on the detached experiment,
uniform in the fixed expansion table and the complements, bounds the coherent game. -/
theorem choiceDecouple (p : Profile) (enc : Bytes → D) (hinj : Set.InjOn enc {m | m.length ≤ 688})
    {q s : ℕ} {ε : ℝ≥0∞} {a : Adversary P (choiceReg D)} (ha : Bounded a q s)
    (inner : ∀ r : D ↪ Address ⊕ D,
      (∀ m : Bytes, m.length ≤ 688 → r (enc m) = .inl (address m)) →
      ∀ hE X xE, detachedWin p r hE X xE a ≤ ε) :
    romChoiceAt enc p a ≤ (ε ^ (2⁻¹ : ℝ) + 4 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨r, hr⟩ := exists_route enc hinj
  rw [romChoiceAt_eq, avg_route_honest enc r hr p
    (fun H X g ↦ win (act P (Choice.choiceAct (Choice.romSplit D) (romAct H X))) g a)]
  refine avg_le fun hE ↦ avg_le fun xE ↦ ?_
  have h := (routed_root p r hE xE ha).trans
    (add_le_add (root_mono (avg_le fun X ↦ inner r hr hE X xE)) le_rfl)
  exact square_of_root.symm.le.trans (pow_le_pow_left' h 2)

end leanSphincs.QuantumGame.Parallel.Qrom
