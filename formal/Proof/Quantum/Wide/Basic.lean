module

public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.Chunk.Count
public import Proof.Quantum.Games.Direct

@[expose] public section

/-!
# Adversaries whose rounds have any width

A round of a wide adversary is one direct call of the port `⟨w, b⟩ : Σ w, Fin w → I`, on the
register `Parallel.reg w R b` of its `w` slots, slot `j` on the scalar port `b j`. Rounds of
different widths may follow each other in any order, chosen adaptively. Two charges count a path:
`direct` its rounds and `slots` the sum of their widths.

`serial W a` replaces each round of at most `W` slots by its serial calls, as the parallel
`callMacro` of that width (`expand_queryBind_direct`); a wider round becomes the empty block, which
an adversary with at most `W` slots in all never reaches. The expansion makes at most as many scalar
calls as the adversary has slots (`bounded_serial`), and has the law of the wide adversary against
the pointwise action (`law_serial`, `sampledWin_serial`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Wide

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

variable {I : Type}

/-- A round: its number of slots and the scalar port of each slot. -/
abbrev Port (I : Type) := Σ w : ℕ, Fin w → I

/-- The register of a round: one factor per slot. -/
abbrev reg (R : I → QReg) (x : Port I) : QReg := Parallel.reg x.1 R x.2

variable {R : I → QReg}

abbrev Adversary (R : I → QReg) := QuantumGame.Adversary (reg R)

/-- The slots of a command: the width of a round, `0` for a signing request. -/
def slots : QuantumGame.Port (Port I) → ℕ
  | .direct x => x.1
  | .sign _ => 0

/-- Path budgets: at most `d` rounds, `W` slots in all and `s` signing requests. -/
def Bounded (a : Adversary R) (d W s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) d ∧
    IFreeM.IsChargeBound (a pk) (charge slots) W ∧
    IFreeM.IsChargeBound (a pk) (charge signing) s

/-- Every slot of a round acts by the scalar action of its port. -/
def act (A : QuantumGame.Action R) : QuantumGame.Action (reg R) :=
  fun x ↦ Parallel.act x.1 A x.2

noncomputable def oracle (A : QuantumGame.Action R) : QuantumRuntime (directSpec (reg R)) :=
  unitaryOracle (act A)

/-! ## The serial expansion -/

/-- The block of a round: its serial calls if it has at most `W` slots, else nothing. -/
noncomputable def blk (W : ℕ) (x : Port I) : Block R (reg R x) :=
  if x.1 ≤ W then (Parallel.compiler x.1 R).blk x.2 else QuantumComp₂.pure ()

theorem blk_of_le {W : ℕ} {x : Port I} (h : x.1 ≤ W) :
    blk (R := R) W x = (Parallel.compiler x.1 R).blk x.2 := by
  simp only [blk, h, ite_true]

theorem blk_of_not_le {W : ℕ} {x : Port I} (h : ¬ x.1 ≤ W) :
    blk (R := R) W x = QuantumComp₂.pure () := by
  simp only [blk, h, ite_false]

/-- A round makes at most one scalar call per slot. -/
theorem isTotalQueryBound_blk (W : ℕ) (x : Port I) :
    QuantumComp.IsTotalQueryBound (blk (R := R) W x) x.1 := by
  by_cases h : x.1 ≤ W
  · rw [blk_of_le h]
    exact (Parallel.compiler x.1 R).cost x.2
  · rw [blk_of_not_le h]
    exact IFreeM.isChargeBound_pure _ _

/-- Rounds of at most `W` slots as their serial calls. -/
noncomputable def compiler (W : ℕ) (R : I → QReg) : Compiler (reg R) R W where
  blk := blk W
  cost x := by
    by_cases h : x.1 ≤ W
    · exact (isTotalQueryBound_blk W x).mono h
    · rw [blk_of_not_le h]
      exact IFreeM.isChargeBound_pure _ _

/-- Replace every round of a program by its serial calls. -/
noncomputable def expand (W : ℕ) {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg R)) X A) :
    QuantumComp LocalSig.instruments.{0} (QuantumGame.spec R) X A :=
  (compiler W R).translate x

/-- The serial expansion of a wide adversary. -/
noncomputable def serial (W : ℕ) (a : Adversary R) : QuantumGame.Adversary R :=
  (compiler W R).compile a

theorem serial_apply (W : ℕ) (a : Adversary R) (pk : PK) : serial W a pk = expand W (a pk) :=
  rfl

section unfold

variable {A B : QReg} {α : Type} (W : ℕ)

theorem expand_pure (a : α) :
    expand W (QuantumComp₂.pure a : QComp (QuantumGame.spec (reg R)) A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem expand_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (QuantumGame.spec (reg R)) (LocalSig.instruments.{0}.next o c) B α) :
    expand W (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ expand W (k c) :=
  rfl

theorem expand_queryBind_sign (m : Req) (E : QReg) (ℓ : A ≃ U × E)
    (k : Resp → QComp (QuantumGame.spec (reg R)) (QReg.of (U × E)) B α) :
    expand W (QuantumComp₂.queryBind (spec := QuantumGame.spec (reg R)) (.sign m) E ℓ k) =
      QuantumComp₂.queryBind (spec := QuantumGame.spec R) (.sign m) E ℓ fun r ↦ expand W (k r) :=
  rfl

/-- **A round of at most `W` slots** expands to the parallel `callMacro` of its width. -/
theorem expand_queryBind_direct {w : ℕ} (hw : w ≤ W) (i : Fin w → I) (E : QReg)
    (ℓ : A ≃ Parallel.reg w R i × E)
    (k : Unit → QComp (QuantumGame.spec (reg R)) (QReg.of (Parallel.reg w R i × E)) B α) :
    expand W (QuantumComp₂.queryBind (spec := QuantumGame.spec (reg R))
        (.direct (⟨w, i⟩ : Port I)) E ℓ k) =
      (Parallel.callMacro i E ℓ).bind fun _ ↦ expand W (k ()) := by
  have hb : (compiler W R).blk ⟨w, i⟩ = (Parallel.compiler w R).blk i := blk_of_le hw
  refine (QuantumComp.bind_assoc _ _ _).trans ?_
  change QuantumComp.bind (embed (frameBlock ((compiler W R).blk ⟨w, i⟩) E ℓ)) _ = _
  rw [hb]
  exact congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ by
    obtain ⟨h, ⟨⟩⟩ := l
    subst h
    rfl)

/-- The expansion commutes with logging the signing requests. -/
theorem logSigns_expand {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u)
    (x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg R)) X A) (log : Log) :
    logSigns leaf (expand W x) log = expand W (logSigns leaf x log) :=
  (compiler W R).logSigns_translate leaf x log

end unfold

/-! ## Charges and laws -/

/-- A path with at most `n` slots expands to at most `n` scalar direct calls. -/
theorem isChargeBound_expand_direct (W : ℕ) {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg R)) X A} {n : ℕ}
    (h : IFreeM.IsChargeBound x (charge slots) n) :
    IFreeM.IsChargeBound (expand W x) (charge direct) n :=
  IFreeM.IsChargeBound.substitute (compiler W R).subst (fun A a ↦ by
      rcases a with o | ⟨x | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact (IFreeM.isChargeBound_bind
          (isChargeBound_embed_direct (isTotalQueryBound_frameBlock
            (isTotalQueryBound_blk (R := R) W x) E ℓ))
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by simp [charge, slots])
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩) h

/-- The expansion makes the same signing requests. -/
theorem isChargeBound_expand_signing (W : ℕ) {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg R)) X A} {s : ℕ}
    (h : IFreeM.IsChargeBound x (charge signing) s) :
    IFreeM.IsChargeBound (expand W x) (charge signing) s :=
  IFreeM.IsChargeBound.substitute (compiler W R).subst (fun A a ↦ by
      rcases a with o | ⟨x | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact IFreeM.isChargeBound_bind (n₂ := 0)
          (isChargeBound_embed_signing (frameBlock ((compiler W R).blk x) E ℓ) 0)
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0
      · exact ⟨le_rfl, fun _ ↦ trivial⟩) h

/-- `n` slots and `s` signing requests become at most `n` scalar direct calls and `s` signing
requests. -/
theorem bounded_serial (W : ℕ) {a : Adversary R} {d n s : ℕ} (h : Bounded a d n s) :
    QuantumGame.Bounded (serial W a) n s :=
  fun pk ↦ ⟨isChargeBound_expand_direct W (h pk).2.1, isChargeBound_expand_signing W (h pk).2.2⟩

/-- Against a unitary scalar oracle, the blocks of rounds of at most `W` slots run as the
pointwise action. -/
theorem compiler_oracle_step_unitary (W : ℕ) (A : QuantumGame.Action R) {x : Port I}
    (h : x.1 ≤ W) :
    ((compiler W R).oracle (unitaryOracle A)).step x = (oracle A).step x := by
  change (unitaryOracle A).run₂ .instruments (blk W x) = _
  rw [blk_of_le h, Parallel.compiler_blk, Parallel.run₂_serialPrefix_unitary,
    Parallel.prefixPerm_full]
  rfl

/-- **Agreement on the rounds that occur.** Against a unitary scalar oracle, an adversary with at
most `W` slots on every path has the same law against the blocks of `compiler W R` as against the
pointwise action. -/
theorem lawOf_compiler_oracle (W : ℕ) (A : QuantumGame.Action R) (h : Honest) {a : Adversary R}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge slots) W) :
    lawOf ((compiler W R).oracle (unitaryOracle A)) h a = lawOf (oracle A) h a := by
  have hr : (runtimeOf ((compiler W R).oracle (unitaryOracle A)) h.sign).run .instruments
      (logged (a h.pk)) = (runtimeOf (oracle A) h.sign).run .instruments (logged (a h.pk)) :=
    Chunk.run_withStep_eq (runtimeOf (oracle A) h.sign)
      (fun port ↦ (runtimeOf ((compiler W R).oracle (unitaryOracle A)) h.sign).step port)
      (charge slots) slots (fun _ _ _ _ ↦ rfl)
      (fun port hp ↦ by
        cases port with
        | direct x => exact compiler_oracle_step_unitary W A hp
        | sign m => rfl)
      (charge_logSigns _ [] (ha h.pk))
  have hr₂ : (runtimeOf ((compiler W R).oracle (unitaryOracle A)) h.sign).run₂ .instruments
      (logged (a h.pk)) = (runtimeOf (oracle A) h.sign).run₂ .instruments (logged (a h.pk)) := by
    unfold QuantumRuntime.run₂
    rw [hr]
    rfl
  let : MeasurableSpace Output := ⊤
  exact congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod
    (unitaryOracle A).init)) hr₂

/-- **Exact serialization of the law**, for an adversary with at most `W` slots on every path. -/
theorem law_serial (W : ℕ) (A : QuantumGame.Action R) (h : Honest) {a : Adversary R}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge slots) W) :
    law A h (serial W a) = law (act A) h a :=
  ((compiler W R).lawOf_compile _ h a).trans (lawOf_compiler_oracle W A h ha)

theorem win_serial (W : ℕ) (A : QuantumGame.Action R) (h : Honest) {a : Adversary R}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge slots) W) :
    win A h (serial W a) = win (act A) h a := by
  change law A h (serial W a) _ = law (act A) h a _
  rw [law_serial W A h ha]

end leanSphincs.QuantumGame.Wide
