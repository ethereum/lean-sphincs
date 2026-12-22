module

public import Proof.Quantum.Wide.Basic
public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Multi.Inline
public import Proof.Quantum.Multi.Serial

/-!
# Multi-user adversaries whose rounds have any width

A tagged adversary over the round registers `Wide.reg R`: each direct call is a round
`⟨w, b⟩ : Σ w, Fin w → I` of `w` slots, and rounds of different widths may follow each other in any
order. `Bounded a d W B s` caps every path at `d` rounds, `W` slots in all, `B` signing requests in
all and `s` requests to the user selected at the leaf.

`serial W a` replaces each round of at most `W` slots by its serial calls (`Wide.compiler`, as in
the single-key case) and keeps the tagged signing requests. The expansion makes at most `W` scalar
calls (`taggedBounded_serial`), and against a unitary scalar oracle it has the law of the wide
adversary against the pointwise action (`lawOf_serial_unitary`, `winOf_serial_unitary`).
-/

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

/-- `Capped` for a scalar tagged adversary with at most `W` direct calls on every path: the
physical estimates are calibrated for total budgets at most `n * 2^27`. -/
structure TaggedCapped {J : Type} {T : J → QReg} {n : ℕ} (a : TaggedAdversary n T) (W B s : ℕ) :
    Prop where
  bound : TaggedBounded a W B s
  total : B ≤ n * 2^27

theorem TaggedCapped.tighten {J : Type} {T : J → QReg} {n : ℕ} {a : TaggedAdversary n T}
    {W B s : ℕ} (ha : TaggedCapped a W B s) : TaggedBounded a W (min B (n * 2^27)) s := by
  rw [min_eq_left ha.total]
  exact ha.bound

end leanSphincs.QuantumGame.Multi

namespace leanSphincs.QuantumGame.Multi.Wide

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

variable {I : Type} {n : ℕ} {R : I → QReg}

abbrev Adversary (n : ℕ) (R : I → QReg) := TaggedAdversary n (QuantumGame.Wide.reg R)

/-- The slots of a command: the width of a round, `0` for a signing request. -/
def slots : TaggedPort n (QuantumGame.Wide.Port I) → ℕ
  | .direct x => x.1
  | .sign .. => 0

/-- Path budgets: at most `d` rounds, `W` slots, `B` signing requests in all, and `s` requests to
the user selected at the leaf. -/
def Bounded (a : Adversary n R) (d W B s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) d ∧
    IFreeM.IsChargeBound (a pk) (charge slots) W ∧
    IFreeM.IsChargeBound (a pk) (charge signing) B ∧
    TargetBound s 0 (a pk)

/-- The serial expansion: each round of at most `W` slots as its serial calls. -/
noncomputable def serial (W : ℕ) (a : Adversary n R) : TaggedAdversary n R :=
  compile (QuantumGame.Wide.compiler W R) a

/-- Replace every round of at most `W` slots of a tagged program by its serial calls. -/
noncomputable def expand (W : ℕ) {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (taggedSpec n (QuantumGame.Wide.reg R)) X A) :
    QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A :=
  Compile.translate (QuantumGame.Wide.compiler W R) x

theorem serial_apply (W : ℕ) (a : Adversary n R) (pk : Fin n → PK) :
    serial W a pk = expand W (a pk) :=
  rfl

/-- The block of a round of at most `W` slots is its serial calls. -/
theorem block_of_le {W w : ℕ} (hw : w ≤ W) (i : Fin w → I) (E : QReg) {A : QReg}
    (ℓ : A ≃ Parallel.reg w R i × E) :
    Compile.block (n := n) (QuantumGame.Wide.compiler W R) (⟨w, i⟩ : QuantumGame.Wide.Port I) E ℓ =
      callMacro i E ℓ := by
  unfold Compile.block callMacro Compile.block
  congr 2
  exact QuantumGame.Wide.blk_of_le hw

/-- A round of at most `W` slots, followed by its continuation. -/
theorem expand_queryBind_direct {W w : ℕ} (hw : w ≤ W) (i : Fin w → I) (E : QReg) {A B : QReg}
    {α : Type} (ℓ : A ≃ Parallel.reg w R i × E)
    (k : Unit → QComp (taggedSpec n (QuantumGame.Wide.reg R))
      (QReg.of (Parallel.reg w R i × E)) B α) :
    expand W (QuantumComp₂.queryBind (spec := taggedSpec n (QuantumGame.Wide.reg R))
      (.direct (⟨w, i⟩ : QuantumGame.Wide.Port I)) E ℓ k) =
      (callMacro i E ℓ).bind fun _ ↦ expand W (k ()) := by
  rw [← block_of_le hw]
  exact (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ by
      obtain ⟨h, ⟨⟩⟩ := l
      subst h
      rfl))

/-- The expansion commutes with logging the tagged signing requests. -/
theorem logSigns_expand (W : ℕ) {X Y : QReg → Type} {A : QReg} (leaf : ∀ u, X u → Log n → Y u)
    (x : QuantumComp LocalSig.instruments.{0} (taggedSpec n (QuantumGame.Wide.reg R)) X A)
    (log : Log n) :
    logSigns leaf (expand W x) log = expand W (logSigns leaf x log) :=
  Compile.logSigns_translate _ leaf x log

/-- A path with at most `m` slots expands to at most `m` scalar direct calls. -/
theorem isChargeBound_translate_direct (W : ℕ) {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (taggedSpec n (QuantumGame.Wide.reg R)) X A} {m : ℕ}
    (h : IFreeM.IsChargeBound x (charge slots) m) :
    IFreeM.IsChargeBound (Compile.translate (QuantumGame.Wide.compiler W R) x) (charge direct) m :=
  IFreeM.IsChargeBound.substitute (Compile.subst (QuantumGame.Wide.compiler W R)) (fun A a ↦ by
      rcases a with o | ⟨x | ⟨u, m⟩, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact (IFreeM.isChargeBound_bind
          (isChargeBound_embed_direct (isTotalQueryBound_frameBlock
            (QuantumGame.Wide.isTotalQueryBound_blk (R := R) W x) E ℓ))
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by simp [charge, slots])
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩) h

/-- `W` slots become at most `W` scalar direct calls, with the same total and target signing
caps. -/
theorem taggedBounded_serial (W : ℕ) {a : Adversary n R} {d m B s : ℕ} (h : Bounded a d m B s) :
    TaggedBounded (serial W a) m B s := fun pk ↦
  ⟨isChargeBound_translate_direct W (h pk).2.1,
    isChargeBound_compile_signing _ (h pk).2.2.1,
    Compile.targetBound_translate _ (h pk).2.2.2⟩

/-- The physical estimates are calibrated for total budgets at most `n * 2^27`. -/
structure Capped (a : Adversary n R) (d W B s : ℕ) : Prop where
  bound : Bounded a d W B s
  total : B ≤ n * 2^27

theorem Capped.tighten {a : Adversary n R} {d W B s : ℕ} (ha : Capped a d W B s) :
    Bounded a d W (min B (n * 2^27)) s := by
  rw [min_eq_left ha.total]
  exact ha.bound

/-- The serial expansion of a capped wide adversary is capped at `W` scalar calls. -/
theorem Capped.serial (W : ℕ) {a : Adversary n R} {d B s : ℕ} (ha : Capped a d W B s) :
    TaggedCapped (serial W a) W B s :=
  ⟨taggedBounded_serial W ha.bound, ha.total⟩

/-- **Agreement on the rounds that occur.** Against a unitary scalar oracle, a tagged adversary
with at most `W` slots on every path has the same law against the blocks of `Wide.compiler W R`
as against the pointwise action. -/
theorem lawOf_compiler_oracle (W : ℕ) (A : QuantumGame.Action R) (h : Honest n)
    {a : Adversary n R} (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge slots) W) :
    lawOf ((QuantumGame.Wide.compiler W R).oracle (unitaryOracle A)) h a =
      lawOf (QuantumGame.Wide.oracle A) h a := by
  have hr : (runtimeOf ((QuantumGame.Wide.compiler W R).oracle (unitaryOracle A))
        fun u ↦ (h u).sign).run .instruments (logged (a fun u ↦ (h u).pk)) =
      (runtimeOf (QuantumGame.Wide.oracle A) fun u ↦ (h u).sign).run .instruments
        (logged (a fun u ↦ (h u).pk)) :=
    Chunk.run_withStep_eq (runtimeOf (QuantumGame.Wide.oracle A) fun u ↦ (h u).sign)
      (fun port ↦ (runtimeOf ((QuantumGame.Wide.compiler W R).oracle (unitaryOracle A))
        fun u ↦ (h u).sign).step port)
      (charge slots) slots (fun _ _ _ _ ↦ rfl)
      (fun port hp ↦ by
        cases port with
        | direct x => exact QuantumGame.Wide.compiler_oracle_step_unitary W A hp
        | sign u m => rfl)
      (charge_logSigns _ [] (ha _))
  have hr₂ : (runtimeOf ((QuantumGame.Wide.compiler W R).oracle (unitaryOracle A))
        fun u ↦ (h u).sign).run₂ .instruments (logged (a fun u ↦ (h u).pk)) =
      (runtimeOf (QuantumGame.Wide.oracle A) fun u ↦ (h u).sign).run₂ .instruments
        (logged (a fun u ↦ (h u).pk)) := by
    unfold QuantumRuntime.run₂
    rw [hr]
    rfl
  let : MeasurableSpace (Output n) := ⊤
  exact congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod
    (unitaryOracle A).init)) hr₂

/-- **Exact serialization of the law**, for a tagged adversary with at most `W` slots on every
path. -/
theorem lawOf_serial_unitary (W : ℕ) (A : QuantumGame.Action R) (h : Honest n)
    {a : Adversary n R} (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge slots) W) :
    lawOf (unitaryOracle A) h (serial W a) = lawOf (QuantumGame.Wide.oracle A) h a :=
  (lawOf_compile _ _ h a).trans (lawOf_compiler_oracle W A h ha)

theorem winOf_serial_unitary (W : ℕ) (A : QuantumGame.Action R) (h : Honest n)
    {a : Adversary n R} (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge slots) W) :
    winOf (unitaryOracle A) h (serial W a) = winOf (QuantumGame.Wide.oracle A) h a := by
  rw [winOf, winOf, lawOf_serial_unitary W A h ha]

end leanSphincs.QuantumGame.Multi.Wide
