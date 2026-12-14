module

public import Model.Quantum.Oracles
public import Model.RandomPermutationModel
public import Proof.Quantum.Embedding.ClassicalOn

@[expose] public section

/-!
# Classical adversaries of the quantum SUF-CMA game

A classical adversary asks coins, classical queries of a typed oracle specification `Q` and
signing requests: `PK → OracleComp ((unifSpec + Q) + (Req →ₒ Resp)) F`. A `Calls R Q` says how a
query `t` of `Q` is asked of the quantum game's direct ports: at the port `port t`, from the basis
input `enc t`, its answer decoded from the port's output by `dec t`. The embedded adversary
`C.embed adv` asks every query classically (`Calls.impl`): coins by uniform coins, a query by a
basis call, a signing request by the call of its port.

Against a direct runtime that answers each port by a basis map `f` (`AnswersBy`), as the oracle of
a fixed action does (`answersBy_unitaryOracle`), the embedded adversary with its signing log runs
as the classical algorithm with answers `ans t = dec t (f (port t) (enc t))` and its signing
requests answered and logged (`classicalRun`): the laws of forgery and log agree
(`lawOf_embed_apply`, `law_embed`), so do the winning masses (`winOf_embed`, `win_embed`). All-path
classical budgets `Model.QueryCostAtMost` on direct queries and signing requests become the game's
`Bounded` (`bounded_embed`).
-/

open OracleComp OracleSpec MeasureTheory IPFunctor Quantum Matrix
open Quantum.Qrom (DigestResponse ExpansionResponse)
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumGame.Embedding

variable {I : Type} {R : I → QReg} {ι : Type} {Q : OracleSpec.{0, 0} ι}

/-! ## The classical interface -/

/-- How a classical query `t` of `Q` is asked of the direct ports: at `port t`, on the basis input
`enc t`, its answer decoded from the port's output by `dec t`. -/
structure Calls (R : I → QReg) (Q : OracleSpec.{0, 0} ι) where
  /-- The direct port that answers `t`. -/
  port : ι → I
  /-- The basis input of the port for `t`. -/
  enc : (t : ι) → R (port t)
  /-- The answer to `t`, read from the port's output. -/
  dec : (t : ι) → R (port t) → Q.Range t

/-- The oracles of a classical adversary: coins, the queries of `Q` and the signing oracle. -/
abbrev ClassicalSpec (Q : OracleSpec.{0, 0} ι) := (unifSpec + Q) + (Req →ₒ Resp)

/-- A classical adversary: from the public key, an algorithm with coins, `Q` and signing requests
that outputs a forgery. -/
abbrev ClassicalAdversary (Q : OracleSpec.{0, 0} ι) := PK → OracleComp (ClassicalSpec Q) F

/-- The trivial register as the signing port's register beside a trivial remainder. -/
def signSplit (m : Req) : U ≃ (spec R).In (.sign m) × U :=
  (Equiv.prodPUnit Unit).symm

variable (R) in
/-- A signing request `m`: the call of the port `.sign m`, whose classical result is the signer's
answer, then the relabelling back to the trivial register. -/
noncomputable def signCall (m : Req) : QComp (spec R) U U Resp :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec := spec R) (.sign m) U
      (signSplit m)).bind fun b ↦
    (QComp.act (A := QReg.of ((spec R).Out (.sign m) × U)) (B := U)
      (SubInstrument.relabel (signSplit (R := R) m).symm)).bind fun _ ↦
        QuantumComp₂.pure b

/-- **The classical calls of an adversary**: coins by uniform coins, a query `t` of `Q` by a basis
call of `port t` at `enc t` read back by `dec t`, a signing request by the call of its port. -/
noncomputable def Calls.impl (C : Calls R Q) :
    QueryImpl (ClassicalSpec Q) (QComp (spec R) U U)
  | .inl (.inl n) => QComp.coinImpl (spec R) U n
  | .inl (.inr t) => QComp.callBasis (spec := spec R) (.direct (C.port t)) U (C.enc t)
      fun o _ ↦ C.dec t o
  | .inr m => signCall R m

/-- **The quantum adversary of a classical adversary**: the same algorithm, its queries asked by
classical calls (`Calls.impl`). -/
noncomputable def Calls.embed (C : Calls R Q) (adv : ClassicalAdversary Q) : Adversary R :=
  fun pk ↦ (adv pk).toQuantumAt C.impl

/-! ## The classical reference run -/

section Classical

variable {κ : Type} {W : OracleSpec.{0, 0} κ}

/-- The signing oracle answered by `sign`, the request and its answer appended to the log. -/
def signLog (sign : Req → Resp) : QueryImpl (Req →ₒ Resp) (StateT Log (OracleComp W)) :=
  fun m ↦ (fun log ↦ pure (sign m, log ++ [(m, sign m)]) : StateT Log (OracleComp W) Resp)

variable (W) in
/-- The oracles of `W` passed on, the signing oracle answered by `sign` and logged. -/
noncomputable def classicalImpl (sign : Req → Resp) :
    QueryImpl (W + (Req →ₒ Resp)) (StateT Log (OracleComp W)) :=
  QueryImpl.ofLift W (StateT Log (OracleComp W)) + signLog (W := W) sign

/-- The classical run of `oa` from the signing log `log`: the oracles of `W` passed on, each
signing request answered by `sign` and appended to the log; returns the value and the final log. -/
noncomputable def classicalRunFrom (sign : Req → Resp) (log : Log) {α : Type}
    (oa : OracleComp (W + (Req →ₒ Resp)) α) : OracleComp W (α × Log) :=
  (simulateQ (classicalImpl W sign) oa).run log

/-- The classical run from the empty log. -/
noncomputable def classicalRun (sign : Req → Resp) {α : Type}
    (oa : OracleComp (W + (Req →ₒ Resp)) α) : OracleComp W (α × Log) :=
  classicalRunFrom sign [] oa

theorem classicalRun_eq (sign : Req → Resp) {α : Type} (oa : OracleComp (W + (Req →ₒ Resp)) α) :
    classicalRun sign oa = classicalRunFrom sign [] oa :=
  rfl

@[simp]
theorem classicalRunFrom_pure (sign : Req → Resp) (log : Log) {α : Type} (a : α) :
    classicalRunFrom (W := W) sign log (pure a) = pure (a, log) := by
  simp [classicalRunFrom]

@[simp]
theorem classicalRunFrom_query_bind_inl (sign : Req → Resp) (log : Log) {α : Type} (t : κ)
    (k : W.Range t → OracleComp (W + (Req →ₒ Resp)) α) :
    classicalRunFrom sign log (liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= k) =
      liftM (W.query t) >>= fun u ↦ classicalRunFrom sign log (k u) := by
  have h : (liftM (W.query t) : StateT Log (OracleComp W) _).run log =
      (fun u ↦ (u, log)) <$> liftM (W.query t) := rfl
  simp [classicalRunFrom, classicalImpl, h]

@[simp]
theorem classicalRunFrom_query_bind_inr (sign : Req → Resp) (log : Log) {α : Type} (m : Req)
    (k : Resp → OracleComp (W + (Req →ₒ Resp)) α) :
    classicalRunFrom sign log (liftM ((W + (Req →ₒ Resp)).query (.inr m)) >>= k) =
      classicalRunFrom sign (log ++ [(m, sign m)]) (k (sign m)) := by
  have h : (signLog (W := W) sign m).run log = pure (sign m, log ++ [(m, sign m)]) := rfl
  simp [classicalRunFrom, classicalImpl, h]

end Classical

/-- Coins as they are, each query of `Q` answered by `ans`. -/
def answerImpl (ans : (t : ι) → Q.Range t) : QueryImpl (unifSpec + Q) ProbComp
  | .inl n => (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inr t => pure (ans t)

/-! ## Direct runtimes answering by basis maps -/

/-- The direct runtime `O` answers port `i` by the basis map `f i`, beside its private register. -/
def AnswersBy (O : QuantumRuntime (directSpec R)) (f : ∀ i, R i → R i) : Prop :=
  ∀ i, (O.step i).branch () = MatrixMap.conj (basisMatrix (f i) ⊗ₖ (1 : Matrix O.D O.D ℂ))

/-- The oracle of an action answers each port by its permutation. -/
theorem answersBy_unitaryOracle (act : Action R) :
    AnswersBy (unitaryOracle act) fun i ↦ act i := by
  intro i
  change ((SubInstrument.relabel (act i)).frame Unit).branch () = _
  rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj]
  rfl

theorem trace_re_unitaryOracle_init (act : Action R) :
    (unitaryOracle act).init.matrix.trace.re = 1 :=
  (congrArg Complex.re (SubState.trace_basis (A := Unit) ())).trans Complex.one_re

section Branch

variable {O : QuantumRuntime (directSpec R)} (sign : Req → Resp)

/-- A basis call of a direct port against `runtimeOf O sign` whose step branch is the
conjugation by `M`: at the reading `c`, the sum over the outputs `o` read as `c` of the Kraus map
of `1_B ⊗ ⟨o|M|a⟩`. -/
theorem branch_run₂_callBasis_of_conj (i : I)
    {M : Matrix (R i × (runtimeOf O sign).D) (R i × (runtimeOf O sign).D) ℂ}
    (hM : (O.step i).branch () = MatrixMap.conj M)
    (B : QReg) (a : R i) {β : Type} [DecidableEq β] (read : R i → Unit → β) (c : β) :
    ((runtimeOf O sign).run₂ .instruments
      (QComp.callBasis (spec := spec R) (.direct i) B a read)).branch c =
      ∑ o, if read o () = c then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        M.submatrix (fun d ↦ (o, d)) fun d ↦ (a, d)) else 0 := by
  have hM' : ((runtimeOf O sign).step (.direct i)).branch () = MatrixMap.conj M := hM
  rw [QComp.run₂_callBasis, DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit,
    SubInstrument.bind_pure, (runtimeOf O sign).queryStep_branch_eq_conj hM']
  simp only [QComp.callBasisPrep, QComp.callBasisMeasure, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.classical,
    DSubInstrument.branch_map_apply_univ, cast_eq, dite_eq_ite,
    DSubInstrument.branch_frame_apply,
    DSubInstrument.branch_ofKraus_apply, SubInstrument.branch_relabel, ite_true,
    Fintype.sum_unique, ← Finset.sum_filter, MatrixMap.amplify_sum, MatrixMap.amplify_comp,
    MatrixMap.amplify_conj, ← MatrixMap.conj_mul]
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp only [← LinearMap.comp_apply, ← MatrixMap.conj_mul]
  refine congrArg (MatrixMap.conj · ρ) ?_
  have hR : ((single a () (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) *
      basisMatrix (Equiv.uniqueProd B Unit).symm) ⊗ₖ
        (1 : Matrix (runtimeOf O sign).D (runtimeOf O sign).D ℂ) =
      basisMatrix fun x : B × (runtimeOf O sign).D ↦ ((a, x.1), x.2) := by
    ext ⟨⟨i, b⟩, d⟩ ⟨b', d'⟩
    simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type, basisMatrix_apply]
    split_ifs <;> simp_all
  have hL : (basisMatrix (Equiv.uniqueProd B Unit) ⊗ₖ
        (1 : Matrix (runtimeOf O sign).D (runtimeOf O sign).D ℂ)) *
      ((single () o (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ
        (1 : Matrix (runtimeOf O sign).D (runtimeOf O sign).D ℂ)) =
      (basisMatrix fun x : B × (runtimeOf O sign).D ↦ ((o, x.1), x.2))ᴴ := by
    ext ⟨b, d⟩ ⟨⟨i, b'⟩, d'⟩
    simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type, basisMatrix_apply, conjTranspose_apply]
    split_ifs <;>
      simp_all only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, not_and,
        and_imp, Finset.univ_unique, PUnit.default_eq_unit, Equiv.coe_uniqueProd, mul_ite,
        mul_one, mul_zero, ↓reduceIte, Finset.sum_ite_eq', Finset.sum_ite_irrel,
        Finset.sum_const, Finset.card_singleton, one_smul, smul_zero,
        star_zero, star_one, ite_eq_right_iff, one_ne_zero, imp_false, ite_self,
        not_true_eq_false]
    tauto
  rw [hR, ← Matrix.mul_assoc, hL]
  simp only [Matrix.mul_assoc]
  rw [← basisMatrix_comp, basisMatrix_equiv_eq_conjTranspose (QuantumRuntime.queryEquivOut _ _ _),
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← basisMatrix_comp, ← Matrix.mul_assoc,
    conjTranspose_basisMatrix_mul_mul_basisMatrix]
  ext ⟨b, d⟩ ⟨b', d'⟩
  simp [QuantumRuntime.queryEquivOut, Matrix.one_apply]

/-- **A basis call of a direct port answered by a basis map**: from the basis input `a`, the call
of port `i` reads `f i a` with certainty and leaves the held and private registers untouched. -/
theorem branch_run₂_callBasis_direct {f : ∀ i, R i → R i} (hO : AnswersBy O f) (i : I)
    (B : QReg) (a : R i) {β : Type} [DecidableEq β] (read : R i → Unit → β) (c : β) :
    ((runtimeOf O sign).run₂ .instruments
      (QComp.callBasis (spec := spec R) (.direct i) B a read)).branch c =
      if read (f i a) () = c then LinearMap.id else 0 := by
  rw [branch_run₂_callBasis_of_conj sign i
    (M := basisMatrix (f i) ⊗ₖ (1 : Matrix (runtimeOf O sign).D (runtimeOf O sign).D ℂ)) (hO i)]
  have hblock (o : R i) :
      (basisMatrix (f i) ⊗ₖ (1 : Matrix (runtimeOf O sign).D (runtimeOf O sign).D ℂ)).submatrix
        (fun d ↦ (o, d)) (fun d ↦ (a, d)) = if o = f i a then 1 else 0 := by
    ext d d'
    simp only [submatrix_apply, kroneckerMap_apply, basisMatrix_apply]
    split_ifs <;> simp
  simp only [hblock]
  rw [Finset.sum_eq_single (f i a)]
  · by_cases hc : read (f i a) () = c <;> simp [hc, MatrixMap.conj_one]
  · intro o _ ho
    simp [ho, MatrixMap.conj_zero]
  · simp

end Branch

/-! ## Classical calls

`ClassicalCalls O f` is all the embedding uses of a direct runtime: a basis call of port `i` from
the basis input `a`, beside the trivial register, reads `f i a` with certainty and otherwise acts as
the identity. It holds for runtimes answering by a basis map (`AnswersBy.classicalCalls`), and for
runtimes with at most one private basis state that answer each port as a permutation on basis
inputs (`AnswersOnBasis.classicalCalls`), with no condition on coherences between query inputs:
the measured oracles `classicalRpmOracle` and `classicalRomOracle` among them. -/

/-- Basis calls of the direct ports against `runtimeOf O sign` read the basis maps `f`. -/
def ClassicalCalls (O : QuantumRuntime (directSpec R)) (f : ∀ i, R i → R i) : Prop :=
  ∀ (sign : Req → Resp) (i : I) (a : R i) {β : Type} [DecidableEq β] (read : R i → Unit → β)
    (c : β), ((runtimeOf O sign).run₂ .instruments
      (QComp.callBasis (spec := spec R) (.direct i) U a read)).branch c =
      if read (f i a) () = c then LinearMap.id else 0

theorem AnswersBy.classicalCalls {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i}
    (hO : AnswersBy O f) : ClassicalCalls O f :=
  fun sign i a _ _ read c ↦ branch_run₂_callBasis_direct sign hO i U a read c

theorem classicalCalls_unitaryOracle (act : Action R) :
    ClassicalCalls (unitaryOracle act) fun i ↦ act i :=
  (answersBy_unitaryOracle act).classicalCalls

/-- The direct runtime `O` answers port `i`, on each basis input `a` beside each basis state `d` of
its private register, by the basis input `act i a` beside `d`. Only diagonal basis inputs are
constrained. -/
def AnswersOnBasis (O : QuantumRuntime (directSpec R)) (act : Action R) : Prop :=
  ∀ i (a : R i) (d : O.D), (O.step i).branch () (Matrix.single (a, d) (a, d) 1) =
    Matrix.single (act i a, d) (act i a, d) 1

/-- Linear maps on the operators of a type with at most one element agree when they agree on its
basis states. -/
theorem linearMap_ext_of_subsingleton {X Y : Type} [Fintype X] [DecidableEq X] [Subsingleton X]
    [Fintype Y] {Φ Ψ : MatrixMap X Y}
    (h : ∀ x, Φ (Matrix.single x x 1) = Ψ (Matrix.single x x 1)) : Φ = Ψ := by
  refine LinearMap.ext fun ρ ↦ ?_
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have hρ : ρ = 0 := Matrix.ext fun i ↦ isEmptyElim i
    rw [hρ, map_zero, map_zero]
  · have hρ : ρ = ρ x x • Matrix.single x x 1 := by
      ext i j
      obtain rfl := Subsingleton.elim i x
      obtain rfl := Subsingleton.elim j i
      simp
    rw [hρ, map_smul, map_smul, h]

/-- The preparation of a basis call of a direct port, framed by a register `D`, on a basis
state. -/
theorem branch_frame_callBasisPrep_single (i : I) (B : QReg) (a : R i) (D : QReg) (u : B)
    (d : D) :
    ((QComp.callBasisPrep.{0, 0, 0} (spec := spec R) (.direct i) B a).frame D).branch ()
        (Matrix.single (u, d) (u, d) 1) =
      Matrix.single ((a, u), d) ((a, u), d) 1 := by
  rw [DSubInstrument.branch_frame_single, QComp.callBasisPrep, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, SubInstrument.branch_relabel, conj_basisMatrix_equiv_single,
    DSubInstrument.branch_frame_single, DSubInstrument.branch_classical_basis, dite_eq_left rfl,
    cast_eq, Matrix.single_kronecker_single, Matrix.single_kronecker_single, one_mul, one_mul]
  rfl

/-- The runtime with the private register of `O` whose ports apply the permutations `act`. -/
noncomputable def unitaryTwin (O : QuantumRuntime (directSpec R)) (act : Action R) :
    QuantumRuntime (directSpec R) where
  D := O.D
  init := O.init
  step i := (SubInstrument.relabel (act i)).frame O.D

theorem answersBy_unitaryTwin (O : QuantumRuntime (directSpec R)) (act : Action R) :
    AnswersBy (unitaryTwin O act) fun i ↦ act i := by
  intro i
  change ((SubInstrument.relabel (act i)).frame O.D).branch () = _
  rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj]
  rfl

/-- A basis call of a direct port, beside the trivial register, on a basis state of the runtime
register, when the port's step sends the basis input `a` beside `d` to `b` beside `d`. -/
theorem branch_run₂_callBasis_single (Rt : QuantumRuntime (spec R)) (i : I) (a b : R i)
    (d : Rt.D) (hstep : (Rt.step (.direct i)).branch () (Matrix.single (a, d) (a, d) 1) =
      Matrix.single (b, d) (b, d) 1) {β : Type} (read : R i → Unit → β) (c : β) (u : U) :
    (Rt.run₂ .instruments (QComp.callBasis (spec := spec R) (.direct i) U a read)).branch c
        (Matrix.single (u, d) (u, d) 1) =
      ((QComp.callBasisMeasure (spec := spec R) (.direct i) U read ()).frame Rt.D).branch c
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut (R i) Rt.D U)).branch ()
          (Matrix.single (b, d) (b, d) 1 ⊗ₖ Matrix.single u u 1)) := by
  rw [QComp.run₂_callBasis, DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit,
    SubInstrument.bind_pure, LinearMap.comp_apply, LinearMap.comp_apply,
    branch_frame_callBasisPrep_single, QuantumRuntime.queryStep_branch_single, Equiv.refl_apply]
  exact congrArg (fun M ↦ ((QComp.callBasisMeasure (spec := spec R) (.direct i) U read ()).frame
    Rt.D).branch c ((SubInstrument.relabel (QuantumRuntime.queryEquivOut (R i) Rt.D U)).branch ()
      (M ⊗ₖ Matrix.single u u 1))) hstep

/-- **Basis answers suffice for a private register with at most one basis state.** -/
theorem AnswersOnBasis.classicalCalls {O : QuantumRuntime (directSpec R)} {act : Action R}
    (hO : AnswersOnBasis O act) (hD : Subsingleton O.D) : ClassicalCalls O fun i ↦ act i := by
  intro sign i a β _ read c
  refine Eq.trans ?_ (branch_run₂_callBasis_direct (O := unitaryTwin O act) sign
    (answersBy_unitaryTwin O act) i U a read c)
  have : Subsingleton (U × (runtimeOf O sign).D) := @instSubsingletonProd _ _ _ hD
  refine linearMap_ext_of_subsingleton fun ⟨u, d⟩ ↦ ?_
  have h₂' (d : O.D) : ((SubInstrument.relabel (act i)).frame O.D).branch ()
      (Matrix.single (a, d) (a, d) 1) = Matrix.single (act i a, d) (act i a, d) 1 := by
    rw [DSubInstrument.branch_frame_single, SubInstrument.branch_relabel,
      conj_basisMatrix_equiv_single, Matrix.single_kronecker_single, one_mul]
  have h₂ : ((runtimeOf (unitaryTwin O act) sign).step (.direct i)).branch ()
      (Matrix.single (a, d) (a, d) 1) = Matrix.single (act i a, d) (act i a, d) 1 := h₂' d
  exact (branch_run₂_callBasis_single (runtimeOf O sign) i a (act i a) d (hO i a d) read c
    u).trans (branch_run₂_callBasis_single (runtimeOf (unitaryTwin O act) sign) i a (act i a) d
      h₂ read c u).symm

/-- The measured answer of a classical function on a basis state. -/
theorem branch_measureAndAnswer_single {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : D → Y) (x : D × Y) :
    (measureAndAnswer f).branch () (Matrix.single x x 1) =
      Matrix.single (oracleEquiv f x) (oracleEquiv f x) 1 := by
  obtain ⟨x, y⟩ := x
  rw [measureAndAnswer, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
    DSubInstrument.branch_frame_single, DSubInstrument.branch_classical_basis, dite_eq_left rfl,
    cast_eq, Matrix.single_kronecker_single, one_mul, SubInstrument.branch_relabel,
    conj_basisMatrix_equiv_single]
  rfl

section Measured

variable {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
  {D : Type} [Fintype D] [DecidableEq D]

/-- The measured permutation oracle answers on basis inputs as the permutation oracle. -/
theorem answersOnBasis_classicalRpmOracle (π : Equiv.Perm S) :
    AnswersOnBasis (classicalRpmOracle π) (rpmAct π) := by
  rintro (_ | _) a ⟨⟩
  · change ((measureAndAnswer π).frame Unit).branch () (Matrix.single (a, ()) (a, ()) 1) = _
    rw [DSubInstrument.branch_frame_single, branch_measureAndAnswer_single,
      Matrix.single_kronecker_single, one_mul]
    rfl
  · change ((measureAndAnswer π.symm).frame Unit).branch () (Matrix.single (a, ()) (a, ()) 1) = _
    rw [DSubInstrument.branch_frame_single, branch_measureAndAnswer_single,
      Matrix.single_kronecker_single, one_mul]
    rfl

/-- The measured random-oracle pair answers on basis inputs as the oracle pair. -/
theorem answersOnBasis_classicalRomOracle (H : D → DigestResponse) (X : D → ExpansionResponse) :
    AnswersOnBasis (classicalRomOracle H X) (romAct H X) := by
  rintro (_ | _) a ⟨⟩
  · change ((measureAndAnswer H).frame Unit).branch () (Matrix.single (a, ()) (a, ()) 1) = _
    rw [DSubInstrument.branch_frame_single, branch_measureAndAnswer_single,
      Matrix.single_kronecker_single, one_mul]
    rfl
  · change ((measureAndAnswer X).frame Unit).branch () (Matrix.single (a, ()) (a, ()) 1) = _
    rw [DSubInstrument.branch_frame_single, branch_measureAndAnswer_single,
      Matrix.single_kronecker_single, one_mul]
    rfl

theorem classicalCalls_classicalRpmOracle (π : Equiv.Perm S) :
    ClassicalCalls (classicalRpmOracle π) fun i ↦ rpmAct π i :=
  (answersOnBasis_classicalRpmOracle π).classicalCalls (inferInstanceAs (Subsingleton Unit))

theorem classicalCalls_classicalRomOracle (H : D → DigestResponse) (X : D → ExpansionResponse) :
    ClassicalCalls (classicalRomOracle H X) fun i ↦ romAct H X i :=
  (answersOnBasis_classicalRomOracle H X).classicalCalls (inferInstanceAs (Subsingleton Unit))

theorem trace_re_classicalRpmOracle_init (π : Equiv.Perm S) :
    (classicalRpmOracle π).init.matrix.trace.re = 1 :=
  (congrArg Complex.re (SubState.trace_basis (A := Unit) ())).trans Complex.one_re

theorem trace_re_classicalRomOracle_init (H : D → DigestResponse) (X : D → ExpansionResponse) :
    (classicalRomOracle H X).init.matrix.trace.re = 1 :=
  (congrArg Complex.re (SubState.trace_basis (A := Unit) ())).trans Complex.one_re

end Measured

/-! ## The embedded adversary runs classically -/

section Run

variable {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i} (sign : Req → Resp)

/-- The answer of `C` to `t` against the basis maps `f`. -/
def Calls.answer (C : Calls R Q) (f : ∀ i, R i → R i) (t : ι) : Q.Range t :=
  C.dec t (f (C.port t) (C.enc t))

/-- A query of `C` runs as its answer. -/
theorem classicalOn_impl_direct (hO : ClassicalCalls O f) (C : Calls R Q) (t : ι) :
    ClassicalOn (runtimeOf O sign) (C.impl (.inl (.inr t))) (pure (C.answer f t))
      LinearMap.id := by
  classical
  intro y
  change ((runtimeOf O sign).run₂ .instruments (QComp.callBasis (spec := spec R)
    (.direct (C.port t)) U (C.enc t) fun o _ ↦ C.dec t o)).branch y = _
  rw [hO sign, prEvent_pure]
  by_cases hy : C.dec t (f (C.port t) (C.enc t)) = y <;> simp [Calls.answer, hy]

/-- The relabelling of the trivial register onto the signing port's register and back. -/
theorem relabel_signSplit_symm_comp (m : Req) (D : QReg) :
    ((SubInstrument.relabel (signSplit (R := R) m).symm).frame D).branch () ∘ₗ
        ((SubInstrument.relabel (signSplit (R := R) m)).frame D).branch () = LinearMap.id := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [LinearMap.comp_apply, SubInstrument.frame_relabel, SubInstrument.frame_relabel,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    Matrix.submatrix_submatrix]
  ext x y
  rfl

/-- A call of a signing port runs as the signer's answer, through the relabellings of the call. -/
theorem classicalOn_query_sign {A : QReg} (m : Req) (E : QReg)
    (ℓ : A ≃ (spec R).In (.sign m) × E) :
    ClassicalOn (runtimeOf O sign)
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := spec R) (.sign m) E ℓ)
      (pure (sign m))
      ((SubInstrument.relabel (A := A × (runtimeOf O sign).D)
        (B := QReg.of ((spec R).Out (.sign m) × E) × (runtimeOf O sign).D)
        ((QuantumRuntime.queryEquivIn ℓ (runtimeOf O sign).D).trans
          (QuantumRuntime.queryEquivOut ((spec R).Out (.sign m)) (runtimeOf O sign).D E))).branch
            ()) := by
  classical
  intro r
  have hstep : (runtimeOf O sign).step (.sign m) = SubInstrument.pure (sign m) :=
    SubInstrument.frame_pure _ _
  refine LinearMap.ext fun ρ ↦ ?_
  rw [QuantumRuntime.run₂_query]
  simp only [SubInstrument.bind_pure]
  rw [QuantumRuntime.queryStep_branch_apply, hstep, SubInstrument.frame_pure,
    SubInstrument.branch_pure]
  by_cases h : r = sign m
  · subst h
    have hp : Pr{let z ← (pure (sign m) : ProbComp Resp)}[z = sign m] = 1 := by simp
    rw [hp, Pi.single_eq_same, ENNReal.toReal_one, Complex.ofReal_one, one_smul,
      LinearMap.id_apply, SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
      SubInstrument.relabel_branch_apply, Matrix.submatrix_submatrix]
    rfl
  · have hp : Pr{let z ← (pure (sign m) : ProbComp Resp)}[z = r] = 0 := by simp [Ne.symm h]
    rw [hp, Pi.single_eq_of_ne h]
    simp

/-- A signing request runs as the signer's answer. -/
theorem classicalOn_signCall (m : Req) :
    ClassicalOn (runtimeOf O sign) (signCall R m) (pure (sign m)) LinearMap.id := by
  have h := (classicalOn_query_sign (O := O) sign m U (signSplit m)).bind fun b ↦
    (classicalOn_act (R := runtimeOf O sign) (spec := spec R)
      (A := QReg.of ((spec R).Out (.sign m) × U)) (B := U)
      (SubInstrument.relabel (signSplit (R := R) m).symm)).bind fun _ ↦
        classicalOn_pure (R := runtimeOf O sign) (B := U) b
  refine h.congr (by simp) ?_
  refine LinearMap.ext fun ρ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, SubInstrument.frame_relabel,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    Matrix.submatrix_submatrix]
  ext x y
  rfl

/-- The program with its signing log kept after `log`. -/
def loggedFrom {A B : QReg} {α : Type} (log : Log) (x : QComp (spec R) A B α) :
    QComp (spec R) A B (α × Log) :=
  logSigns (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) x log

theorem logged_eq_loggedFrom {A B : QReg} {α : Type} (x : QComp (spec R) A B α) :
    logged x = loggedFrom [] x :=
  rfl

/-- **The embedded adversary runs classically.** Against `runtimeOf O sign`, where `O` answers by
the basis maps `f`, the classical algorithm `oa` run by the calls of `C`, its signing log kept
after `log`, runs as `oa` with its queries answered by `ans` and its signing requests answered by
`sign` and logged after `log`. -/
theorem classicalOn_loggedFrom (hO : ClassicalCalls O f) (C : Calls R Q)
    {ans : (t : ι) → Q.Range t} (hans : ∀ t, C.answer f t = ans t) (log : Log) {α : Type}
    (oa : OracleComp (ClassicalSpec Q) α) :
    ClassicalOn (runtimeOf O sign) (loggedFrom log (oa.toQuantumAt C.impl))
      (simulateQ (answerImpl ans) (classicalRunFrom sign log oa)) LinearMap.id := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a =>
    rw [toQuantumAt_pure, classicalRunFrom_pure, simulateQ_pure]
    exact classicalOn_pure (a, log)
  | query_bind t k ih =>
    rw [toQuantumAt_query_bind]
    rcases t with (n | t) | m
    · rw [classicalRunFrom_query_bind_inl, simulateQ_bind, simulateQ_spec_query]
      exact (classicalOn_coinImpl n).bind_id fun u ↦ ih u log
    · rw [classicalRunFrom_query_bind_inl, simulateQ_bind, simulateQ_spec_query]
      exact ((classicalOn_impl_direct sign hO C t).congr (by rw [hans]; rfl) rfl).bind_id
        fun u ↦ ih u log
    · rw [classicalRunFrom_query_bind_inr]
      exact ((classicalOn_signCall sign m).bind_id fun b ↦ ih b (log ++ [(m, b)])).congr
        (by rw [pure_bind]) rfl

end Run

/-! ## Laws and winning masses -/

section LawCalls

variable {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i} (hO : ClassicalCalls O f)
  (hinit : O.init.matrix.trace.re = 1) (C : Calls R Q) {ans : (t : ι) → Q.Range t}
  (hans : ∀ t, C.answer f t = ans t) (h : Honest) (adv : ClassicalAdversary Q)

include hO hinit hans

/-- **The law of forgery and log of an embedded classical adversary** is the classical law: its
queries answered by `ans`, its signing requests answered by the honest signer and logged. -/
theorem lawOf_embed_of_calls :
    letI : MeasurableSpace Output := ⊤
    lawOf O h (C.embed adv) = 𝒟[simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))] := by
  let : MeasurableSpace Output := ⊤
  refine ((classicalOn_loggedFrom h.sign hO C hans [] (adv h.pk)).evalDist₂ hinit
    (SubState.basis ())).trans ?_
  rw [SubState.matrix_basis, Matrix.trace_single_eq_same, Complex.one_re, ENNReal.ofReal_one,
    one_smul]
  rfl

/-- The law of an embedded classical adversary on every set of outputs. -/
theorem lawOf_embed_apply_of_calls (s : Set Output) :
    lawOf O h (C.embed adv) s =
      Pr{let o ← simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))}[o ∈ s] := by
  let : MeasurableSpace Output := ⊤
  rw [lawOf_embed_of_calls hO hinit C hans h adv]
  exact (prEvent_eq_evalDist _ (· ∈ s) (MeasurableSpace.measurableSet_top).mem).symm

/-- **An embedded classical adversary wins with the classical probability.** -/
theorem winOf_embed_of_calls :
    winOf O h (C.embed adv) =
      Pr{let o ← simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))}[wins h o] :=
  lawOf_embed_apply_of_calls hO hinit C hans h adv {o | wins h o}

end LawCalls

/-- **Sampled primitives**: an embedded classical adversary wins the sampled game with the
average, over the latent world, of its classical winning probabilities at that world's answers. -/
theorem sampledWin_embed_of_calls {Ω : Type} (μ : Distribution Ω)
    {O : Ω → QuantumRuntime (directSpec R)}
    {f : Ω → ∀ i, R i → R i} (hO : ∀ ω, ClassicalCalls (O ω) (f ω))
    (hinit : ∀ ω, (O ω).init.matrix.trace.re = 1) (C : Calls R Q)
    {ans : Ω → (t : ι) → Q.Range t} (hans : ∀ ω t, C.answer (f ω) t = ans ω t)
    (h : Ω → Honest) (adv : ClassicalAdversary Q) :
    sampledWin μ O h (C.embed adv) = ∑' ω, μ.val ω *
      Pr{let o ← simulateQ (answerImpl (ans ω)) (classicalRun (h ω).sign (adv (h ω).pk))}[
        wins (h ω) o] :=
  tsum_congr fun ω ↦ by rw [winOf_embed_of_calls (hO ω) (hinit ω) C (hans ω) (h ω) adv]

section Law

variable {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i} (hO : AnswersBy O f)
  (hinit : O.init.matrix.trace.re = 1) (C : Calls R Q) {ans : (t : ι) → Q.Range t}
  (hans : ∀ t, C.answer f t = ans t) (h : Honest) (adv : ClassicalAdversary Q)

include hO hinit hans

/-- **The law of forgery and log of an embedded classical adversary** is the classical law: its
queries answered by `ans`, its signing requests answered by the honest signer and logged. -/
theorem lawOf_embed :
    letI : MeasurableSpace Output := ⊤
    lawOf O h (C.embed adv) = 𝒟[simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))] :=
  lawOf_embed_of_calls hO.classicalCalls hinit C hans h adv

theorem lawOf_embed_apply (s : Set Output) :
    lawOf O h (C.embed adv) s =
      Pr{let o ← simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))}[o ∈ s] :=
  lawOf_embed_apply_of_calls hO.classicalCalls hinit C hans h adv s

theorem winOf_embed :
    winOf O h (C.embed adv) =
      Pr{let o ← simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))}[wins h o] :=
  winOf_embed_of_calls hO.classicalCalls hinit C hans h adv

end Law

/-- `sampledWin_embed_of_calls` for runtimes answering by basis maps. -/
theorem sampledWin_embed {Ω : Type} (μ : Distribution Ω) {O : Ω → QuantumRuntime (directSpec R)}
    {f : Ω → ∀ i, R i → R i} (hO : ∀ ω, AnswersBy (O ω) (f ω))
    (hinit : ∀ ω, (O ω).init.matrix.trace.re = 1) (C : Calls R Q)
    {ans : Ω → (t : ι) → Q.Range t} (hans : ∀ ω t, C.answer (f ω) t = ans ω t)
    (h : Ω → Honest) (adv : ClassicalAdversary Q) :
    sampledWin μ O h (C.embed adv) = ∑' ω, μ.val ω *
      Pr{let o ← simulateQ (answerImpl (ans ω)) (classicalRun (h ω).sign (adv (h ω).pk))}[
        wins (h ω) o] :=
  sampledWin_embed_of_calls μ (fun ω ↦ (hO ω).classicalCalls) hinit C hans h adv

section Action

variable (act : Action R) (C : Calls R Q) {ans : (t : ι) → Q.Range t}
  (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t) (h : Honest)
  (adv : ClassicalAdversary Q)

include hans

/-- The law of an embedded classical adversary against the oracle of a fixed action. -/
theorem law_embed :
    letI : MeasurableSpace Output := ⊤
    law act h (C.embed adv) = 𝒟[simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))] :=
  lawOf_embed (answersBy_unitaryOracle act) (trace_re_unitaryOracle_init act) C hans h adv

theorem law_embed_apply (s : Set Output) :
    law act h (C.embed adv) s =
      Pr{let o ← simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))}[o ∈ s] :=
  lawOf_embed_apply (answersBy_unitaryOracle act) (trace_re_unitaryOracle_init act) C hans h adv s

/-- An embedded classical adversary wins against the oracle of a fixed action with the classical
probability at the answers of that action. -/
theorem win_embed :
    win act h (C.embed adv) =
      Pr{let o ← simulateQ (answerImpl ans) (classicalRun h.sign (adv h.pk))}[wins h o] :=
  winOf_embed (answersBy_unitaryOracle act) (trace_re_unitaryOracle_init act) C hans h adv

end Action

/-! ## Budgets -/

section Budget

variable {A B D : QReg} {α β : Type}

/-- Charges add under sequencing of fixed-register programs. -/
theorem isChargeBound_bind {c : (A : QReg) → QuantumComp.Cmd .instruments (spec R) A → ℕ}
    {x : QComp (spec R) A B α} {k : α → QComp (spec R) B D β} {n m : ℕ}
    (hx : IFreeM.IsChargeBound x c n) (hk : ∀ a, IFreeM.IsChargeBound (k a) c m) :
    IFreeM.IsChargeBound (x.bind k) c (n + m) :=
  IFreeM.isChargeBound_bind hx fun _ ⟨h, a⟩ ↦ by
    subst h
    exact hk a

/-- A local operation costs nothing. -/
theorem isChargeBound_act (cost : Port I → ℕ) (p : SubInstrument A B α) :
    IFreeM.IsChargeBound (QComp.act (spec := spec R) p) (charge cost) 0 :=
  (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨le_rfl, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩

/-- A call of port `i` costs `cost i`. -/
theorem isChargeBound_query (cost : Port I → ℕ) (i : Port I) (E : QReg)
    (ℓ : A ≃ (spec R).In i × E) :
    IFreeM.IsChargeBound
      (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := spec R) i E ℓ)
      (charge cost) (cost i) :=
  (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨le_rfl, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩

/-- A signing request costs `cost (.sign m)`. -/
theorem isChargeBound_signCall (cost : Port I → ℕ) (m : Req) :
    IFreeM.IsChargeBound (signCall R m) (charge cost) (cost (.sign m)) := by
  unfold signCall
  refine (isChargeBound_bind (isChargeBound_query cost _ _ _) fun b ↦
    isChargeBound_bind (isChargeBound_act cost _) fun _ ↦ ?_).mono (n₁ := cost (.sign m) + (0 + 0))
      (by simp)
  exact IFreeM.isChargeBound_pure _ _

/-- The charge of the calls that answer one classical query. -/
def Calls.blockCost (C : Calls R Q) (cost : Port I → ℕ) : (ClassicalSpec Q).Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr t) => cost (.direct (C.port t))
  | .inr m => cost (.sign m)

/-- The calls that answer one classical query cost `blockCost`. -/
theorem Calls.isChargeBound_impl (C : Calls R Q) (cost : Port I → ℕ) :
    ∀ t, IFreeM.IsChargeBound (C.impl t) (charge cost) (C.blockCost cost t)
  | .inl (.inl _) => isChargeBound_act cost _
  | .inl (.inr t) =>
    (isChargeBound_bind (isChargeBound_act cost _) fun _ ↦
      isChargeBound_bind (isChargeBound_query cost _ _ _) fun _ ↦
        isChargeBound_act cost _).mono (by simp [Calls.blockCost])
  | .inr m => isChargeBound_signCall cost m

/-- **All-path classical budgets carry over**: if every query `t` of `oa` is charged at least
the cost of its calls, a classical bound `n` on every path bounds the embedded program. -/
theorem Calls.isChargeBound_toQuantumAt (C : Calls R Q) (cost : Port I → ℕ)
    {c : (ClassicalSpec Q).Domain → ℕ} (hc : ∀ t, C.blockCost cost t ≤ c t)
    {oa : OracleComp (ClassicalSpec Q) α} {n : ℕ} (h : Model.QueryCostAtMost oa c n) :
    IFreeM.IsChargeBound (oa.toQuantumAt C.impl) (charge cost) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    rw [toQuantumAt_pure]
    exact IFreeM.isChargeBound_pure _ _
  | query_bind t k ih =>
    rw [toQuantumAt_query_bind]
    have h' := (isQueryBound_query_bind_iff _ _ _ _ _).1 h
    have hle : c t ≤ n := h'.1
    exact (isChargeBound_bind ((C.isChargeBound_impl cost t).mono (hc t)) fun u ↦
      ih u (h'.2 u)).mono (by omega)

/-- The classical charge of a direct query: one for each query of `Q`, nothing for coins and
signing requests. On `(ClassicalSpec Q).Domain = (ℕ ⊕ ι) ⊕ Req`. -/
def directCost {ι : Type} : (ℕ ⊕ ι) ⊕ Req → ℕ
  | .inl (.inr _) => 1
  | _ => 0

/-- The classical charge of a signing request: one each, nothing for coins and queries. -/
def signCost {ι : Type} : (ℕ ⊕ ι) ⊕ Req → ℕ
  | .inr _ => 1
  | _ => 0

/-- **The budgets of an embedded classical adversary**: at most `q` queries of `Q` and at most `s`
signing requests on every path, for every public key, give the game's `Bounded`. -/
theorem bounded_embed (C : Calls R Q) {adv : ClassicalAdversary Q} {q s : ℕ}
    (hq : ∀ pk, Model.QueryCostAtMost (adv pk) directCost q)
    (hs : ∀ pk, Model.QueryCostAtMost (adv pk) signCost s) : Bounded (C.embed adv) q s :=
  fun pk ↦
    ⟨C.isChargeBound_toQuantumAt direct (fun t ↦ by rcases t with (_ | _) | _ <;> exact le_rfl)
      (hq pk),
     C.isChargeBound_toQuantumAt signing (fun t ↦ by rcases t with (_ | _) | _ <;> exact le_rfl)
      (hs pk)⟩

end Budget

end leanSphincs.QuantumGame.Embedding

end
