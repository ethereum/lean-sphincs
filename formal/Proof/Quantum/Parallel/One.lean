module

public import Proof.Quantum.Parallel.OneDef
public import QuantumFoundations.SubInstrument.Relabel

@[expose] public section

/-!
# Width one is the scalar game, width zero is the identity

`reindex j e` (`Proof/Quantum/Parallel/OneDef.lean`) moves a program from the ports of `R` to the
ports of `R'` along `j`, relabelling each called register by `e`. When the two actions correspond,
`e i (A i x) = A' (j i) (e i x)`, one direct call through the relabelled view followed by the local
inverse relabel is the original call, framed by the private register (`queryStep_reindex`). Since
the reindexed program logs the same signing requests and counts the same direct calls and signing
requests (the inserted relabel is a local operation), its run against `A'` is the run of the
original against `A` for every leaf family (`run_reindex`), and the joint counted laws agree
(`countLawOf_reindex`).

At `P = 1` a port vector is its entry (`portOne`) and the register over a vector is its entry
(`regOne`, `regConst`); conjugating `act 1 A` by these is the scalar action. Hence:

* `toScalar` and `ofScalar` keep the counted law, so the winning mass within every budget
  (`winWithin_toScalar`, `winWithin_ofScalar`), for every sampled family of actions
  (`sampledWinWithin_toScalar`, `sampledWinWithin_ofScalar`), and the two security notions
  coincide (`secure_one_iff`);
* they also keep the unrestricted laws (`lawOf_toScalar`, `lawOf_ofScalar`) and the syntactic
  budgets (`bounded_toScalar`, `bounded_ofScalar`).

At `P = 0` the register is the singleton and the action is the identity (`act_zero`); a layer
still costs one.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {I J Ω : Type} {R : I → QReg} {R' : J → QReg}

/-! ## Width zero -/

instance (R : I → QReg) (b : Fin 0 → I) : Unique (reg 0 R b) :=
  Pi.uniqueOfIsEmpty _

/-- A layer of width zero acts as the identity. -/
theorem act_zero (A : QuantumGame.Action R) (b : Fin 0 → I) : act 0 A b = Equiv.refl _ :=
  Subsingleton.elim _ _

/-! ## Width one -/

theorem regOne_act (A : QuantumGame.Action R) (b : Fin 1 → I) (v : reg 1 R b) :
    regOne b (act 1 A b v) = A (b default) (regOne b v) :=
  rfl

theorem regConst_apply (A : QuantumGame.Action R) (i : I) (x : R i) :
    regConst (R := R) i (A i x) = act 1 A (portOne.symm i) (regConst i x) :=
  rfl

/-! ## Reindexing programs -/

section Reindex

variable (j : I → J) (e : ∀ i, R i ≃ R' (j i))

/-- Reindexing commutes with logging the signing requests. -/
theorem logSigns_reindex {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u) {A : QReg}
    (x : IFreeM (Cmds (QuantumGame.spec R)) X A) (log : Log) :
    logSigns leaf (reindex j e x) log = reindex j e (logSigns leaf x log) := by
  induction x using IFreeM.inductionOn generalizing log with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b _)
      · exact congrArg (IFreeM.liftBind _) (funext fun b ↦
          congrArg (IFreeM.liftBind _) (funext fun _ ↦ ih b _))
      · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b _)

/-- Reindexing commutes with counting the direct calls and the signing requests: a direct call
stays one direct call, and the inserted relabel is a local operation. -/
theorem countFrom_reindex {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u) {A : QReg}
    (x : IFreeM (Cmds (QuantumGame.spec R)) X A) (n : ℕ × ℕ) :
    countFrom (charge direct) (charge signing) leaf (reindex j e x) n =
      reindex j e (countFrom (charge direct) (charge signing) leaf x n) := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b _)
      · exact congrArg (IFreeM.liftBind _) (funext fun b ↦
          congrArg (IFreeM.liftBind _) (funext fun _ ↦ ih b _))
      · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b _)

/-- Reindexing commutes with the counted, logged run of a program on a fixed final register. -/
theorem counted_logged_reindex {A B : QReg} {α : Type}
    (x : QComp (QuantumGame.spec R) A B α) :
    counted (logged (reindex j e x)) = reindex j e (counted (logged x)) := by
  change countFrom (charge direct) (charge signing) countLeaf
    (logSigns (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) (reindex j e x) []) (0, 0) = _
  exact (congrArg (fun y ↦ countFrom (charge direct) (charge signing) countLeaf y (0, 0))
    (logSigns_reindex j e _ x [])).trans (countFrom_reindex j e _ _ _)

/-- Reindexing keeps every charge that agrees on corresponding ports and ignores local
operations. -/
theorem isChargeBound_reindex {cost : QuantumGame.Port I → ℕ}
    {cost' : QuantumGame.Port J → ℕ}
    (hd : ∀ i, cost' (.direct (j i)) = cost (.direct i))
    (hs : ∀ m, cost' (.sign m) = cost (.sign m))
    {X : QReg → Type} {A : QReg} {x : IFreeM (Cmds (QuantumGame.spec R)) X A} {n : ℕ}
    (hx : IFreeM.IsChargeBound x (charge cost) n) :
    IFreeM.IsChargeBound (reindex j e x) (charge cost') n := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ _ => trivial
  | liftBind _ a k ih =>
      have hx := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hx
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b (hx.2 b)⟩
      · refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨(hd i).trans_le hx.1, fun b ↦ ?_⟩
        refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ ?_⟩
        have hb := ih b (hx.2 b)
        change IFreeM.IsChargeBound _ _ (n - cost (.direct i)) at hb
        change IFreeM.IsChargeBound _ _ (n - cost' (.direct (j i)) - 0)
        rwa [Nat.sub_zero, hd]
      · refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨(hs m).trans_le hx.1, fun b ↦ ?_⟩
        have hb := ih b (hx.2 b)
        change IFreeM.IsChargeBound _ _ (n - cost (.sign m)) at hb
        change IFreeM.IsChargeBound _ _ (n - cost' (.sign m))
        rwa [hs]

/-! ## One call -/

/-- Returning the outcome of a subinstrument with no information leaves it unchanged. -/
theorem bind_pure_unit {X Y : Type} [Fintype X] [Fintype Y] (p : SubInstrument X Y Unit)
    (r : Unit) : (p.bind fun _ ↦ SubInstrument.pure r) = p :=
  SubInstrument.bind_pure p

variable {j e}

/-- **One call.** When the actions correspond along `e`, a direct call of port `j i` through the
view `ℓ` followed by `e i`, then the inverse relabel of the called factor framed by the private
register, is the direct call of port `i` through `ℓ`. Both are relabellings: the remainder `E`
stays in place and the private register `U` stays last. -/
theorem queryStep_reindex {A : QuantumGame.Action R} {A' : QuantumGame.Action R'}
    (he : ∀ i x, e i (A i x) = A' (j i) (e i x)) (sign : Req → Resp) (i : I) {B : QReg}
    (E : QReg) (ℓ : B ≃ R i × E) :
    (DSubInstrument.bind ((runtimeOf (unitaryOracle A') sign).queryStep (.direct (j i)) E
        (ℓ.trans ((e i).prodCongr (Equiv.refl E)))) fun _ ↦
          (SubInstrument.relabel ((e i).symm.prodCongr (Equiv.refl E))).frame U) =
      (runtimeOf (unitaryOracle A) sign).queryStep (.direct i) E ℓ := by
  change DSubInstrument.bind ((SubInstrument.relabel (QuantumRuntime.queryEquivIn
      (ℓ.trans ((e i).prodCongr (Equiv.refl E))) U)).bind fun _ ↦
        (((SubInstrument.relabel (A' (j i))).frame U).frame E).bind fun r ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut (R' (j i)) U E)).bind fun _ ↦
            SubInstrument.pure r)
      (fun _ ↦ (SubInstrument.relabel ((e i).symm.prodCongr (Equiv.refl E))).frame U) =
    (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ U)).bind fun _ ↦
      (((SubInstrument.relabel (A i)).frame U).frame E).bind fun r ↦
        (SubInstrument.relabel (QuantumRuntime.queryEquivOut (R i) U E)).bind fun _ ↦
          SubInstrument.pure r
  simp only [bind_pure_unit, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
  refine congrArg SubInstrument.relabel (Equiv.ext fun x ↦ ?_)
  simp [← he]

/-- **Runs agree.** Against corresponding unitary actions, the run of the reindexed program is the
run of the original, for every leaf family and with the same signer. -/
theorem run_reindex {A : QuantumGame.Action R} {A' : QuantumGame.Action R'}
    (he : ∀ i x, e i (A i x) = A' (j i) (e i x)) (sign : Req → Resp) {X : QReg → Type}
    {B : QReg} (x : IFreeM (Cmds (QuantumGame.spec R)) X B) :
    (runtimeOf (unitaryOracle A') sign).run .instruments (reindex j e x) =
      (runtimeOf (unitaryOracle A) sign).run .instruments x := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      rcases a with o | ⟨i | m, E, ℓ⟩
      · change (((LocalSig.Interp.instruments o).frame U).bind fun b ↦
            (runtimeOf (unitaryOracle A') sign).run .instruments (reindex j e (k (ULift.up b)))) =
          (((LocalSig.Interp.instruments o).frame U).bind fun b ↦
            (runtimeOf (unitaryOracle A) sign).run .instruments (k (ULift.up b)))
        exact congrArg (DSubInstrument.bind _) (funext fun b ↦ ih (ULift.up b))
      · change (DSubInstrument.bind ((runtimeOf (unitaryOracle A') sign).queryStep (.direct (j i)) E
            (ℓ.trans ((e i).prodCongr (Equiv.refl E)))) fun r ↦
              DSubInstrument.bind
                ((SubInstrument.relabel ((e i).symm.prodCongr (Equiv.refl E))).frame U) fun _ ↦
                  (runtimeOf (unitaryOracle A') sign).run .instruments
                    (reindex j e (k (ULift.up r)))) =
          DSubInstrument.bind ((runtimeOf (unitaryOracle A) sign).queryStep (.direct i) E ℓ)
            fun r ↦ (runtimeOf (unitaryOracle A) sign).run .instruments (k (ULift.up r))
        refine (congrArg (DSubInstrument.bind _) (funext fun r ↦
          congrArg (DSubInstrument.bind _) (funext fun _ ↦ ih (ULift.up r)))).trans ?_
        refine (DSubInstrument.bind_assoc _
          (fun _ ↦ (SubInstrument.relabel ((e i).symm.prodCongr (Equiv.refl E))).frame U)
          fun r ↦ (runtimeOf (unitaryOracle A) sign).run .instruments
            (k (ULift.up r))).symm.trans ?_
        exact congrArg (DSubInstrument.bind · fun r ↦
          (runtimeOf (unitaryOracle A) sign).run .instruments (k (ULift.up r)))
          (queryStep_reindex he sign i E ℓ)
      · change (DSubInstrument.bind ((runtimeOf (unitaryOracle A) sign).queryStep (.sign m) E ℓ)
            fun r ↦ (runtimeOf (unitaryOracle A') sign).run .instruments
              (reindex j e (k (ULift.up r)))) =
          DSubInstrument.bind ((runtimeOf (unitaryOracle A) sign).queryStep (.sign m) E ℓ)
            fun r ↦ (runtimeOf (unitaryOracle A) sign).run .instruments (k (ULift.up r))
        exact congrArg (DSubInstrument.bind _) (funext fun r ↦ ih (ULift.up r))

/-- Runs on a fixed final register agree. -/
theorem run₂_reindex {A : QuantumGame.Action R} {A' : QuantumGame.Action R'}
    (he : ∀ i x, e i (A i x) = A' (j i) (e i x)) (sign : Req → Resp) {B C : QReg} {α : Type}
    (x : QComp (QuantumGame.spec R) B C α) :
    (runtimeOf (unitaryOracle A') sign).run₂ .instruments (reindex j e x) =
      (runtimeOf (unitaryOracle A) sign).run₂ .instruments x :=
  congrArg (fun y ↦ y.comap (QuantumComp₂.leafEquiv C α) (QuantumComp₂.leafEquiv C α).injective)
    (run_reindex he sign x)

/-- Laws of programs on a fixed final register agree, from every initial substate. -/
theorem evalDist₂_reindex {A : QuantumGame.Action R} {A' : QuantumGame.Action R'}
    (he : ∀ i x, e i (A i x) = A' (j i) (e i x)) (sign : Req → Resp) {B C : QReg} {α : Type}
    [MeasurableSpace α] (x : QComp (QuantumGame.spec R) B C α) (ρ : SubState B) :
    (runtimeOf (unitaryOracle A') sign).evalDist₂ .instruments (reindex j e x) ρ =
      (runtimeOf (unitaryOracle A) sign).evalDist₂ .instruments x ρ :=
  congrArg (fun y ↦ y.outcomeMeasure (ρ.prod (SubState.basis ()))) (run₂_reindex he sign x)

/-- **Counted laws agree** for corresponding unitary actions: the joint law of the forgery, the
signing log and the numbers of direct calls and signing requests. -/
theorem countLawOf_reindex {A : QuantumGame.Action R} {A' : QuantumGame.Action R'}
    (he : ∀ i x, e i (A i x) = A' (j i) (e i x)) (h : Honest) (a : QuantumGame.Adversary R) :
    countLawOf (unitaryOracle A') h (fun pk ↦ reindex j e (a pk)) =
      countLawOf (unitaryOracle A) h a := by
  let : MeasurableSpace CountedOutput := ⊤
  exact (congrArg (fun y ↦ (runtimeOf (unitaryOracle A') h.sign).evalDist₂ .instruments y
    (SubState.basis ())) (counted_logged_reindex j e (a h.pk))).trans
      (evalDist₂_reindex he h.sign _ _)

/-- Unrestricted laws agree for corresponding unitary actions. -/
theorem lawOf_reindex {A : QuantumGame.Action R} {A' : QuantumGame.Action R'}
    (he : ∀ i x, e i (A i x) = A' (j i) (e i x)) (h : Honest) (a : QuantumGame.Adversary R) :
    lawOf (unitaryOracle A') h (fun pk ↦ reindex j e (a pk)) = lawOf (unitaryOracle A) h a := by
  let : MeasurableSpace Output := ⊤
  exact (congrArg (fun y ↦ (runtimeOf (unitaryOracle A') h.sign).evalDist₂ .instruments y
    (SubState.basis ())) (logSigns_reindex j e _ (a h.pk) [])).trans
      (evalDist₂_reindex he h.sign _ _)

end Reindex

/-! ## Fixed-world laws -/

/-- **Counted law, width one to scalar.** -/
theorem countLawOf_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    countLawOf (unitaryOracle A) h (toScalar a) = countLawOf (oracle 1 A) h a :=
  countLawOf_reindex (fun b v ↦ regOne_act A b v) h a

/-- **Counted law, scalar to width one.** -/
theorem countLawOf_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    countLawOf (oracle 1 A) h (ofScalar a) = countLawOf (unitaryOracle A) h a :=
  countLawOf_reindex (fun i x ↦ regConst_apply A i x) h a

theorem winWithin_toScalar (A : QuantumGame.Action R) (h : Honest) (q s : ℕ)
    (a : Adversary 1 R) :
    winWithin (unitaryOracle A) h q s (toScalar a) = winWithin (oracle 1 A) h q s a := by
  rw [winWithin, winWithin, countLawOf_toScalar]

theorem winWithin_ofScalar (A : QuantumGame.Action R) (h : Honest) (q s : ℕ)
    (a : QuantumGame.Adversary R) :
    winWithin (oracle 1 A) h q s (ofScalar a) = winWithin (unitaryOracle A) h q s a := by
  rw [winWithin, winWithin, countLawOf_ofScalar]

/-- **Fixed-world law, width one to scalar**: forgery and chronological signing log. -/
theorem lawOf_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    lawOf (unitaryOracle A) h (toScalar a) = lawOf (oracle 1 A) h a :=
  lawOf_reindex (fun b v ↦ regOne_act A b v) h a

/-- **Fixed-world law, scalar to width one.** -/
theorem lawOf_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    lawOf (oracle 1 A) h (ofScalar a) = lawOf (unitaryOracle A) h a :=
  lawOf_reindex (fun i x ↦ regConst_apply A i x) h a

theorem winOf_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    winOf (unitaryOracle A) h (toScalar a) = winOf (oracle 1 A) h a := by
  rw [winOf, winOf, lawOf_toScalar]

theorem winOf_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    winOf (oracle 1 A) h (ofScalar a) = winOf (unitaryOracle A) h a := by
  rw [winOf, winOf, lawOf_ofScalar]

theorem win_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    win A h (toScalar a) = win (act 1 A) h a :=
  winOf_toScalar A h a

theorem win_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    win (act 1 A) h (ofScalar a) = win A h a :=
  winOf_ofScalar A h a

/-! ## Costs -/

/-- `toScalar` keeps the number of layers as the number of calls, and the signing requests. -/
theorem bounded_toScalar {a : Adversary 1 R} {q s : ℕ} (ha : Bounded a q s) :
    QuantumGame.Bounded (toScalar a) q s := fun pk ↦
  ⟨isChargeBound_reindex (fun b : Fin 1 → I ↦ b default) regOne (fun _ ↦ rfl) (fun _ ↦ rfl)
      (ha pk).1,
    isChargeBound_reindex (fun b : Fin 1 → I ↦ b default) regOne (fun _ ↦ rfl) (fun _ ↦ rfl)
      (ha pk).2⟩

/-- `ofScalar` keeps the number of calls as the number of layers, and the signing requests. -/
theorem bounded_ofScalar {a : QuantumGame.Adversary R} {q s : ℕ}
    (ha : QuantumGame.Bounded a q s) : Bounded (ofScalar a) q s := fun pk ↦
  ⟨isChargeBound_reindex portOne.symm regConst (fun _ ↦ rfl) (fun _ ↦ rfl) (ha pk).1,
    isChargeBound_reindex portOne.symm regConst (fun _ ↦ rfl) (fun _ ↦ rfl) (ha pk).2⟩

/-! ## Sampled worlds -/

/-- Width one to scalar within the budgets, after sampling the actions and the honest
algorithms. -/
theorem sampledWinWithin_toScalar (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → Honest) (q s : ℕ) (a : Adversary 1 R) :
    QuantumGame.sampledWinWithin μ (fun ω ↦ unitaryOracle (A ω)) h q s (toScalar a) =
      sampledWinWithin μ (fun ω ↦ oracle 1 (A ω)) h q s a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winWithin_toScalar (A ω) (h ω) q s a)

/-- Scalar to width one within the budgets, after sampling the actions and the honest
algorithms. -/
theorem sampledWinWithin_ofScalar (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → Honest) (q s : ℕ) (a : QuantumGame.Adversary R) :
    sampledWinWithin μ (fun ω ↦ oracle 1 (A ω)) h q s (ofScalar a) =
      QuantumGame.sampledWinWithin μ (fun ω ↦ unitaryOracle (A ω)) h q s a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winWithin_ofScalar (A ω) (h ω) q s a)

/-- Width one to scalar, after sampling the actions and the honest algorithms. -/
theorem sampledWin_toScalar (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → Honest) (a : Adversary 1 R) :
    QuantumGame.sampledWin μ (fun ω ↦ unitaryOracle (A ω)) h (toScalar a) =
      sampledWin μ (fun ω ↦ oracle 1 (A ω)) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winOf_toScalar (A ω) (h ω) a)

/-- Scalar to width one, after sampling the actions and the honest algorithms. -/
theorem sampledWin_ofScalar (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → Honest) (a : QuantumGame.Adversary R) :
    sampledWin μ (fun ω ↦ oracle 1 (A ω)) h (ofScalar a) =
      QuantumGame.sampledWin μ (fun ω ↦ unitaryOracle (A ω)) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winOf_ofScalar (A ω) (h ω) a)

/-- **Width-one security is scalar security**, for every sampled family of actions, honest
algorithms, signing limit and bound. -/
theorem secure_one_iff (μ : Distribution Ω) (A : Ω → QuantumGame.Action R) (h : Ω → Honest)
    (s : ℕ) (bound : ℕ → ℝ≥0∞) :
    Secure 1 R μ (fun ω ↦ oracle 1 (A ω)) h s bound ↔
      QuantumGame.Secure μ (fun ω ↦ unitaryOracle (A ω)) h s bound :=
  ⟨fun hs q a ↦ (sampledWinWithin_ofScalar μ A h q s a).symm.trans_le (hs q (ofScalar a)),
    fun hs q a ↦ (sampledWinWithin_toScalar μ A h q s a).symm.trans_le (hs q (toScalar a))⟩

end leanSphincs.QuantumGame.Parallel
