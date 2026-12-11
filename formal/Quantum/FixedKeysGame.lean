module

public import Quantum.HardwiredGame

@[expose] public section

/-!
# The fixed-keys runtime and the classical runs at fixed keys

Slice S7 of `quantum-security/qrpm-design.md` (§3.3, §3.8), part 2: a runtime of the hardwired
signature (`Quantum/HardwiredRuntime.lean`) that answers with *fixed keys*, and the runs of the
classical parts of the hardwired game (`Quantum/HardwiredGame.lean`) against it. The comparison
of the hardwired game at fixed keys with the game of `Quantum/Game.lean` is
`Quantum/FixedKeysEquivalence.lean`; the table runtime of `Quantum/HiddenHybrid.lean` averages
over the keys consistent with the honest cells (a later part).

* **Classical steps and partial basis maps.** `classicalStep accepts move`, the partial basis
  map of a classical port (a `classicalKraus` with no quantum part), complete families of them
  (`sum_conjTranspose_classicalStep_mul_self`); `partialBasis f`, the matrix `|a⟩ ↦ |b⟩` for
  `f a = some b`, with its composition rules, in which every classical computation below is
  read off.
* **The fixed-keys runtime** (`fixedKeysRuntime keys memory₀`): the sponge ports are the key
  gates of `keys` (`keyGate`, those of `spongeKeysRuntime`) beside a classical register of the
  programmed cells and the memory (`FixedRegister`); a read port returns the keys' value of
  the read cell (`readTest`, `readMove`); a program port records the programmed cell
  (`programTest`, `programMove`).
* **Classical calls from a definite register state** (`column R d`, the embedding
  `|()⟩ ↦ |d⟩`): a read or program call with its relabelling back
  (`branch_run₂_classicalCall`, `branch_run₂_classicalCall_unit`) moves the register along the
  call's partial injection; `branch_run₂_readCall`, `branch_run₂_programCall`.
* **Deterministic runs** (`DetFrom R d x v d'`: from the register state `d`, the program `x`
  returns `v` with certainty and moves the register to `d'`), closed under sequencing, and the
  programs that run so at fixed keys: the cell reads, the cached reads of a log consistent with
  the keys (`ConsistentKeys`), a sponge round (`detValue_stepReads`), an input's blocks, a
  Keccak-256 query, and every classical computation through the read ports
  (`detValue_readEval`, evaluated at the keys' Keccak-256 `keccakAt`); the program calls
  (`detFrom_programCalls`, folding `programFold`); the signer through the read ports from the
  honest log (`detFrom_signReads`) and the verifier (`detFrom_verifyReads`).

**Status.** Toolkit results about the fixed-keys runtime: no security bound about leanSphincs
is stated. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Matrix
open scoped Kronecker
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Classical steps -/

section classical

variable {Classical : Type} [Fintype Classical] [DecidableEq Classical]

/-- **A classical step**: on the classical states `accepts`, the partial basis map along `move`,
with no quantum part, on the trivial public register of a classical port. -/
def classicalStep (accepts : Classical → Prop) [DecidablePred accepts]
    (move : Classical → Classical) : Matrix (Unit × Classical) (Unit × Classical) ℂ :=
  classicalKraus accepts move fun _ ↦ (1 : Matrix Unit Unit ℂ)

/-- **Completeness of a family of classical steps**: if every `move r` is injective on
`accepts r` and every classical state is accepted by exactly one `r`, the steps form a complete
Kraus family. -/
theorem sum_conjTranspose_classicalStep_mul_self {ι : Type} [Fintype ι]
    (accepts : ι → Classical → Prop) [∀ r, DecidablePred (accepts r)]
    (move : ι → Classical → Classical)
    (hmove : ∀ r b b', accepts r b → accepts r b' → move r b = move r b' → b = b')
    (hunique : ∀ b, ∃! r, accepts r b) :
    ∑ r, (classicalStep (accepts r) (move r))ᴴ * classicalStep (accepts r) (move r) = 1 := by
  simp only [classicalStep, conjTranspose_classicalKraus_mul_self _ _ _ (hmove _)]
  ext ⟨u, b⟩ ⟨u', b'⟩
  obtain ⟨r₀, hr₀, huniq⟩ := hunique b
  simp only [Matrix.sum_apply, blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq,
    Subsingleton.elim u u', true_and]
  by_cases hb : b = b'
  · subst hb
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by
      have : ¬ accepts r b := fun h ↦ hr (huniq r h)
      simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hr₀]
  · simp [hb]

end classical

/-! ## Partial basis maps -/

section partialBasis

variable {A B C : Type*} [DecidableEq B]

/-- **A partial basis map**: `|a⟩ ↦ |b⟩` when `f a = some b`, and `0` when `f a = none`. -/
def partialBasis (f : A → Option B) : Matrix B A ℂ :=
  Matrix.of fun b a ↦ if f a = some b then 1 else 0

theorem partialBasis_apply (f : A → Option B) (b : B) (a : A) :
    partialBasis f b a = if f a = some b then 1 else 0 :=
  rfl

theorem basisMatrix_eq_partialBasis (f : A → B) :
    basisMatrix f = partialBasis fun a ↦ some (f a) := by
  ext b a
  by_cases h : b = f a <;> simp [partialBasis_apply, h, eq_comm]

/-- Partial basis maps compose as their functions do. -/
theorem partialBasis_mul [Fintype B] [DecidableEq C] (g : B → Option C) (f : A → Option B) :
    partialBasis g * partialBasis f = partialBasis fun a ↦ (f a).bind g := by
  ext c a
  simp only [Matrix.mul_apply, partialBasis_apply]
  cases hfa : f a with
  | none => simp
  | some b =>
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [Ne.symm hb']) (by simp)]
    simp

theorem partialBasis_kronecker_one [DecidableEq C] (f : A → Option B) :
    partialBasis f ⊗ₖ (1 : Matrix C C ℂ) =
      partialBasis fun p : A × C ↦ (f p.1).map fun b ↦ (b, p.2) := by
  ext ⟨b, c⟩ ⟨a, c'⟩
  simp only [kroneckerMap_apply, partialBasis_apply, Matrix.one_apply]
  cases f a with
  | none => simp
  | some b' =>
    by_cases h1 : b' = b <;> by_cases h2 : c = c' <;> simp [h1, h2, Prod.ext_iff, eq_comm]

theorem one_kronecker_partialBasis [DecidableEq C] (f : A → Option B) :
    (1 : Matrix C C ℂ) ⊗ₖ partialBasis f =
      partialBasis fun p : C × A ↦ (f p.2).map fun b ↦ (p.1, b) := by
  ext ⟨c, b⟩ ⟨c', a⟩
  simp only [kroneckerMap_apply, partialBasis_apply, Matrix.one_apply]
  cases f a with
  | none => simp
  | some b' =>
    by_cases h1 : b' = b <;> by_cases h2 : c = c' <;> simp [h1, h2, Prod.ext_iff, eq_comm]

theorem partialBasis_const_none : partialBasis (fun _ : A ↦ (none : Option B)) = 0 := by
  ext b a
  simp [partialBasis_apply]

end partialBasis

/-- A classical step is the partial basis map of its move on the accepted states. -/
theorem classicalStep_eq_partialBasis {Classical : Type} [Fintype Classical]
    [DecidableEq Classical] (accepts : Classical → Prop) [DecidablePred accepts]
    (move : Classical → Classical) :
    classicalStep accepts move =
      partialBasis fun s : Unit × Classical ↦
        if accepts s.2 then some ((), move s.2) else none := by
  ext ⟨u, s'⟩ ⟨u', s⟩
  simp only [classicalStep, classicalKraus_apply, partialBasis_apply]
  by_cases h : accepts s <;> simp [h, Prod.ext_iff, eq_comm]

/-! ## Classical calls from a definite register state -/

section generic

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)

/-- The embedding of the trivial register into the runtime's register at the basis state `d`:
`|()⟩ ↦ |d⟩`. -/
noncomputable def column (d : R.D) : MatrixMap Unit R.D :=
  MatrixMap.conj (basisMatrix fun _ : Unit ↦ d)

/-- **A call followed by the relabelling back**: the relabelling after the call's step. -/
theorem branch_run₂_query_relabel (i : spec.Port) (E : QReg) {A C : QReg}
    (ℓ : A ≃ spec.In i × E) (e : QReg.of (spec.Out i × E) ≃ C) (r : spec.Result i) :
    (R.run₂ .instruments ((QuantumComp₂.query (L := LocalSig.instruments) i E ℓ).bind fun r' ↦
        (QComp.act (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r')).branch r =
      MatrixMap.conj (basisMatrix e ⊗ₖ (1 : Matrix R.D R.D ℂ)) ∘ₗ
        (R.queryStep i E ℓ).branch r := by
  rw [QuantumRuntime.run₂_query_bind]
  simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_pure]
  rw [DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.branch_frame_apply,
    SubInstrument.branch_relabel, MatrixMap.amplify_conj]

/-- The core of a classical call: the relabelled step from a definite register state. -/
theorem conj_queryStep_classical (i : spec.Port) {B : QReg} (ℓ : B ≃ spec.In i × B)
    (e : QReg.of (spec.Out i × B) ≃ B) (hℓ : ∀ x, (ℓ x).2 = x) (o : spec.Out i)
    (he : ∀ x, e (o, x) = x) (r : spec.Result i) (test : R.D → Bool) (mv : R.D → R.D)
    (hstep : (R.step i).branch r = MatrixMap.conj (partialBasis fun s : spec.In i × R.D ↦
      if test s.2 then some (o, mv s.2) else none)) (d : R.D) :
    MatrixMap.conj (basisMatrix e ⊗ₖ (1 : Matrix R.D R.D ℂ)) ∘ₗ (R.queryStep i B ℓ).branch r ∘ₗ
      (column R d).amplifyLeft B =
      if test d then (column R (mv d)).amplifyLeft B else 0 := by
  rw [QuantumRuntime.queryStep_branch_eq_conj R hstep B ℓ]
  simp only [column, MatrixMap.amplifyLeft_conj]
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul, basisMatrix_eq_partialBasis,
    basisMatrix_eq_partialBasis, basisMatrix_eq_partialBasis, basisMatrix_eq_partialBasis,
    basisMatrix_eq_partialBasis, partialBasis_kronecker_one, partialBasis_kronecker_one,
    one_kronecker_partialBasis, one_kronecker_partialBasis, partialBasis_mul, partialBasis_mul,
    partialBasis_mul, partialBasis_mul]
  split_ifs with h
  · congr 2
    funext ⟨x, u⟩
    simp [h, hℓ, he]
  · refine (congrArg MatrixMap.conj (?_ : _ = (0 : Matrix _ _ ℂ))).trans MatrixMap.conj_zero
    rw [← partialBasis_const_none]
    congr 1
    funext ⟨x, u⟩
    simp [h]

/-- **A classical call from a definite register state.** A port whose step at `r` is the
partial basis map `|·, d⟩ ↦ |o, mv d⟩` on the states passing `test`, called on the trivial
register (`ℓ`) and relabelled back (`e`), from the register state `d`, moves it to `mv d` when
`test d` and annihilates it otherwise. -/
theorem branch_run₂_classicalCall (i : spec.Port) {B : QReg} (ℓ : B ≃ spec.In i × B)
    (e : QReg.of (spec.Out i × B) ≃ B) (hℓ : ∀ x, (ℓ x).2 = x) (o : spec.Out i)
    (he : ∀ x, e (o, x) = x) (r : spec.Result i) (test : R.D → Bool) (mv : R.D → R.D)
    (hstep : (R.step i).branch r = MatrixMap.conj (partialBasis fun s : spec.In i × R.D ↦
      if test s.2 then some (o, mv s.2) else none)) (d : R.D) :
    (R.run₂ .instruments ((QuantumComp₂.query (L := LocalSig.instruments) i B ℓ).bind fun r' ↦
        (QComp.act (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r')).branch r ∘ₗ
      (column R d).amplifyLeft B =
      if test d then (column R (mv d)).amplifyLeft B else 0 := by
  rw [branch_run₂_query_relabel, LinearMap.comp_assoc]
  exact conj_queryStep_classical R i ℓ e hℓ o he r test mv hstep d

/-- **A classical call whose result is discarded**, from a definite register state: when exactly
one result `r₀` is accepted, the register moves along it with certainty. -/
theorem branch_run₂_classicalCall_unit (i : spec.Port) {B : QReg} (ℓ : B ≃ spec.In i × B)
    (e : QReg.of (spec.Out i × B) ≃ B) (hℓ : ∀ x, (ℓ x).2 = x) (o : spec.Out i)
    (he : ∀ x, e (o, x) = x) [Fintype (spec.Result i)] (test : spec.Result i → R.D → Bool)
    (mv : spec.Result i → R.D → R.D)
    (hstep : ∀ r, (R.step i).branch r = MatrixMap.conj (partialBasis fun s : spec.In i × R.D ↦
      if test r s.2 then some (o, mv r s.2) else none)) (d : R.D) (r₀ : spec.Result i)
    (hr₀ : test r₀ d = true) (huniq : ∀ r, test r d = true → r = r₀) :
    (R.run₂ .instruments ((QuantumComp₂.query (L := LocalSig.instruments) i B ℓ).bind fun _ ↦
        (QComp.act (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure ())).branch () ∘ₗ
      (column R d).amplifyLeft B = (column R (mv r₀ d)).amplifyLeft B := by
  rw [QuantumRuntime.run₂_query_bind]
  simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_pure]
  refine LinearMap.ext fun ρ ↦ ?_
  rw [LinearMap.comp_apply, DSubInstrument.branch_bind_apply, tsum_fintype,
    Finset.sum_eq_single r₀ (fun r _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · have h := LinearMap.congr_fun (conj_queryStep_classical R i ℓ e hℓ o he r₀ (test r₀) (mv r₀)
      (hstep r₀) d) ρ
    rw [ite_eq_left hr₀, LinearMap.comp_apply, LinearMap.comp_apply] at h
    rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp,
      DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj, h]
  · have h := LinearMap.congr_fun (conj_queryStep_classical R i ℓ e hℓ o he r (test r) (mv r)
      (hstep r) d) ρ
    rw [ite_eq_right (fun h' ↦ hr (huniq r h')), LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.zero_apply] at h
    rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp,
      DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj, h]

end generic

/-! ## The fixed-keys runtime -/

section runtime

variable {Rate Capacity Memory : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Memory]
  [DecidableEq Memory]

variable (Rate Capacity Memory) in
/-- The classical register of the fixed-keys runtime: the programmed cells and the memory. -/
abbrev FixedRegister : Type := HardwiredCells Rate Capacity × Memory

variable (keys : SpongeKeys Rate Capacity)

/-- **Whether a read accepts a classical state under an outcome** `r = (outcome, memory)`: the
memory is `r.2` and the outcome is the keys' value of the read cell. -/
def readTest : (port : ReadPort Rate Capacity Memory) → port.Result →
    FixedRegister Rate Capacity Memory → Bool
  | .readCapacityKeyIn block _, r, b => b.2 = r.2 ∧ r.1 = some (keys.capacityKeyIn block)
  | .readCapacityKeyOut rateMid _, r, b => b.2 = r.2 ∧ r.1 = some (keys.capacityKeyOut rateMid)
  | .readRateKey capacity _, r, b => b.2 = r.2 ∧ r.1 = some (keys.rateKey capacity)

/-- The classical state after a read with an outcome: the memory updated by the outcome. -/
def readMove : (port : ReadPort Rate Capacity Memory) → port.Result →
    FixedRegister Rate Capacity Memory → FixedRegister Rate Capacity Memory
  | .readCapacityKeyIn _ update, r, b => (b.1, update r.2 r.1)
  | .readCapacityKeyOut _ update, r, b => (b.1, update r.2 r.1)
  | .readRateKey _ update, r, b => (b.1, update r.2 r.1)

/-- The Kraus operators of a read port at fixed keys: the classical step of its test and move. -/
noncomputable def fixedReadKraus (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    Matrix (Unit × FixedRegister Rate Capacity Memory) (Unit × FixedRegister Rate Capacity Memory)
      ℂ :=
  classicalStep (fun b ↦ readTest keys port r b = true) (readMove port r)

/-- A read of `capacityKeyIn` at fixed keys accepts every classical state under exactly one
outcome and moves it injectively: the operators form a complete family. -/
theorem sum_fixedReadKraus_capacityKeyIn (block : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, (fixedReadKraus keys (.readCapacityKeyIn block update) r)ᴴ *
      fixedReadKraus keys (.readCapacityKeyIn block update) r = 1 := by
  refine sum_conjTranspose_classicalStep_mul_self _ _ ?_ ?_
  · rintro r ⟨W, m⟩ ⟨W', m'⟩ h h' heq
    simp only [readTest, decide_eq_true_eq] at h h'
    simp only [readMove, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (h.1.trans h'.1.symm)
  · rintro ⟨W, m⟩
    refine ⟨(some (keys.capacityKeyIn block), m), by simp [readTest], ?_⟩
    rintro ⟨outcome, m'⟩ h
    simp only [readTest, decide_eq_true_eq] at h
    rw [h.2, h.1]

theorem sum_fixedReadKraus_capacityKeyOut (rateMid : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, (fixedReadKraus keys (.readCapacityKeyOut rateMid update) r)ᴴ *
      fixedReadKraus keys (.readCapacityKeyOut rateMid update) r = 1 := by
  refine sum_conjTranspose_classicalStep_mul_self _ _ ?_ ?_
  · rintro r ⟨W, m⟩ ⟨W', m'⟩ h h' heq
    simp only [readTest, decide_eq_true_eq] at h h'
    simp only [readMove, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (h.1.trans h'.1.symm)
  · rintro ⟨W, m⟩
    refine ⟨(some (keys.capacityKeyOut rateMid), m), by simp [readTest], ?_⟩
    rintro ⟨outcome, m'⟩ h
    simp only [readTest, decide_eq_true_eq] at h
    rw [h.2, h.1]

theorem sum_fixedReadKraus_rateKey (capacity : Capacity)
    (update : Memory → Option Rate → Memory) :
    ∑ r, (fixedReadKraus keys (.readRateKey capacity update) r)ᴴ *
      fixedReadKraus keys (.readRateKey capacity update) r = 1 := by
  refine sum_conjTranspose_classicalStep_mul_self _ _ ?_ ?_
  · rintro r ⟨W, m⟩ ⟨W', m'⟩ h h' heq
    simp only [readTest, decide_eq_true_eq] at h h'
    simp only [readMove, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (h.1.trans h'.1.symm)
  · rintro ⟨W, m⟩
    refine ⟨(some (keys.rateKey capacity), m), by simp [readTest], ?_⟩
    rintro ⟨outcome, m'⟩ h
    simp only [readTest, decide_eq_true_eq] at h
    rw [h.2, h.1]

variable (Memory) in
/-- **Whether a program call accepts a classical state under an outcome** `r = (database content,
old hardwired value)`: the content is `none` and the cell held `r.2`. -/
def programTest : (port : ProgramPort Rate Capacity) → port.Result →
    FixedRegister Rate Capacity Memory → Bool
  | .programCapacityKeyIn block _, r, b => r.1 = none ∧ b.1.1 block = r.2
  | .programCapacityKeyOut rateMid _, r, b => r.1 = none ∧ b.1.2.1 rateMid = r.2
  | .programRateKey capacity _, r, b => r.1 = none ∧ b.1.2.2 capacity = r.2

variable (Memory) in
/-- The classical state after a program call: the cell recorded with its value. -/
def programMove : (port : ProgramPort Rate Capacity) → port.Result →
    FixedRegister Rate Capacity Memory → FixedRegister Rate Capacity Memory
  | .programCapacityKeyIn block value, _, b => (updateCapacityKeyIn b.1 block value, b.2)
  | .programCapacityKeyOut rateMid value, _, b => (updateCapacityKeyOut b.1 rateMid value, b.2)
  | .programRateKey capacity value, _, b => (updateRateKey b.1 capacity value, b.2)

variable (Memory) in
/-- The Kraus operators of a program port at fixed keys: the classical step of its test and
move. -/
noncomputable def fixedProgramKraus (port : ProgramPort Rate Capacity) (r : port.Result) :
    Matrix (Unit × FixedRegister Rate Capacity Memory) (Unit × FixedRegister Rate Capacity Memory)
      ℂ :=
  classicalStep (fun b ↦ programTest Memory port r b = true) (programMove Memory port r)

/-- Hardwiring `capacityKeyIn` at fixed keys accepts every classical state under exactly one
outcome and moves it injectively: the operators form a complete family. -/
theorem sum_fixedProgramKraus_capacityKeyIn (block : Rate) (value : Capacity) :
    ∑ r, (fixedProgramKraus Memory (.programCapacityKeyIn block value) r)ᴴ *
      fixedProgramKraus Memory (.programCapacityKeyIn block value) r = 1 := by
  refine sum_conjTranspose_classicalStep_mul_self _ _ ?_ ?_
  · rintro r ⟨W, m⟩ ⟨W', m'⟩ h h' heq
    simp only [programTest, decide_eq_true_eq] at h h'
    simp only [programMove, Prod.mk.injEq, updateCapacityKeyIn] at heq
    exact Prod.ext (Prod.ext (update_eq_update_iff (h.2.trans h'.2.symm) heq.1.1)
      (Prod.ext heq.1.2.1 heq.1.2.2)) heq.2
  · rintro ⟨W, m⟩
    refine ⟨(none, W.1 block), by simp [programTest], ?_⟩
    rintro ⟨content, old⟩ h
    simp only [programTest, decide_eq_true_eq] at h
    rw [h.1, h.2]

theorem sum_fixedProgramKraus_capacityKeyOut (rateMid : Rate) (value : Capacity) :
    ∑ r, (fixedProgramKraus Memory (.programCapacityKeyOut rateMid value) r)ᴴ *
      fixedProgramKraus Memory (.programCapacityKeyOut rateMid value) r = 1 := by
  refine sum_conjTranspose_classicalStep_mul_self _ _ ?_ ?_
  · rintro r ⟨W, m⟩ ⟨W', m'⟩ h h' heq
    simp only [programTest, decide_eq_true_eq] at h h'
    simp only [programMove, Prod.mk.injEq, updateCapacityKeyOut] at heq
    exact Prod.ext (Prod.ext heq.1.1
      (Prod.ext (update_eq_update_iff (h.2.trans h'.2.symm) heq.1.2.1) heq.1.2.2)) heq.2
  · rintro ⟨W, m⟩
    refine ⟨(none, W.2.1 rateMid), by simp [programTest], ?_⟩
    rintro ⟨content, old⟩ h
    simp only [programTest, decide_eq_true_eq] at h
    rw [h.1, h.2]

theorem sum_fixedProgramKraus_rateKey (capacity : Capacity) (value : Rate) :
    ∑ r, (fixedProgramKraus Memory (.programRateKey capacity value) r)ᴴ *
      fixedProgramKraus Memory (.programRateKey capacity value) r = 1 := by
  refine sum_conjTranspose_classicalStep_mul_self _ _ ?_ ?_
  · rintro r ⟨W, m⟩ ⟨W', m'⟩ h h' heq
    simp only [programTest, decide_eq_true_eq] at h h'
    simp only [programMove, Prod.mk.injEq, updateRateKey] at heq
    exact Prod.ext (Prod.ext heq.1.1
      (Prod.ext heq.1.2.1 (update_eq_update_iff (h.2.trans h'.2.symm) heq.1.2.2))) heq.2
  · rintro ⟨W, m⟩
    refine ⟨(none, W.2.2 capacity), by simp [programTest], ?_⟩
    rintro ⟨content, old⟩ h
    simp only [programTest, decide_eq_true_eq] at h
    rw [h.1, h.2]

/-- The read ports at fixed keys, as subinstruments. -/
noncomputable def fixedReadStep :
    (port : ReadPort Rate Capacity Memory) →
      SubInstrument (Unit × FixedRegister Rate Capacity Memory)
        (Unit × FixedRegister Rate Capacity Memory) port.Result
  | .readCapacityKeyIn block update =>
    SubInstrument.ofKraus (fixedReadKraus keys (.readCapacityKeyIn block update))
      (sum_fixedReadKraus_capacityKeyIn keys block update)
  | .readCapacityKeyOut rateMid update =>
    SubInstrument.ofKraus (fixedReadKraus keys (.readCapacityKeyOut rateMid update))
      (sum_fixedReadKraus_capacityKeyOut keys rateMid update)
  | .readRateKey capacity update =>
    SubInstrument.ofKraus (fixedReadKraus keys (.readRateKey capacity update))
      (sum_fixedReadKraus_rateKey keys capacity update)

variable (Memory) in
/-- The program ports at fixed keys, as subinstruments. -/
noncomputable def fixedProgramStep :
    (port : ProgramPort Rate Capacity) →
      SubInstrument (Unit × FixedRegister Rate Capacity Memory)
        (Unit × FixedRegister Rate Capacity Memory) port.Result
  | .programCapacityKeyIn block value =>
    SubInstrument.ofKraus (fixedProgramKraus Memory (.programCapacityKeyIn block value))
      (sum_fixedProgramKraus_capacityKeyIn block value)
  | .programCapacityKeyOut rateMid value =>
    SubInstrument.ofKraus (fixedProgramKraus Memory (.programCapacityKeyOut rateMid value))
      (sum_fixedProgramKraus_capacityKeyOut rateMid value)
  | .programRateKey capacity value =>
    SubInstrument.ofKraus (fixedProgramKraus Memory (.programRateKey capacity value))
      (sum_fixedProgramKraus_rateKey capacity value)

theorem fixedReadStep_branch (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    (fixedReadStep keys port).branch r = MatrixMap.conj (fixedReadKraus keys port r) := by
  cases port <;> rfl

theorem fixedProgramStep_branch (port : ProgramPort Rate Capacity) (r : port.Result) :
    (fixedProgramStep Memory port).branch r =
      MatrixMap.conj (fixedProgramKraus Memory port r) := by
  cases port <;> rfl

/-- The gate of a key port: the oracle query of its table. -/
noncomputable def keyGate :
    (port : SpongeKeyPort) →
      SubInstrument ((spongeKeySpec Rate Capacity).In port)
        ((spongeKeySpec Rate Capacity).Out port) Unit
  | .capacityKeyIn => oracleQuery keys.capacityKeyIn
  | .capacityKeyOut => oracleQuery keys.capacityKeyOut
  | .rateKey => oracleQuery keys.rateKey

/-- The key oracle's steps are the gates beside the trivial register. -/
theorem spongeKeysRuntime_step_eq_frame (port : SpongeKeyPort) :
    (spongeKeysRuntime keys).step port = (keyGate keys port).frame Unit := by
  cases port <;> rfl

/-- **The fixed-keys runtime.** The sponge ports are the key gates of `keys` beside the
classical register, the read ports return the keys' values, the program ports record the
programmed cells; the register starts with no programmed cell and the memory `memory₀`. -/
noncomputable def fixedKeysRuntime (memory₀ : Memory) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (FixedRegister Rate Capacity Memory)
  init := SubState.basis (emptyHardwiredCells Rate Capacity, memory₀)
  step
    | .inl (.inl port) => (keyGate keys port).frame (FixedRegister Rate Capacity Memory)
    | .inl (.inr port) => fixedReadStep keys port
    | .inr port => fixedProgramStep Memory port

variable (memory₀ : Memory)

theorem fixedKeysRuntime_step_sponge (port : SpongeKeyPort) :
    (fixedKeysRuntime keys memory₀).step (.inl (.inl port)) =
      (keyGate keys port).frame (FixedRegister Rate Capacity Memory) :=
  rfl

theorem fixedKeysRuntime_step_read (port : ReadPort Rate Capacity Memory) :
    (fixedKeysRuntime keys memory₀).step (.inl (.inr port)) = fixedReadStep keys port :=
  rfl

theorem fixedKeysRuntime_step_program (port : ProgramPort Rate Capacity) :
    (fixedKeysRuntime keys memory₀).step (.inr port) = fixedProgramStep Memory port :=
  rfl

/-- **A read call from the classical state `b`** returns the keys' value of the cell and moves
to the read's state (`readMove`). -/
theorem branch_run₂_readCall {B : QReg} (port : ReadPort Rate Capacity Memory) (r : port.Result)
    (b : FixedRegister Rate Capacity Memory) :
    ((fixedKeysRuntime keys memory₀).run₂ .instruments (readCall (B := B) port)).branch r ∘ₗ
        (column (fixedKeysRuntime keys memory₀) b).amplifyLeft B =
      if readTest keys port r b then
        (column (fixedKeysRuntime keys memory₀) (readMove port r b)).amplifyLeft B else 0 :=
  branch_run₂_classicalCall (fixedKeysRuntime keys memory₀) (.inl (.inr port)) (readSplit port)
    (readSplit port).symm (fun _ ↦ rfl) () (fun _ ↦ rfl) r (readTest keys port r)
    (readMove port r) ((fixedReadStep_branch keys port r).trans
      (congrArg MatrixMap.conj (classicalStep_eq_partialBasis _ _))) b

/-- **A program call from the classical state `b`** records the cell (`programMove`), under the
outcome that reports the cell's old value and no database content. -/
theorem branch_run₂_programCall {B : QReg} (port : ProgramPort Rate Capacity) (r : port.Result)
    (b : FixedRegister Rate Capacity Memory) :
    ((fixedKeysRuntime keys memory₀).run₂ .instruments
        ((QuantumComp₂.query (L := LocalSig.instruments)
          (spec := hardwiredSpec Rate Capacity Memory) (.inr port) B
            (Equiv.punitProd B).symm).bind fun r' ↦
          (QComp.act (SubInstrument.relabel (Equiv.punitProd B).symm.symm)).bind fun _ ↦
            QuantumComp₂.pure r')).branch r ∘ₗ
        (column (fixedKeysRuntime keys memory₀) b).amplifyLeft B =
      if programTest Memory port r b then
        (column (fixedKeysRuntime keys memory₀) (programMove Memory port r b)).amplifyLeft B
      else 0 :=
  branch_run₂_classicalCall (fixedKeysRuntime keys memory₀) (.inr port) (Equiv.punitProd B).symm
    (Equiv.punitProd B).symm.symm (fun _ ↦ rfl) () (fun _ ↦ rfl) r (programTest Memory port r)
    (programMove Memory port r) ((fixedProgramStep_branch port r).trans
      (congrArg MatrixMap.conj (classicalStep_eq_partialBasis _ _))) b

end runtime

/-! ## Programs that run deterministically from a register state -/

section det

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec) {B : QReg} {α β : Type}

open scoped Classical in
/-- **A program that runs deterministically from the register state `d`**: on the register `B`
beside the runtime's register in the basis state `d`, the program `x` returns `v` with certainty,
leaves `B` alone and moves the runtime's register to `d'`. -/
def DetFrom (d : R.D) (x : QComp spec B B α) (v : α) (d' : R.D) : Prop :=
  ∀ a, (R.run₂ .instruments x).branch a ∘ₗ (column R d).amplifyLeft B =
    if a = v then (column R d').amplifyLeft B else 0

variable {R}

theorem detFrom_pure (d : R.D) (v : α) :
    DetFrom R d (QuantumComp₂.pure v : QComp spec B B α) v d := by
  intro a
  rw [QuantumRuntime.run₂_pure]
  by_cases h : a = v
  · subst h
    rw [SubInstrument.branch_pure_self, ite_eq_left rfl, LinearMap.id_comp]
  · rw [SubInstrument.branch_pure_of_ne h, ite_eq_right h, LinearMap.zero_comp]

theorem DetFrom.bind {d d' d'' : R.D} {x : QComp spec B B α} {v : α}
    {k : α → QComp spec B B β} {w : β} (hx : DetFrom R d x v d')
    (hk : DetFrom R d' (k v) w d'') : DetFrom R d (x.bind k) w d'' := by
  intro a
  refine LinearMap.ext fun ρ ↦ ?_
  rw [LinearMap.comp_apply, QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_apply,
    tsum_eq_single v fun a' ha' ↦ ?_]
  · have h₁ := LinearMap.congr_fun (hx v) ρ
    rw [LinearMap.comp_apply, ite_eq_left rfl] at h₁
    rw [h₁]
    exact LinearMap.congr_fun (hk a) ρ
  · have h₁ := LinearMap.congr_fun (hx a') ρ
    rw [LinearMap.comp_apply, ite_eq_right ha', LinearMap.zero_apply] at h₁
    rw [h₁, map_zero]

theorem DetFrom.map {d d' : R.D} {x : QComp spec B B α} {v : α} (hx : DetFrom R d x v d')
    (f : α → β) : DetFrom R d (x.map f) (f v) d' := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact hx.bind (detFrom_pure d' (f v))

theorem DetFrom.congr {d d' : R.D} {x : QComp spec B B α} {v v' : α}
    (hx : DetFrom R d x v d') (h : v = v') : DetFrom R d x v' d' :=
  h ▸ hx

end det

/-! ## The reads and program calls at fixed keys -/

section fixed

variable {Rate Capacity Memory : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Memory]
  [DecidableEq Memory] (keys : SpongeKeys Rate Capacity) (memory₀ : Memory) {B : QReg}

/-- The outcome of a read from the classical state `b` at fixed keys: the keys' value of the
cell and the memory. -/
def readOutcome : (port : ReadPort Rate Capacity Memory) → FixedRegister Rate Capacity Memory →
    port.Result
  | .readCapacityKeyIn block _, b => (some (keys.capacityKeyIn block), b.2)
  | .readCapacityKeyOut rateMid _, b => (some (keys.capacityKeyOut rateMid), b.2)
  | .readRateKey capacity _, b => (some (keys.rateKey capacity), b.2)

theorem readTest_eq_true_iff (port : ReadPort Rate Capacity Memory) (r : port.Result)
    (b : FixedRegister Rate Capacity Memory) :
    readTest keys port r b = true ↔ r = readOutcome keys port b := by
  cases port <;> obtain ⟨outcome, m⟩ := r <;>
  · simp only [readTest, readOutcome, decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨h.2, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1⟩⟩

/-- A read call runs deterministically: its outcome from `b` is `readOutcome`. -/
theorem detFrom_readCall (port : ReadPort Rate Capacity Memory)
    (b : FixedRegister Rate Capacity Memory) :
    DetFrom (fixedKeysRuntime keys memory₀) b (readCall (B := B) port) (readOutcome keys port b)
      (readMove port (readOutcome keys port b) b) := by
  intro r
  rw [branch_run₂_readCall]
  by_cases h : r = readOutcome keys port b
  · subst h
    rw [ite_eq_left ((readTest_eq_true_iff keys port _ b).2 rfl), ite_eq_left rfl]
  · rw [ite_eq_right (fun h' ↦ h ((readTest_eq_true_iff keys port _ b).1 h')), ite_eq_right h]

theorem detFrom_readCapacityKeyInCell (block : Rate) (b : FixedRegister Rate Capacity Memory) :
    DetFrom (fixedKeysRuntime keys memory₀) b (readCapacityKeyInCell (B := B) block)
      (some (keys.capacityKeyIn block)) b :=
  (detFrom_readCall keys memory₀ (.readCapacityKeyIn block keepMemory) b).map Prod.fst

theorem detFrom_readCapacityKeyOutCell (rateMid : Rate) (b : FixedRegister Rate Capacity Memory) :
    DetFrom (fixedKeysRuntime keys memory₀) b (readCapacityKeyOutCell (B := B) rateMid)
      (some (keys.capacityKeyOut rateMid)) b :=
  (detFrom_readCall keys memory₀ (.readCapacityKeyOut rateMid keepMemory) b).map Prod.fst

theorem detFrom_readRateKeyCell (capacity : Capacity) (b : FixedRegister Rate Capacity Memory) :
    DetFrom (fixedKeysRuntime keys memory₀) b (readRateKeyCell (B := B) capacity)
      (some (keys.rateKey capacity)) b :=
  (detFrom_readCall keys memory₀ (.readRateKey capacity keepMemory) b).map Prod.fst

/-- Recording the keys' value at a cell keeps the log consistent with the keys. -/
theorem consistentKeys_updateCapacityKeyIn {log : HardwiredCells Rate Capacity}
    (h : ConsistentKeys keys log.toSpongeDatabases) (block : Rate) :
    ConsistentKeys keys
      (updateCapacityKeyIn log block (keys.capacityKeyIn block)).toSpongeDatabases := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun block' keyIn hk ↦ ?_, h₂, h₃⟩
  change Function.update log.1 block (some (keys.capacityKeyIn block)) block' = some keyIn at hk
  by_cases hb : block' = block
  · subst hb
    rw [Function.update_self] at hk
    exact (Option.some.inj hk).symm
  · rw [Function.update_of_ne hb] at hk
    exact h₁ block' keyIn hk

theorem consistentKeys_updateCapacityKeyOut {log : HardwiredCells Rate Capacity}
    (h : ConsistentKeys keys log.toSpongeDatabases) (rateMid : Rate) :
    ConsistentKeys keys
      (updateCapacityKeyOut log rateMid (keys.capacityKeyOut rateMid)).toSpongeDatabases := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, fun rateMid' keyOut hk ↦ ?_, h₃⟩
  change Function.update log.2.1 rateMid (some (keys.capacityKeyOut rateMid)) rateMid' =
    some keyOut at hk
  by_cases hb : rateMid' = rateMid
  · subst hb
    rw [Function.update_self] at hk
    exact (Option.some.inj hk).symm
  · rw [Function.update_of_ne hb] at hk
    exact h₂ rateMid' keyOut hk

theorem consistentKeys_updateRateKey {log : HardwiredCells Rate Capacity}
    (h : ConsistentKeys keys log.toSpongeDatabases) (capacity : Capacity) :
    ConsistentKeys keys
      (updateRateKey log capacity (keys.rateKey capacity)).toSpongeDatabases := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, h₂, fun capacity' keyRate hk ↦ ?_⟩
  change Function.update log.2.2 capacity (some (keys.rateKey capacity)) capacity' =
    some keyRate at hk
  by_cases hb : capacity' = capacity
  · subst hb
    rw [Function.update_self] at hk
    exact (Option.some.inj hk).symm
  · rw [Function.update_of_ne hb] at hk
    exact h₃ capacity' keyRate hk

/-- A cached read whose log holds the read's value, or nothing, returns the value. -/
theorem detValue_cachedRead {Value : Type} {logged : Option Value} {value : Value}
    (hlogged : ∀ v, logged = some v → v = value)
    {read : QComp (hardwiredSpec Rate Capacity Memory) B B (Option Value)}
    {b : FixedRegister Rate Capacity Memory}
    (hread : DetFrom (fixedKeysRuntime keys memory₀) b read (some value) b) :
    ∃ leaf : {outcome : Option Value // ∀ v, logged = some v → outcome = some v},
      leaf.1 = some value ∧
        DetFrom (fixedKeysRuntime keys memory₀) b (cachedRead logged read) leaf b := by
  cases logged with
  | none => exact ⟨_, rfl, hread.map _⟩
  | some v =>
    obtain rfl := hlogged v rfl
    exact ⟨_, rfl, detFrom_pure _ _⟩

end fixed

/-! ## The read layers at fixed keys -/

section layers

variable [Params] (keys : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
  {Memory : Type} [Fintype Memory] [DecidableEq Memory] (memory₀ : Memory) {B : QReg}

/-- Keccak-256 at the decomposed permutation of the keys. -/
def keccakAt : QueryImpl HashSpec Id := fun input ↦
  pure (rateOutput hashOutputBits (by decide)
    (spongeOutput (spongePerm keys π) (blocks padFirst input)))

/-- **A round through the read ports at fixed keys** from a log consistent with the keys: the
honest round, with the log still consistent. -/
theorem detValue_stepReads {log : ReadLog} (hcons : ConsistentKeys keys log.toSpongeDatabases)
    (state : SpongeState) (block : RateBits) (b : FixedRegister RateBits CapacityBits Memory) :
    ∃ leaf : StepResult π log state block,
      leaf.1.1 = some (absorbStep (spongePerm keys π) state block) ∧
        ConsistentKeys keys leaf.1.2.toSpongeDatabases ∧
        DetFrom (fixedKeysRuntime keys memory₀) b
          (stepReads π (B := B) (Memory := Memory) log state block) leaf b := by
  obtain ⟨⟨o₁, hp₁⟩, ho₁, hd₁⟩ := detValue_cachedRead keys memory₀
    (fun v hv ↦ hcons.1 _ v hv) (detFrom_readCapacityKeyInCell keys memory₀ (state.1 + block) b)
  simp only at ho₁
  subst ho₁
  have hcons₁ := consistentKeys_updateCapacityKeyIn keys hcons (state.1 + block)
  obtain ⟨⟨o₂, hp₂⟩, ho₂, hd₂⟩ := detValue_cachedRead keys memory₀
    (fun v hv ↦ hcons₁.2.1 _ v hv) (detFrom_readCapacityKeyOutCell keys memory₀
      (π (state.1 + block, state.2 + keys.capacityKeyIn (state.1 + block))).1 b)
  simp only at ho₂
  subst ho₂
  have hcons₂ := consistentKeys_updateCapacityKeyOut keys hcons₁
    (π (state.1 + block, state.2 + keys.capacityKeyIn (state.1 + block))).1
  obtain ⟨⟨o₃, hp₃⟩, ho₃, hd₃⟩ := detValue_cachedRead keys memory₀
    (fun v hv ↦ hcons₂.2.2 _ v hv) (detFrom_readRateKeyCell keys memory₀
      ((π (state.1 + block, state.2 + keys.capacityKeyIn (state.1 + block))).2 +
        keys.capacityKeyOut
          (π (state.1 + block, state.2 + keys.capacityKeyIn (state.1 + block))).1) b)
  simp only at ho₃
  subst ho₃
  refine ⟨_, ?_, ?_, hd₁.bind (hd₂.bind (hd₃.bind (detFrom_pure _ _)))⟩
  · rfl
  · exact consistentKeys_updateRateKey keys hcons₂ _

/-- **The blocks of an input through the read ports at fixed keys**: the honest absorption, with
the log still consistent. -/
theorem detValue_absorbReads (b : FixedRegister RateBits CapacityBits Memory) :
    ∀ (blocks : List RateBits) (log : ReadLog) (state : SpongeState),
      ConsistentKeys keys log.toSpongeDatabases →
      ∃ leaf : AbsorbResult π log state blocks,
        leaf.1.1 = some (absorbFrom (spongePerm keys π) state blocks) ∧
          ConsistentKeys keys leaf.1.2.toSpongeDatabases ∧
          DetFrom (fixedKeysRuntime keys memory₀) b
            (absorbReads π (B := B) (Memory := Memory) log state blocks) leaf b
  | [], log, state, hcons => ⟨_, rfl, hcons, detFrom_pure _ _⟩
  | block :: rest, log, state, hcons => by
    obtain ⟨⟨⟨o, log'⟩, hp⟩, ho, hcons', hd⟩ :=
      detValue_stepReads keys π memory₀ hcons state block b
    simp only at ho
    subst ho
    obtain ⟨leaf', hv', hcons'', hd'⟩ :=
      detValue_absorbReads b rest log' (absorbStep (spongePerm keys π) state block) hcons'
    refine ⟨_, ?_, hcons'', hd.bind (hd'.map _)⟩
    exact hv'

/-- **A Keccak-256 query through the read ports at fixed keys**: the keys' answer, read, with the
log still consistent. -/
theorem detValue_answerReads {log : ReadLog} (hcons : ConsistentKeys keys log.toSpongeDatabases)
    (input : HashInput) (b : FixedRegister RateBits CapacityBits Memory) :
    ∃ leaf : AnswerResult π log input,
      leaf.1.1 = (keccakAt keys π input).run ∧ leaf.1.2.2 = true ∧
        ConsistentKeys keys leaf.1.2.1.toSpongeDatabases ∧
        DetFrom (fixedKeysRuntime keys memory₀) b
          (answerReads π (B := B) (Memory := Memory) log input) leaf b := by
  obtain ⟨⟨⟨o, log'⟩, hp⟩, ho, hcons', hd⟩ :=
    detValue_absorbReads keys π memory₀ b (blocks padFirst input) log 0 hcons
  simp only at ho
  subst ho
  refine ⟨_, ?_, ?_, hcons', hd.map _⟩
  · show (((some (absorbFrom (spongePerm keys π) 0 (blocks padFirst input))).map Prod.fst).elim 0
      (rateOutput hashOutputBits (by decide))) = _
    simp only [Option.map_some, Option.elim, keccakAt, spongeOutput, absorbBlocks]
    rfl
  · rfl

/-- **A classical computation through the read ports at fixed keys** evaluates at the keys'
Keccak-256, with the log still consistent. -/
theorem detValue_readEval {α : Type} (b : FixedRegister RateBits CapacityBits Memory) :
    ∀ (log : ReadLog) (oa : OracleComp HashSpec α), ConsistentKeys keys log.toSpongeDatabases →
      ∃ leaf : EvalResult π log true oa,
        leaf.1.1 = evalWithAnswerFn (keccakAt keys π) oa ∧
          ConsistentKeys keys leaf.1.2.1.toSpongeDatabases ∧
          DetFrom (fixedKeysRuntime keys memory₀) b
            (readEval π (B := B) (Memory := Memory) true log oa) leaf b
  | log, .pure value, hcons => ⟨_, rfl, hcons, detFrom_pure _ _⟩
  | log, .liftBind input continuation, hcons => by
    obtain ⟨⟨⟨value, log₁, ok₁⟩, hp⟩, hv, hok, hcons₁, hd⟩ :=
      detValue_answerReads keys π memory₀ hcons input b
    simp only at hv hok
    subst hok
    obtain ⟨leaf', hv', hcons', hd'⟩ := detValue_readEval b log₁ (continuation value) hcons₁
    refine ⟨_, ?_, hcons', hd.bind (hd'.map _)⟩
    rw [evalWithAnswerFn_liftBind, ← hv]
    exact hv'

end layers

/-! ## The program calls, the signer and the verifier at fixed keys -/

section game

open leanSphincs.Quantum.SufCma

variable [Params] (keys : SpongeKeys RateBits CapacityBits) {B : QReg}

/-- The outcome of a program call from the classical state `b`: no database content, the
cell's old value. -/
def programOutcome : (port : ProgramPort RateBits CapacityBits) →
    FixedRegister RateBits CapacityBits Unit → port.Result
  | .programCapacityKeyIn block _, b => (none, b.1.1 block)
  | .programCapacityKeyOut rateMid _, b => (none, b.1.2.1 rateMid)
  | .programRateKey capacity _, b => (none, b.1.2.2 capacity)

theorem programTest_eq_true_iff (port : ProgramPort RateBits CapacityBits) (r : port.Result)
    (b : FixedRegister RateBits CapacityBits Unit) :
    programTest Unit port r b = true ↔ r = programOutcome port b := by
  cases port <;> obtain ⟨content, old⟩ := r <;>
  · simp only [programTest, programOutcome, decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨h.1, h.2.symm⟩, fun h ↦ ⟨h.1, h.2.symm⟩⟩

theorem detFrom_programCall_aux (port : ProgramPort RateBits CapacityBits)
    [inst : Fintype port.Result] (b : FixedRegister RateBits CapacityBits Unit) :
    DetFrom (fixedKeysRuntime keys ()) b (programCall (B := B) port) ()
      (programMove Unit port (programOutcome port b) b) := by
  have : Fintype ((hardwiredSpec RateBits CapacityBits Unit).Result (.inr port)) := inst
  intro u
  rw [ite_eq_left (Subsingleton.elim u ())]
  exact branch_run₂_classicalCall_unit (fixedKeysRuntime keys ()) (.inr port) (unitSplit B port)
    (unitSplit B port).symm (fun _ ↦ rfl) () (fun _ ↦ rfl) (programTest Unit port)
    (programMove Unit port) (fun r ↦ (fixedProgramStep_branch port r).trans
      (congrArg MatrixMap.conj (classicalStep_eq_partialBasis _ _))) b
    (programOutcome port b) ((programTest_eq_true_iff port _ b).2 rfl)
    (fun r hr ↦ (programTest_eq_true_iff port r b).1 hr)

/-- **A program call runs deterministically**: it records the cell. -/
theorem detFrom_programCall (port : ProgramPort RateBits CapacityBits)
    (b : FixedRegister RateBits CapacityBits Unit) :
    DetFrom (fixedKeysRuntime keys ()) b (programCall (B := B) port) ()
      (programMove Unit port (programOutcome port b) b) := by
  cases port <;> exact detFrom_programCall_aux keys _ b

/-- The classical state after the program calls of a list of ports, in order. -/
def programFold : List (ProgramPort RateBits CapacityBits) →
    FixedRegister RateBits CapacityBits Unit → FixedRegister RateBits CapacityBits Unit
  | [], b => b
  | port :: rest, b => programFold rest (programMove Unit port (programOutcome port b) b)

/-- The sequencing step of the program calls of a list. -/
theorem detFrom_programCalls_cons (port : ProgramPort RateBits CapacityBits)
    (rest : List (ProgramPort RateBits CapacityBits))
    (h : ∀ b : FixedRegister RateBits CapacityBits Unit,
      DetFrom (fixedKeysRuntime keys ()) b (programCalls (B := B) rest) () (programFold rest b))
    (b : FixedRegister RateBits CapacityBits Unit) :
    DetFrom (fixedKeysRuntime keys ()) b (programCalls (B := B) (port :: rest)) ()
      (programFold (port :: rest) b) :=
  (detFrom_programCall keys port b).bind (h _)

section programList

attribute [local irreducible] DetFrom

/-- **The program calls of a list run deterministically**: they record the cells in order. -/
theorem detFrom_programCalls :
    ∀ (ports : List (ProgramPort RateBits CapacityBits))
      (b : FixedRegister RateBits CapacityBits Unit),
      DetFrom (fixedKeysRuntime keys ()) b (programCalls (B := B) ports) () (programFold ports b)
  | [], b => by
    rw [show programCalls (B := B) ([] : List (ProgramPort RateBits CapacityBits)) =
      QuantumComp₂.pure () from rfl, show programFold [] b = b from rfl]
    exact detFrom_pure (R := fixedKeysRuntime keys ()) b ()
  | port :: rest, b => detFrom_programCalls_cons keys port rest (detFrom_programCalls rest) b

end programList

/-- The empty log is consistent with every key. -/
theorem consistentKeys_empty :
    ConsistentKeys keys (emptyHardwiredCells RateBits CapacityBits).toSpongeDatabases :=
  ⟨fun _ _ h ↦ absurd h (Option.some_ne_none _).symm,
    fun _ _ h ↦ absurd h (Option.some_ne_none _).symm,
    fun _ _ h ↦ absurd h (Option.some_ne_none _).symm⟩

/-- **The signer through the read ports at fixed keys consistent with the honest log** (hence
with the signer's cache) returns
the signer's computation evaluated at the keys' Keccak-256. -/
theorem detFrom_signReads (θ : DecomposedTable)
    (hcons : ConsistentKeys keys (honestLog θ).toSpongeDatabases) (message : Message)
    (b : FixedRegister RateBits CapacityBits Unit) :
    DetFrom (fixedKeysRuntime keys ()) b (signReads (B := B) θ message)
      (evalWithAnswerFn (keccakAt keys θ.2.1) (signComputation θ message)) b := by
  obtain ⟨leaf, hv, -, hd⟩ :=
    detValue_readEval keys θ.2.1 () b (keccakLog θ) (signComputation θ message)
      (consistentKeys_keccakLog_of_honestLog θ hcons)
  exact (hd.map _).congr hv

/-- **The verifier through the read ports at fixed keys** returns the verifier evaluated at the
keys' Keccak-256. -/
theorem detFrom_verifyReads (π : Equiv.Perm SpongeState) (publicKey : PublicKey)
    (message : Message) (signature : Signature) (b : FixedRegister RateBits CapacityBits Unit) :
    ∃ leaf, leaf.1.1 = evalWithAnswerFn (keccakAt keys π)
        (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) ∧
      DetFrom (fixedKeysRuntime keys ()) b
        (verifyReads π (B := B) (Memory := Unit) publicKey message signature) leaf b := by
  obtain ⟨leaf, hv, -, hd⟩ := detValue_readEval keys π () b
    (emptyHardwiredCells RateBits CapacityBits) _ (consistentKeys_empty keys)
  exact ⟨leaf, hv, hd⟩

end game


end leanSphincs.Quantum

end
