module

public import leanSphincs.Quantum.Lockstep
public import leanSphincs.Quantum.HardwiredRuntime

@[expose] public section

/-!
# Lifting key-table programs into the hardwired runtimes

Slice T4 of `quantum-security/qrpm-design.md`, §3.7. The lockstep simulation
(`Quantum/Lockstep.lean`) is a program over the key ports, single or in rounds. The hardwired
runtimes of `Quantum/HardwiredRuntime.lean` answer the key ports as the `.inl (.inl (.inl port))`
ports of `(hardwiredSpec Rate Capacity Memory).sum extra` (`extra`: further ports a scheme layer
may add). This file moves programs and their budgets between the two.

* **Read runtimes** (`isReadRuntime_spongeHardwired`): the key ports of the hardwired oracles
  read their tables off the register in the basis of the compression
  `compressHardwiredRegister`.
* **Lifting** (`hardwiredLens`, `hardwiredParallelLens`): a program over the key ports, single or
  in rounds, runs against a hardwired runtime as against its sponge part `spongePart extra R`
  (`run_mapLens_hardwiredLens`, `run_mapLens_hardwiredParallelLens`).
* **Programs with one path** (`IsOnePath`): their weights, then a continuation, are the
  continuation's from the path's leaf (`exists_totalWeight_bind_of_isOnePath`); the simulation
  and `lockstepRound` have one path.
* **Engine**: commandwise equal runs or weights of two substitutions, into the ports of `R` and
  of `R.parallel portOf`, give equal runs (`run_substitute_eq_parallel`) or weights
  (`totalWeight_substitute_bind_eq_parallel`).
* **Charges of `lockstepRound`** (`isChargeBound_lockstepRound`, `lockstepCharge_le_width`,
  `lockstepCharge_le_depth`): `2 · width` calls of each key port, in at most two rounds of
  `rateKey` and four of each capacity key.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker

universe u v

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum QuantumRuntime leanSphincs.Quantum leanSphincs.Quantum.Rounds

/-! ## The hardwired key oracles are read runtimes -/

section read

variable {Rate Capacity Memory : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity] [Fintype Memory]
  [DecidableEq Memory]

/-- The compression of every database cell is unitary. -/
theorem compressHardwiredRegister_mem_unitaryGroup :
    compressHardwiredRegister Rate Capacity Memory ∈
      unitaryGroup (HardwiredRegister Rate Capacity Memory) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_compressHardwiredRegister,
    compressHardwiredRegister_mul_self]

variable (Rate Capacity Memory) in
/-- The tables the hardwired key oracles read: the hardwired cells over the databases. -/
def hardwiredKeys (s : HardwiredRegister Rate Capacity Memory) : SpongeKeys Rate Capacity where
  capacityKeyIn block := (s.2.1.1 block).getD (s.1.1.lookup block)
  capacityKeyOut rateMid := (s.2.1.2.1 rateMid).getD (s.1.2.1.lookup rateMid)
  rateKey capacity := (s.2.1.2.2 capacity).getD (s.1.2.2.lookup capacity)

/-- **The hardwired key oracles read their tables** in the basis of the compression. -/
theorem isReadRuntime_spongeHardwired (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) :
    IsReadRuntime ((spongeHardwired Rate Capacity hardwired₀ memory₀).toRuntime :
        QuantumRuntime (spongeKeySpec Rate Capacity))
      (compressHardwiredRegister Rate Capacity Memory) (hardwiredKeys Rate Capacity Memory) := by
  intro port
  rw [(spongeHardwired Rate Capacity hardwired₀ memory₀).toRuntime_step_branch port (),
    conjTranspose_compressHardwiredRegister]
  cases port <;> rfl

end read

/-! ## The sponge part of a hardwired runtime -/

section part

variable {Rate Capacity Memory : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] (extra : QuantumOracleSpec.{0, 0})

variable (Rate Capacity Memory) in
/-- The key ports of the hardwired runtime with the further ports `extra`. -/
abbrev hardwiredSpongePort :
    SpongeKeyPort → ((hardwiredSpec Rate Capacity Memory).sum extra).Port :=
  fun port ↦ .inl (.inl (.inl port))

/-- **The sponge part** of a runtime of the hardwired ports and `extra`: its key ports on its
register. -/
def spongePart (R : QuantumRuntime ((hardwiredSpec Rate Capacity Memory).sum extra)) :
    QuantumRuntime (spongeKeySpec Rate Capacity) where
  D := R.D
  init := R.init
  step port := R.step (.inl (.inl (.inl port)))

variable (Rate Capacity Memory) in
/-- The key ports as the hardwired ports. -/
def hardwiredLens {L : LocalSig.{u, v}} :
    IPFunctor.Lens (QuantumComp.toIPFunctor L (spongeKeySpec Rate Capacity))
      (QuantumComp.toIPFunctor L ((hardwiredSpec Rate Capacity Memory).sum extra)) where
  toFunA _
    | .prim o => .prim o
    | .query port remainder split => .query (.inl (.inl (.inl port))) remainder split
  toFunB _ c := by cases c <;> exact id
  src_eq _ c _ := by cases c <;> rfl

variable (Rate Capacity Memory) in
/-- The key ports, single or in rounds, as the hardwired ports. -/
def hardwiredParallelLens {L : LocalSig.{u, v}} :
    IPFunctor.Lens (QuantumComp.toIPFunctor L (parallelSpec (spongeKeySpec Rate Capacity) id))
      (QuantumComp.toIPFunctor L (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra)
        (hardwiredSpongePort Rate Capacity Memory extra))) where
  toFunA _
    | .prim o => .prim o
    | .query (.inl port) remainder split =>
        .query (.inl (.inl (.inl (.inl port)))) remainder split
    | .query (.inr (.round width calls)) remainder split =>
        .query (.inr (.round width calls)) remainder split
  toFunB _ c := by
    rcases c with o | ⟨port | ⟨width, calls⟩, remainder, split⟩
    · exact id
    · exact id
    · exact id
  src_eq _ c _ := by
    rcases c with o | ⟨port | ⟨width, calls⟩, remainder, split⟩ <;> rfl

variable (R : QuantumRuntime ((hardwiredSpec Rate Capacity Memory).sum extra))
  {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type*} {A : QReg}

/-- A lifted program runs as against the sponge part. -/
theorem run_mapLens_hardwiredLens (z : QuantumComp L (spongeKeySpec Rate Capacity) W A) :
    R.run I (IFreeM.mapLens (hardwiredLens Rate Capacity Memory extra) z) =
      (spongePart extra R).run I z := by
  induction z using QuantumComp.inductionOn with
  | pure _ y => exact (R.run_pure I y).trans ((spongePart extra R).run_pure I y).symm
  | primBind _ o k ih => exact congrArg (((I o).frame R.D).bind) (funext ih)
  | queryBind _ port remainder split k ih =>
    exact congrArg (DSubInstrument.bind ((spongePart extra R).queryStep port remainder split))
      (funext ih)

/-- The rounds of the sponge part are the rounds of the key ports. -/
theorem roundStep_spongePart {width : ℕ} (calls : Fin width → SpongeKeyPort) :
    (spongePart extra R).roundStep calls =
      R.roundStep fun i ↦ hardwiredSpongePort Rate Capacity Memory extra (calls i) := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [roundStep_succ, roundStep_succ, ih]
    rfl

/-- A call with the step `s` on the register `D`, as `QuantumRuntime.queryStep`. -/
noncomputable def stepCall (D : QReg) {In Out : QReg} {Result : Type}
    (s : SubInstrument (In × D) (Out × D) Result) (remainder : QReg) {A : QReg}
    (split : A ≃ In × remainder) :
    SubInstrument (A × D) ((Out × remainder) × D) Result :=
  (SubInstrument.relabel (queryEquivIn split D)).bind fun _ ↦ (s.frame remainder).bind fun r ↦
    (SubInstrument.relabel (queryEquivOut Out D remainder)).bind fun _ ↦ SubInstrument.pure r

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem queryStep_eq_stepCall {spec : QuantumOracleSpec.{0, 0}} (R' : QuantumRuntime spec)
    (port : spec.Port) (remainder : QReg) {A : QReg} (split : A ≃ spec.In port × remainder) :
    R'.queryStep port remainder split = stepCall R'.D (R'.step port) remainder split :=
  rfl

/-- The step of a round of a parallel runtime. -/
theorem parallel_step_round {spec : QuantumOracleSpec.{0, 0}} {PortName : Type}
    (portOf : PortName → spec.Port) (R' : QuantumRuntime spec) {width : ℕ}
    (calls : Fin width → PortName) :
    (R'.parallel portOf).step (.inr (.round width calls)) =
      R'.roundStep fun i ↦ portOf (calls i) :=
  rfl

/-- The round calls of the sponge part are the round calls of the key ports. -/
theorem queryStep_parallel_spongePart_round {width : ℕ} (calls : Fin width → SpongeKeyPort)
    (remainder : QReg) {A : QReg}
    (split : A ≃ roundIn (spongeKeySpec Rate Capacity) calls × remainder) :
    ((spongePart extra R).parallel id).queryStep (.inr (.round width calls)) remainder split =
      (R.parallel (hardwiredSpongePort Rate Capacity Memory extra)).queryStep
        (.inr (.round width calls)) remainder split := by
  have h1 := parallel_step_round id (spongePart extra R) calls
  have h2 := roundStep_spongePart extra R (fun i ↦ id (calls i))
  have h3 := parallel_step_round (hardwiredSpongePort Rate Capacity Memory extra) R calls
  have h := h1.trans (h2.trans h3.symm)
  exact (queryStep_eq_stepCall ((spongePart extra R).parallel id) (.inr (.round width calls))
    remainder split).trans
    ((congrArg (fun s ↦ stepCall R.D s remainder split) h).trans
      (queryStep_eq_stepCall (R.parallel (hardwiredSpongePort Rate Capacity Memory extra))
        (.inr (.round width calls)) remainder split).symm)

/-- **A lifted parallel program runs as against the sponge part**, rounds included. -/
theorem run_mapLens_hardwiredParallelLens
    (y : QuantumComp L (parallelSpec (spongeKeySpec Rate Capacity) id) W A) :
    (R.parallel (hardwiredSpongePort Rate Capacity Memory extra)).run I
        (IFreeM.mapLens (hardwiredParallelLens Rate Capacity Memory extra) y) =
      ((spongePart extra R).parallel id).run I y := by
  induction y using QuantumComp.inductionOn with
  | pure _ y =>
    exact ((R.parallel _).run_pure I y).trans (((spongePart extra R).parallel id).run_pure I y).symm
  | primBind _ o k ih => exact congrArg (((I o).frame R.D).bind) (funext ih)
  | queryBind _ command remainder split k ih =>
    rcases command with port | ⟨width, calls⟩
    · exact congrArg (DSubInstrument.bind (((spongePart extra R).parallel id).queryStep
        (.inl port) remainder split)) (funext ih)
    · exact (congrArg (fun S ↦ DSubInstrument.bind S fun r ↦
        (R.parallel (hardwiredSpongePort Rate Capacity Memory extra)).run I
          (IFreeM.mapLens (hardwiredParallelLens Rate Capacity Memory extra) (k r)))
        (queryStep_parallel_spongePart_round extra R calls remainder split).symm).trans
        (congrArg (DSubInstrument.bind (((spongePart extra R).parallel id).queryStep
          (.inr (.round width calls)) remainder split)) (funext ih))

/-- `run_mapLens_hardwiredLens` for fixed final registers. -/
theorem run₂_mapLens_hardwiredLens {B : QReg} {α : Type}
    (z : QuantumComp₂ L (spongeKeySpec Rate Capacity) A B α) :
    R.run₂ I (IFreeM.mapLens (hardwiredLens Rate Capacity Memory extra) z) =
      (spongePart extra R).run₂ I z :=
  congrArg (fun P ↦ DSubInstrument.comap (QuantumComp₂.leafEquiv B α)
    (QuantumComp₂.leafEquiv B α).injective P) (run_mapLens_hardwiredLens extra R I z)

/-- `run_mapLens_hardwiredParallelLens` for fixed final registers. -/
theorem run₂_mapLens_hardwiredParallelLens {B : QReg} {α : Type}
    (y : QuantumComp₂ L (parallelSpec (spongeKeySpec Rate Capacity) id) A B α) :
    (R.parallel (hardwiredSpongePort Rate Capacity Memory extra)).run₂ I
        (IFreeM.mapLens (hardwiredParallelLens Rate Capacity Memory extra) y) =
      ((spongePart extra R).parallel id).run₂ I y :=
  congrArg (fun P ↦ DSubInstrument.comap (QuantumComp₂.leafEquiv B α)
    (QuantumComp₂.leafEquiv B α).injective P) (run_mapLens_hardwiredParallelLens extra R I y)

end part

/-! ## Programs with one path -/

section onePath

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{0, 0}} {ports : spec.Port → Prop}

/-- A command with one response; a call only at a port in `ports`. -/
def OnePathCommand (ports : spec.Port → Prop) {A : QReg} : QuantumComp.Cmd L spec A → Prop
  | .prim o => Nonempty (L.Outcome o) ∧ Subsingleton (L.Outcome o)
  | .query port _ _ => ports port ∧ Nonempty (spec.Result port) ∧ Subsingleton (spec.Result port)

open Classical in
/-- Charge `0` on the commands of `OnePathCommand ports`, `1` on the others. -/
noncomputable def onePathCharge (ports : spec.Port → Prop) (A : QReg)
    (c : QuantumComp.Cmd L spec A) : ℕ :=
  if OnePathCommand ports c then 0 else 1

/-- **A program with one path**, calling only the ports in `ports`. -/
def IsOnePath (ports : spec.Port → Prop) {W : QReg → Type} {A : QReg}
    (x : QuantumComp L spec W A) : Prop :=
  IFreeM.IsChargeBound x (onePathCharge ports) 0

theorem onePathCharge_eq_zero {A : QReg} {c : QuantumComp.Cmd L spec A}
    (h : OnePathCommand ports c) : onePathCharge ports A c = 0 := by
  unfold onePathCharge
  simp [h]

theorem onePathCommand_of_onePathCharge {A : QReg} {c : QuantumComp.Cmd L spec A}
    (h : onePathCharge ports A c ≤ 0) : OnePathCommand ports c := by
  unfold onePathCharge at h
  split_ifs at h with hc
  · exact hc
  · omega

variable {W Y : QReg → Type} {A : QReg}

theorem isOnePath_pure (x : W A) : IsOnePath ports (QuantumComp.pure x : QuantumComp L spec W A) :=
  trivial

theorem isOnePath_primBind (o : L.Op A)
    {k : (b : L.Outcome o) → QuantumComp L spec W (L.next o b)}
    (ho : Nonempty (L.Outcome o) ∧ Subsingleton (L.Outcome o))
    (hk : ∀ b, IsOnePath ports (k b)) : IsOnePath ports (QuantumComp.primBind o k) :=
  ⟨(onePathCharge_eq_zero (ports := ports) (c := .prim o) ho).le,
    fun b ↦ (hk b.down).mono (Nat.zero_le _)⟩

theorem isOnePath_queryBind (port : spec.Port) (remainder : QReg)
    (split : A ≃ spec.In port × remainder)
    {k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × remainder))}
    (hport : ports port ∧ Nonempty (spec.Result port) ∧ Subsingleton (spec.Result port))
    (hk : ∀ r, IsOnePath ports (k r)) :
    IsOnePath ports (QuantumComp.queryBind port remainder split k) :=
  ⟨(onePathCharge_eq_zero (ports := ports) (c := .query port remainder split) hport).le,
    fun r ↦ (hk r.down).mono (Nat.zero_le _)⟩

theorem IsOnePath.bind {x : QuantumComp L spec W A} {k : ∀ u, W u → QuantumComp L spec Y u}
    (hx : IsOnePath ports x) (hk : ∀ u y, IsOnePath ports (k u y)) :
    IsOnePath ports (x.bind k) :=
  IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0) hx hk

theorem IsOnePath.bind₂ {B C : QReg} {α β : Type} {x : QuantumComp₂ L spec A B α}
    {k : α → QuantumComp₂ L spec B C β} (hx : IsOnePath ports x)
    (hk : ∀ a, IsOnePath ports (k a)) : IsOnePath ports (x.bind k) :=
  FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) hx hk

theorem IsOnePath.map {B : QReg} {α β : Type} {x : QuantumComp₂ L spec A B α}
    (hx : IsOnePath ports x) (g : α → β) : IsOnePath ports (x.map g) :=
  isChargeBound_map hx g

/-- A charge bound holds for every smaller charge. -/
theorem isChargeBound_of_charge_le {P : IPFunctor.Endo QReg} {c c' : (A : QReg) → P.A A → ℕ}
    (hc : ∀ A a, c' A a ≤ c A a) {W : QReg → Type} {A : QReg} {x : IFreeM P W A} {n : ℕ}
    (h : IFreeM.IsChargeBound x c n) : IFreeM.IsChargeBound x c' n := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ _ => trivial
  | liftBind A a next ih =>
    exact ⟨(hc A a).trans h.1, fun b ↦ IFreeM.IsChargeBound.mono (ih b (h.2 b))
      (Nat.sub_le_sub_left (hc A a) n)⟩

/-- The one-path charges of two commands, when the first is one-path only if the second is. -/
theorem onePathCharge_le_of {L' : LocalSig.{u, v}} {spec' : QuantumOracleSpec.{0, 0}}
    {ports' : spec'.Port → Prop} {c : QuantumComp.Cmd L spec A} {c' : QuantumComp.Cmd L' spec' A}
    (h : OnePathCommand ports c → OnePathCommand ports' c') :
    onePathCharge ports' A c' ≤ onePathCharge ports A c := by
  unfold onePathCharge
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact Nat.zero_le 1
  · exact absurd (h h₂) h₁
  · exact le_rfl

theorem isOnePath_act {B : QReg} {α : Type} (p : SubInstrument A B α)
    (hα : Nonempty α ∧ Subsingleton α) :
    IsOnePath ports (QComp.act (spec := spec) p) :=
  isOnePath_primBind (L := LocalSig.instruments.{0}) _ hα fun _ ↦ isOnePath_pure _

theorem isOnePath_isometryGate {B : QReg} (f : A → B) (hf : Function.Injective f) :
    IsOnePath ports (isometryGate.{0} (spec := spec) f hf) :=
  isOnePath_primBind (L := LocalSig.instruments.{0}) _ ⟨⟨PUnit.unit⟩, inferInstance⟩
    fun _ ↦ isOnePath_pure _

theorem isOnePath_contractionGate {B : QReg} (f : B → A) (hf : Function.Injective f) :
    IsOnePath ports (contractionGate.{0} (spec := spec) f hf) :=
  isOnePath_primBind (L := LocalSig.instruments.{0}) _ ⟨⟨PUnit.unit⟩, inferInstance⟩
    fun _ ↦ isOnePath_pure _

/-- **The calls of a round, in order, form one path.** -/
theorem isOnePath_seqCalls : ∀ {width : ℕ} (calls : Fin width → spec.Port)
    (_hcalls : ∀ i, ports (calls i) ∧ Nonempty (spec.Result (calls i)) ∧
      Subsingleton (spec.Result (calls i)))
    (remainder : QReg) {A B : QReg} (split : A ≃ roundIn spec calls × remainder)
    (post : roundOut spec calls × remainder ≃ B),
    IsOnePath ports (seqCalls calls remainder split post)
  | 0, calls, _, remainder, _, _, split, post => by
    rw [seqCalls_zero]
    exact isOnePath_act _ ⟨⟨finZeroElim⟩, ⟨fun _ _ ↦ funext fun i ↦ i.elim0⟩⟩
  | width + 1, calls, hcalls, remainder, _, _, split, post => by
    rw [seqCalls_succ]
    exact isOnePath_queryBind (L := LocalSig.instruments.{0}) _ _ _ (hcalls 0) fun r ↦
      (isOnePath_seqCalls (fun i ↦ calls i.succ) (fun i ↦ hcalls i.succ) _ _ _).map _

variable (R : QuantumRuntime spec) (I : L.Interp)
  {weight : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞}

/-- **The weight of a program with one path, then a continuation**, for a weight vanishing on
the ports the path calls: the weight of the continuation from the path's leaf. -/
theorem exists_totalWeight_bind_of_isOnePath (hweight : ∀ port, ports port → ∀ σ, weight port σ = 0)
    (x : QuantumComp L spec W A) (hx : IsOnePath ports x) :
    ∃ leaf : Σ u, W u, ∀ {Y : QReg → Type} (k : ∀ u, W u → QuantumComp L spec Y u)
      (ρ : Matrix (A × R.D) (A × R.D) ℂ),
      R.totalWeight I weight (x.bind k) ρ =
        R.totalWeight I weight (k leaf.1 leaf.2) ((R.run I x).branch leaf ρ) := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    refine ⟨⟨_, y⟩, fun k ρ ↦ ?_⟩
    rw [QuantumComp.pure_bind, run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
  | primBind _ o k' ih =>
    obtain ⟨⟨b₀⟩, hs⟩ := onePathCommand_of_onePathCharge (ports := ports) (c := .prim o) hx.1
    have h2 : IFreeM.IsChargeBound (k' b₀) (onePathCharge (L := L) ports)
        (0 - onePathCharge ports _ (.prim o)) := hx.2 (ULift.up b₀)
    obtain ⟨leaf, hleaf⟩ := ih b₀ (h2.mono (Nat.sub_le 0 _))
    refine ⟨leaf, fun k ρ ↦ ?_⟩
    rw [QuantumComp.primBind_bind, totalWeight_primBind, run_primBind,
      DSubInstrument.branch_bind_apply, tsum_eq_single b₀ fun b hb ↦ absurd (hs.elim b b₀) hb,
      tsum_eq_single b₀ fun b hb ↦ absurd (hs.elim b b₀) hb, hleaf]
  | queryBind _ port remainder split k' ih =>
    obtain ⟨hport, ⟨r₀⟩, hs⟩ := onePathCommand_of_onePathCharge (ports := ports)
      (c := .query port remainder split) hx.1
    have h2 : IFreeM.IsChargeBound (k' r₀) (onePathCharge (L := L) ports)
        (0 - onePathCharge ports _ (.query port remainder split)) := hx.2 (ULift.up r₀)
    obtain ⟨leaf, hleaf⟩ := ih r₀ (h2.mono (Nat.sub_le 0 _))
    refine ⟨leaf, fun k ρ ↦ ?_⟩
    rw [QuantumComp.queryBind_bind, totalWeight_queryBind, hweight port hport, zero_add,
      run_queryBind, DSubInstrument.branch_bind_apply,
      tsum_eq_single r₀ fun r hr ↦ absurd (hs.elim r r₀) hr,
      tsum_eq_single r₀ fun r hr ↦ absurd (hs.elim r r₀) hr, hleaf]

end onePath

/-! ## Commandwise equal runs -/

section engine

variable {spec : QuantumOracleSpec.{0, 0}} {PortName : Type} (portOf : PortName → spec.Port)
  (R : QuantumRuntime spec) {P : IPFunctor.Endo QReg}
  (subst₁ : IPFunctor.CommandSubstitution P
    (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec))
  (subst₂ : IPFunctor.CommandSubstitution P
    (QuantumComp.toIPFunctor LocalSig.instruments.{0} (parallelSpec spec portOf)))

/-- **Commandwise equal runs give equal runs**: a substitution into the ports of `R` and one into
its parallel ports, whose commands run alike against `R` and `R.parallel portOf`. -/
theorem run_substitute_eq_parallel
    (h : ∀ A a, R.run .instruments (subst₁ A a) =
      (R.parallel portOf).run .instruments (subst₂ A a))
    {W : QReg → Type} {A : QReg} (y : IFreeM P W A) :
    R.run .instruments (y.substitute subst₁) =
      (R.parallel portOf).run .instruments (y.substitute subst₂) := by
  induction y using IFreeM.inductionOn with
  | pure _ x => exact (R.run_pure _ x).trans ((R.parallel portOf).run_pure _ x).symm
  | liftBind A a next ih =>
    rw [IFreeM.substitute_liftBind, IFreeM.substitute_liftBind]
    refine (R.run_bind _ (subst₁ A a) _).trans
      (Eq.trans ?_ ((R.parallel portOf).run_bind _ (subst₂ A a) _).symm)
    rw [h A a]
    refine congrArg _ (funext fun leaf ↦ ?_)
    obtain ⟨u, b, e⟩ := leaf
    subst e
    exact ih b

variable (weight : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)

/-- **Commandwise equal weights give equal weights**, for every continuation: the weights against
`R` and, on the single calls, against `R.parallel portOf`. -/
theorem totalWeight_substitute_bind_eq_parallel
    (h : ∀ A a {Y : QReg → Type}
      (k₁ : ∀ u, {b : P.B A a // P.src A a b = u} →
        QuantumComp LocalSig.instruments.{0} spec Y u)
      (k₂ : ∀ u, {b : P.B A a // P.src A a b = u} →
        QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) Y u),
      (∀ u b ρ, R.totalWeight .instruments weight (k₁ u b) ρ =
        (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight) (k₂ u b) ρ) →
      ∀ ρ, R.totalWeight .instruments weight ((subst₁ A a).bind k₁) ρ =
        (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight)
          ((subst₂ A a).bind k₂) ρ)
    {W Y : QReg → Type} {A : QReg} (y : IFreeM P W A)
    (k₁ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} spec Y u)
    (k₂ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) Y u)
    (hk : ∀ u x ρ, R.totalWeight .instruments weight (k₁ u x) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight) (k₂ u x) ρ)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments weight ((y.substitute subst₁).bind k₁) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight)
        ((y.substitute subst₂).bind k₂) ρ := by
  induction y using IFreeM.inductionOn with
  | pure _ x => exact hk _ x ρ
  | liftBind A a next ih =>
    refine (congrArg (fun z ↦ R.totalWeight .instruments weight z ρ)
      (IFreeM.bind_assoc (subst₁ A a) _ k₁)).trans (Eq.trans ?_ (congrArg
        (fun z ↦ (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight) z ρ)
        (IFreeM.bind_assoc (subst₂ A a) _ k₂)).symm)
    refine h A a _ _ (fun u b ρ' ↦ ?_) ρ
    obtain ⟨b, e⟩ := b
    subst e
    exact ih b ρ'

/-- A program over the ports of `R`, as a program over its parallel ports: the same weights, for
continuations of the same weights. -/
theorem totalWeight_bind_liftOrdinary_parallel {W Y : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} spec W A)
    (k₁ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} spec Y u)
    (k₂ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) Y u)
    (hk : ∀ u x ρ, R.totalWeight .instruments weight (k₁ u x) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight) (k₂ u x) ρ)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments weight (x.bind k₁) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight)
        ((x.liftOrdinary (t := roundSpec spec portOf)).bind k₂) ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => exact hk _ y ρ
  | primBind _ o k ih =>
    exact (R.totalWeight_primBind .instruments o _ ρ).trans ((tsum_congr fun b ↦ ih b _).trans
      ((R.parallel portOf).totalWeight_primBind .instruments (w := parallelWeight portOf weight)
        o _ ρ).symm)
  | queryBind _ port remainder split k ih =>
    exact (R.totalWeight_queryBind .instruments port remainder split _ ρ).trans
      ((congrArg (weight port (callInput split R.D ρ) + ·) (tsum_congr fun r ↦ ih r _)).trans
        ((R.parallel portOf).totalWeight_queryBind .instruments
          (w := parallelWeight portOf weight) (.inl port) remainder split _ ρ).symm)

/-- A program over the ports of `R` runs as a program over its parallel ports, before
continuations with the same runs. -/
theorem run_bind_liftOrdinary_parallel {W Y : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} spec W A)
    (k₁ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} spec Y u)
    (k₂ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) Y u)
    (hk : ∀ u x, R.run .instruments (k₁ u x) = (R.parallel portOf).run .instruments (k₂ u x)) :
    R.run .instruments (x.bind k₁) =
      (R.parallel portOf).run .instruments
        ((x.liftOrdinary (t := roundSpec spec portOf)).bind k₂) := by
  rw [QuantumRuntime.run_bind, QuantumRuntime.run_bind]
  exact congrArg₂ DSubInstrument.bind (R.run_liftOrdinary .instruments _ x).symm
    (funext fun leaf ↦ hk leaf.1 leaf.2)

/-- **Two one-valued fixed-register programs with the same branch**, each returning one leaf: the
same runs. -/
theorem run_bind_leaf_eq_parallel {A B : QReg} {α₁ α₂ : Type} [Unique α₁] [Unique α₂]
    {Y : QReg → Type} (g : ∀ u, B = u → Y u)
    (x₁ : QuantumComp₂ LocalSig.instruments.{0} spec A B α₁)
    (x₂ : QuantumComp₂ LocalSig.instruments.{0} (parallelSpec spec portOf) A B α₂)
    (h : (R.run₂ .instruments x₁).branch default =
      ((R.parallel portOf).run₂ .instruments x₂).branch default) :
    R.run .instruments (QuantumComp.bind x₁ fun u leaf ↦ QuantumComp.pure (g u leaf.1.symm)) =
      (R.parallel portOf).run .instruments
        (QuantumComp.bind x₂ fun u leaf ↦ QuantumComp.pure (g u leaf.1.symm)) := by
  refine (R.run_bind .instruments x₁ _).trans (Eq.trans ?_
    ((R.parallel portOf).run_bind .instruments x₂ _).symm)
  refine DSubInstrument.ext (funext fun q ↦ LinearMap.ext fun ρ ↦ ?_)
  refine (DSubInstrument.branch_bind_apply _ _ q ρ).trans (Eq.trans ?_
    (DSubInstrument.branch_bind_apply ((R.parallel portOf).run .instruments x₂)
      (fun leaf ↦ (R.parallel portOf).run .instruments
        (QuantumComp.pure (g leaf.1 leaf.2.1.symm))) q ρ).symm)
  rw [← (QuantumComp₂.leafEquiv B α₁).tsum_eq, ← (QuantumComp₂.leafEquiv B α₂).tsum_eq,
    tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique, run_pure, run_pure]
  exact congrArg (fun T ↦ (DSubInstrument.ret (fun leaf : Σ u, Y u ↦ leaf.1 × R.D)
    (⟨B, g B rfl⟩ : Σ u, Y u)).branch q (T ρ)) h

/-- Sequencing programs with the same runs, against `R` and `R.parallel portOf`. -/
theorem run_bind_eq_parallel {W Y : QReg → Type} {A : QReg}
    {x₁ : QuantumComp LocalSig.instruments.{0} spec W A}
    {x₂ : QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) W A}
    {k₁ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} spec Y u}
    {k₂ : ∀ u, W u → QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) Y u}
    (hx : R.run .instruments x₁ = (R.parallel portOf).run .instruments x₂)
    (hk : ∀ u y, R.run .instruments (k₁ u y) = (R.parallel portOf).run .instruments (k₂ u y)) :
    R.run .instruments (x₁.bind k₁) = (R.parallel portOf).run .instruments (x₂.bind k₂) := by
  rw [QuantumRuntime.run_bind, QuantumRuntime.run_bind, hx]
  exact congrArg _ (funext fun leaf ↦ hk leaf.1 leaf.2)

/-- **The weights of two one-path, one-valued programs with the same branch**, each returning one
leaf, then continuations of the same weights. -/
theorem totalWeight_bind_leaf_eq_parallel {ports₁ : spec.Port → Prop}
    {ports₂ : (parallelSpec spec portOf).Port → Prop}
    (hweight₁ : ∀ port, ports₁ port → ∀ σ, weight port σ = 0)
    (hweight₂ : ∀ port, ports₂ port → ∀ σ, parallelWeight portOf weight port σ = 0)
    {A B : QReg} {α₁ α₂ : Type} [Unique α₁] [Unique α₂] {Y Y' : QReg → Type}
    (g : ∀ u, B = u → Y u)
    (x₁ : QuantumComp₂ LocalSig.instruments.{0} spec A B α₁)
    (x₂ : QuantumComp₂ LocalSig.instruments.{0} (parallelSpec spec portOf) A B α₂)
    (hx₁ : IsOnePath ports₁ x₁) (hx₂ : IsOnePath ports₂ x₂)
    (h : (R.run₂ .instruments x₁).branch default =
      ((R.parallel portOf).run₂ .instruments x₂).branch default)
    (k₁ : ∀ u, Y u → QuantumComp LocalSig.instruments.{0} spec Y' u)
    (k₂ : ∀ u, Y u → QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) Y' u)
    (hk : ∀ u y ρ, R.totalWeight .instruments weight (k₁ u y) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight) (k₂ u y) ρ)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments weight
        ((QuantumComp.bind x₁ fun u leaf ↦ QuantumComp.pure (g u leaf.1.symm)).bind k₁) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight)
        ((QuantumComp.bind x₂ fun u leaf ↦ QuantumComp.pure (g u leaf.1.symm)).bind k₂) ρ := by
  obtain ⟨leaf₁, hleaf₁⟩ := exists_totalWeight_bind_of_isOnePath R .instruments hweight₁ x₁ hx₁
  obtain ⟨leaf₂, hleaf₂⟩ := exists_totalWeight_bind_of_isOnePath (R.parallel portOf) .instruments
    hweight₂ x₂ hx₂
  refine (congrArg (fun z ↦ R.totalWeight .instruments weight z ρ)
    (QuantumComp.bind_assoc x₁ _ k₁)).trans ((hleaf₁ _ ρ).trans (Eq.trans ?_
      ((hleaf₂ _ ρ).symm.trans
        (congrArg (fun z ↦ (R.parallel portOf).totalWeight .instruments
          (parallelWeight portOf weight) z ρ) (QuantumComp.bind_assoc x₂ _ k₂)).symm)))
  obtain ⟨u₁, e₁, a₁⟩ := leaf₁
  obtain ⟨u₂, e₂, a₂⟩ := leaf₂
  subst e₁ e₂
  obtain rfl := Subsingleton.elim a₁ default
  obtain rfl := Subsingleton.elim a₂ default
  exact (congrArg (R.totalWeight .instruments weight (k₁ _ (g _ rfl)))
    (LinearMap.congr_fun h ρ)).trans (hk _ _ _)

end engine

/-! ## The simulation and the lifted programs have one path -/

section spongeOnePath

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- A call of a key port has one result. -/
theorem onePathCommand_spongeKey (port : SpongeKeyPort) :
    (fun _ : SpongeKeyPort ↦ True) port ∧ Nonempty ((spongeKeySpec Rate Capacity).Result port) ∧
      Subsingleton ((spongeKeySpec Rate Capacity).Result port) :=
  ⟨trivial, ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩

variable (Spectator : QReg)

theorem isOnePath_stateGate (e : Equiv.Perm (Rate × Capacity)) :
    IsOnePath (fun _ ↦ True) (stateGate.{0} Spectator e) :=
  isOnePath_isometryGate _ _

theorem isOnePath_capacityKeyInCall :
    IsOnePath (fun _ ↦ True) (capacityKeyInCall.{0} (Rate := Rate) (Capacity := Capacity)
      Spectator) :=
  isOnePath_queryBind (L := LocalSig.instruments.{0}) _ _ _
    (onePathCommand_spongeKey .capacityKeyIn) fun _ ↦ isOnePath_pure _

theorem isOnePath_capacityKeyOutCall :
    IsOnePath (fun _ ↦ True) (capacityKeyOutCall.{0} (Rate := Rate) (Capacity := Capacity)
      Spectator) :=
  isOnePath_queryBind (L := LocalSig.instruments.{0}) _ _ _
    (onePathCommand_spongeKey .capacityKeyOut) fun _ ↦ isOnePath_pure _

theorem isOnePath_rateKeyCall :
    IsOnePath (fun _ ↦ True) (rateKeyCall.{0} (Rate := Rate) (Capacity := Capacity) Spectator) :=
  IsOnePath.bind₂ (isOnePath_queryBind (L := LocalSig.instruments.{0}) _ _ _
    (onePathCommand_spongeKey .rateKey) fun _ ↦ isOnePath_pure _)
    fun _ ↦ isOnePath_isometryGate _ _

variable [AddCommGroup Rate] [AddCommGroup Capacity]

theorem isOnePath_evalPortPermutation (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort) :
    IsOnePath (fun _ ↦ True) (evalPortPermutation.{0} Spectator π port) := by
  cases port
  · exact (isOnePath_capacityKeyInCall Spectator).bind₂ fun _ ↦
      (isOnePath_stateGate Spectator π).bind₂ fun _ ↦
        (isOnePath_capacityKeyOutCall Spectator).bind₂ fun _ ↦ isOnePath_rateKeyCall Spectator
  · exact ((isOnePath_stateGate Spectator _).bind₂ fun _ ↦
      (isOnePath_rateKeyCall Spectator).bind₂ fun _ ↦ isOnePath_stateGate Spectator _).bind₂
      fun _ ↦ ((isOnePath_stateGate Spectator _).bind₂ fun _ ↦
        (isOnePath_capacityKeyOutCall Spectator).bind₂ fun _ ↦
          isOnePath_stateGate Spectator _).bind₂ fun _ ↦
      (isOnePath_stateGate Spectator _).bind₂ fun _ ↦ (isOnePath_stateGate Spectator _).bind₂
        fun _ ↦ (isOnePath_capacityKeyInCall Spectator).bind₂ fun _ ↦
          isOnePath_stateGate Spectator _

theorem isOnePath_simulatedCallTree (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort)
    (remainder : QReg) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    IsOnePath (fun _ ↦ True) (simulatedCallTree.{0} π port remainder split) :=
  IsOnePath.bind (((isOnePath_isometryGate _ _).bind₂ fun _ ↦
    (isOnePath_evalPortPermutation _ π port).bind₂ fun _ ↦
      (isOnePath_isometryGate _ _).bind₂ fun _ ↦ isOnePath_evalPortPermutation _ π _).bind₂
    fun _ ↦ isOnePath_contractionGate _ _) fun _ _ ↦ isOnePath_pure _

/-- **The simulation of a program with one path has one path.** -/
theorem isOnePath_simulate {L : LocalSig.{u, 0}} (I : L.Interp) (π : Equiv.Perm (Rate × Capacity))
    {W : QReg → Type} {A : QReg} {x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A}
    (hx : IsOnePath (fun _ ↦ True) x) : IsOnePath (fun _ ↦ True) (simulate I π x) := by
  refine IFreeM.IsChargeBound.substitute (simulationSubstitution I π) (fun s a ↦ ?_) hx
  rcases a with o | ⟨port, remainder, split⟩
  · exact ⟨onePathCharge_le_of id, fun _ ↦ trivial⟩
  · exact IFreeM.IsChargeBound.mono (isOnePath_simulatedCallTree π port remainder split)
      (Nat.zero_le _)

variable {Memory : Type} (extra : QuantumOracleSpec.{0, 0})

variable (Rate Capacity Memory) in
/-- The key ports among the hardwired ports and `extra`. -/
def HardwiredSpongePorts (port : ((hardwiredSpec Rate Capacity Memory).sum extra).Port) : Prop :=
  ∃ keyPort, port = hardwiredSpongePort Rate Capacity Memory extra keyPort

variable (Rate Capacity Memory) in
/-- The single calls and the rounds of the key ports. -/
def HardwiredSpongeParallelPorts
    (command : (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra)
      (hardwiredSpongePort Rate Capacity Memory extra)).Port) : Prop :=
  (∃ keyPort, command = .inl (hardwiredSpongePort Rate Capacity Memory extra keyPort)) ∨
    ∃ width calls, command = .inr (.round width calls)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- **A lifted program with one path has one path**, calling only key ports. -/
theorem isOnePath_mapLens_hardwiredLens {L : LocalSig.{u, v}} {W : QReg → Type} {A : QReg}
    {z : QuantumComp L (spongeKeySpec Rate Capacity) W A} (hz : IsOnePath (fun _ ↦ True) z) :
    IsOnePath (HardwiredSpongePorts Rate Capacity Memory extra)
      (IFreeM.mapLens (hardwiredLens Rate Capacity Memory extra) z) :=
  IFreeM.IsChargeBound.mapLens
    (c := onePathCharge (HardwiredSpongePorts Rate Capacity Memory extra))
    (hardwiredLens Rate Capacity Memory extra)
    (isChargeBound_of_charge_le (fun _ a ↦ onePathCharge_le_of (by
      rcases a with o | ⟨port, remainder, split⟩
      · exact id
      · exact fun h ↦ ⟨⟨port, rfl⟩, h.2⟩)) hz)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- **A lifted parallel program with one path has one path**, calling only key ports, single or
in rounds. -/
theorem isOnePath_mapLens_hardwiredParallelLens {L : LocalSig.{u, v}} {W : QReg → Type} {A : QReg}
    {y : QuantumComp L (parallelSpec (spongeKeySpec Rate Capacity) id) W A}
    (hy : IsOnePath (fun _ ↦ True) y) :
    IsOnePath (HardwiredSpongeParallelPorts Rate Capacity Memory extra)
      (IFreeM.mapLens (hardwiredParallelLens Rate Capacity Memory extra) y) :=
  IFreeM.IsChargeBound.mapLens
    (c := onePathCharge (HardwiredSpongeParallelPorts Rate Capacity Memory extra))
    (hardwiredParallelLens Rate Capacity Memory extra)
    (isChargeBound_of_charge_le (fun _ a ↦ onePathCharge_le_of (by
      rcases a with o | ⟨port | ⟨width, calls⟩, remainder, split⟩
      · exact id
      · exact fun h ↦ ⟨.inl ⟨port, rfl⟩, h.2⟩
      · exact fun h ↦ ⟨.inr ⟨width, calls, rfl⟩, h.2⟩)) hy)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- A weight vanishing on the key ports vanishes on their single calls and rounds. -/
theorem parallelWeight_eq_zero_of_hardwiredSpongeParallelPorts {D : Type} [Fintype D]
    {weight : ∀ port, Matrix (((hardwiredSpec Rate Capacity Memory).sum extra).In port × D)
      (((hardwiredSpec Rate Capacity Memory).sum extra).In port × D) ℂ → ℝ≥0∞}
    (hweight : ∀ keyPort σ, weight (hardwiredSpongePort Rate Capacity Memory extra keyPort) σ = 0) :
    ∀ command, HardwiredSpongeParallelPorts Rate Capacity Memory extra command → ∀ σ,
      parallelWeight (hardwiredSpongePort Rate Capacity Memory extra) weight command σ = 0 := by
  rintro command (⟨keyPort, rfl⟩ | ⟨width, calls, rfl⟩) σ
  · exact hweight keyPort σ
  · rfl

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem eq_zero_of_hardwiredSpongePorts {D : Type} [Fintype D]
    {weight : ∀ port, Matrix (((hardwiredSpec Rate Capacity Memory).sum extra).In port × D)
      (((hardwiredSpec Rate Capacity Memory).sum extra).In port × D) ℂ → ℝ≥0∞}
    (hweight : ∀ keyPort σ, weight (hardwiredSpongePort Rate Capacity Memory extra keyPort) σ = 0) :
    ∀ port, HardwiredSpongePorts Rate Capacity Memory extra port → ∀ σ, weight port σ = 0 := by
  rintro port ⟨keyPort, rfl⟩ σ
  exact hweight keyPort σ

end spongeOnePath

/-! ## Lenses and sequencing -/

section lens

variable {L : LocalSig.{u, v}} {spec spec' : QuantumOracleSpec.{0, 0}}
  (lens : IPFunctor.Lens (QuantumComp.toIPFunctor L spec) (QuantumComp.toIPFunctor L spec'))

theorem mapLens_bindQ {W Y : QReg → Type} {A : QReg} (x : QuantumComp L spec W A)
    (k : ∀ u, W u → QuantumComp L spec Y u) :
    IFreeM.mapLens lens (x.bind k) =
      (IFreeM.mapLens lens x).bind fun u a ↦ IFreeM.mapLens lens (k u a) := by
  have h := IFreeM.substitute_bind lens.toSubstitution (x : IFreeM _ W A) k
  simp only [IFreeM.substitute_toSubstitution] at h
  exact h

theorem mapLens_bindQ₂ {A B C : QReg} {α β : Type} (x : QuantumComp₂ L spec A B α)
    (k : α → QuantumComp₂ L spec B C β) :
    IFreeM.mapLens lens (x.bind k) =
      QuantumComp₂.bind (IFreeM.mapLens lens x) fun a ↦ IFreeM.mapLens lens (k a) := by
  refine (mapLens_bindQ lens x _).trans ?_
  congr 1
  funext u leaf
  rcases leaf with ⟨rfl, a⟩
  rfl

theorem mapLens_map₂ {A B : QReg} {α β : Type} (x : QuantumComp₂ L spec A B α) (g : α → β) :
    IFreeM.mapLens lens (x.map g) = QuantumComp₂.map g (IFreeM.mapLens lens x) := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact (mapLens_bindQ₂ lens x _).trans (QuantumComp₂.map_eq_bind_pure g _).symm

end lens

/-! ## The lockstep round: one path, and its charges -/

section lockstepCharges

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {width : ℕ} {remainder : QReg}

theorem isOnePath_gateAll (g : Fin width → Equiv.Perm (SlotRegister Rate Capacity)) :
    IsOnePath (fun _ ↦ True) (gateAll (remainder := remainder) g) :=
  isOnePath_isometryGate _ _

theorem isOnePath_subRound (port : SpongeKeyPort)
    (stateEquiv : (Rate × Capacity) ≃ spongeKeyRegister Rate Capacity port)
    (slots : Fin width → Prop) [DecidablePred slots] :
    IsOnePath (fun _ ↦ True) (subRound (remainder := remainder) port stateEquiv slots) :=
  isOnePath_queryBind (L := LocalSig.instruments.{0}) _ _ _
    ⟨trivial, ⟨fun _ ↦ ()⟩, inferInstanceAs (Subsingleton (Fin _ → Unit))⟩
    fun _ ↦ isOnePath_isometryGate _ _

variable (charge : (lockstepSpec Rate Capacity).Port → ℕ)

/-- The charge of a round of `port` on the slots in `slots`. -/
def subRoundCharge (port : SpongeKeyPort) (slots : Fin width → Prop) [DecidablePred slots] : ℕ :=
  charge (.inr (.round (Fintype.card {i // slots i}) fun _ ↦ port))

/-- The charge of the lockstep round: its two rounds of `rateKey` on all slots, and its four
rounds of `capacityKeyIn` and four of `capacityKeyOut`, two on the forward and two on the
inverse slots each. -/
def lockstepCharge (directions : Fin width → PermutationPort) : ℕ :=
  2 * subRoundCharge charge .rateKey (fun _ : Fin width ↦ True) +
    2 * subRoundCharge charge .capacityKeyIn (fun i ↦ directions i = .forward) +
    2 * subRoundCharge charge .capacityKeyIn (fun i ↦ directions i = .inverse) +
    2 * subRoundCharge charge .capacityKeyOut (fun i ↦ directions i = .forward) +
    2 * subRoundCharge charge .capacityKeyOut (fun i ↦ directions i = .inverse)

theorem isChargeBound_gateAll (g : Fin width → Equiv.Perm (SlotRegister Rate Capacity)) :
    IFreeM.IsChargeBound (gateAll (remainder := remainder) g) (callCharge charge) 0 :=
  ⟨le_rfl, fun _ ↦ trivial⟩

theorem isChargeBound_subRound (port : SpongeKeyPort)
    (stateEquiv : (Rate × Capacity) ≃ spongeKeyRegister Rate Capacity port)
    (slots : Fin width → Prop) [DecidablePred slots] :
    IFreeM.IsChargeBound (subRound (remainder := remainder) port stateEquiv slots)
      (callCharge charge) (subRoundCharge charge port slots) :=
  ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem card_subtype_true [Fintype (Subtype fun _ : Fin width ↦ True)] :
    Fintype.card (Subtype fun _ : Fin width ↦ True) = width :=
  (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)).trans (Fintype.card_fin width)

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem card_forward_add_card_inverse (directions : Fin width → PermutationPort) :
    Fintype.card {i // directions i = .forward} + Fintype.card {i // directions i = .inverse} =
      width := by
  have h : Fintype.card {i // directions i = .inverse} =
      Fintype.card {i // ¬ directions i = .forward} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by cases directions i <;> simp)
  rw [h, Fintype.card_subtype_compl, Fintype.card_fin]
  have := Fintype.card_subtype_le (fun i : Fin width ↦ directions i = .forward)
  rw [Fintype.card_fin] at this
  omega

/-- **The width charges of the lockstep round**: `2 · width` calls of each key port. -/
theorem lockstepCharge_le_width {perCall : SpongeKeyPort → ℕ}
    (hcharge : ∀ count port, charge (.inr (.round count fun _ ↦ port)) ≤ count * perCall port)
    (directions : Fin width → PermutationPort) :
    lockstepCharge charge directions ≤
      (2 * perCall .rateKey + 2 * perCall .capacityKeyIn + 2 * perCall .capacityKeyOut) *
        width := by
  have hle : ∀ (slots : Fin width → Prop) [DecidablePred slots] port,
      subRoundCharge charge port slots ≤ Fintype.card {i // slots i} * perCall port :=
    fun _ _ port ↦ hcharge _ port
  have h1 := hle (fun _ ↦ True) .rateKey
  rw [card_subtype_true] at h1
  have h2 := hle (fun i ↦ directions i = .forward) .capacityKeyIn
  have h3 := hle (fun i ↦ directions i = .inverse) .capacityKeyIn
  have h4 := hle (fun i ↦ directions i = .forward) .capacityKeyOut
  have h5 := hle (fun i ↦ directions i = .inverse) .capacityKeyOut
  have hFI := card_forward_add_card_inverse directions
  generalize Fintype.card {i // directions i = .forward} = a at h2 h4 hFI
  generalize Fintype.card {i // directions i = .inverse} = b at h3 h5 hFI
  have e : (2 * perCall .rateKey + 2 * perCall .capacityKeyIn + 2 * perCall .capacityKeyOut) *
      width = 2 * (width * perCall .rateKey) + 2 * (a * perCall .capacityKeyIn) +
      2 * (b * perCall .capacityKeyIn) + 2 * (a * perCall .capacityKeyOut) +
      2 * (b * perCall .capacityKeyOut) := by
    rw [← hFI]
    ring
  unfold lockstepCharge
  omega

/-- **The depth charges of the lockstep round**: at most two rounds of `rateKey` and four of
each capacity key, none when the round is empty. -/
theorem lockstepCharge_le_depth {perCall : SpongeKeyPort → ℕ}
    (hcharge : ∀ count port,
      charge (.inr (.round count fun _ ↦ port)) ≤ min 1 count * perCall port)
    (directions : Fin width → PermutationPort) :
    lockstepCharge charge directions ≤
      (2 * perCall .rateKey + 4 * perCall .capacityKeyIn + 4 * perCall .capacityKeyOut) *
        min 1 width := by
  have hle : ∀ (slots : Fin width → Prop) [DecidablePred slots] port,
      subRoundCharge charge port slots ≤ min 1 width * perCall port :=
    fun slots _ port ↦ (hcharge _ port).trans (Nat.mul_le_mul_right _ (min_le_min_left 1
      ((Fintype.card_subtype_le slots).trans (Fintype.card_fin width).le)))
  have h1 := hle (fun _ ↦ True) .rateKey
  have h2 := hle (fun i ↦ directions i = .forward) .capacityKeyIn
  have h3 := hle (fun i ↦ directions i = .inverse) .capacityKeyIn
  have h4 := hle (fun i ↦ directions i = .forward) .capacityKeyOut
  have h5 := hle (fun i ↦ directions i = .inverse) .capacityKeyOut
  unfold lockstepCharge
  calc _ ≤ 2 * (min 1 width * perCall .rateKey) + 2 * (min 1 width * perCall .capacityKeyIn) +
        2 * (min 1 width * perCall .capacityKeyIn) +
        2 * (min 1 width * perCall .capacityKeyOut) +
        2 * (min 1 width * perCall .capacityKeyOut) := by omega
    _ = (2 * perCall .rateKey + 4 * perCall .capacityKeyIn + 4 * perCall .capacityKeyOut) *
        min 1 width := by ring

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- **The lockstep round has one path.** -/
theorem isOnePath_lockstepRound (π : Equiv.Perm (Rate × Capacity))
    (directions : Fin width → PermutationPort) {A B : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder)
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B) :
    IsOnePath (fun _ ↦ True) (lockstepRound directions π split post) := by
  unfold lockstepRound
  refine IsOnePath.bind₂ ?_ fun _ ↦ isOnePath_contractionGate _ _
  refine (isOnePath_isometryGate _ _).bind₂ fun _ ↦ (isOnePath_subRound _ _ _).bind₂ fun _ ↦
    (isOnePath_gateAll _).bind₂ fun _ ↦ (isOnePath_subRound _ _ _).bind₂ fun _ ↦
    (isOnePath_subRound _ _ _).bind₂ fun _ ↦ (isOnePath_gateAll _).bind₂ fun _ ↦
    (isOnePath_subRound _ _ _).bind₂ fun _ ↦ (isOnePath_gateAll _).bind₂ fun _ ↦
    (isOnePath_subRound _ _ _).bind₂ fun _ ↦ (isOnePath_gateAll _).bind₂ fun _ ↦
    (isOnePath_subRound _ _ _).bind₂ fun _ ↦ (isOnePath_gateAll _).bind₂ fun _ ↦
    (isOnePath_subRound _ _ _).bind₂ fun _ ↦ (isOnePath_subRound _ _ _).bind₂ fun _ ↦
    (isOnePath_gateAll _).bind₂ fun _ ↦ (isOnePath_subRound _ _ _).bind₂ fun _ ↦
    (isOnePath_gateAll _).bind₂ fun _ ↦ (isOnePath_subRound _ _ _).bind₂ fun _ ↦
      isOnePath_gateAll _

/-- **The charges of the lockstep round.** -/
theorem isChargeBound_lockstepRound (π : Equiv.Perm (Rate × Capacity))
    (directions : Fin width → PermutationPort) {A B : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder)
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B) :
    IFreeM.IsChargeBound (lockstepRound directions π split post) (callCharge charge)
      (lockstepCharge charge directions) := by
  unfold lockstepRound
  have h0 : ∀ {A' B' : QReg} (f : A' → B') (hf : Function.Injective f),
      IFreeM.IsChargeBound (isometryGate.{0} (spec := lockstepSpec Rate Capacity) f hf)
        (callCharge charge) 0 :=
    fun _ _ ↦ ⟨le_rfl, fun _ ↦ trivial⟩
  have h0' : ∀ {A' B' : QReg} (f : B' → A') (hf : Function.Injective f),
      IFreeM.IsChargeBound (contractionGate.{0} (spec := lockstepSpec Rate Capacity) f hf)
        (callCharge charge) 0 :=
    fun _ _ ↦ ⟨le_rfl, fun _ ↦ trivial⟩
  refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₁ := ?n) (n₂ := 0) ?hx
    fun _ ↦ h0' _ _) ?hle
  case hx =>
    exact FreeM₂.isChargeBound_bind (h0 _ _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyIn (Equiv.refl _)
        (fun i ↦ directions i = .forward)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyOut (Equiv.refl _)
        (fun i ↦ directions i = .forward)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .rateKey
        (Equiv.prodComm Rate Capacity) (fun _ ↦ True)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyOut (Equiv.refl _)
        (fun i ↦ directions i = .inverse)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyIn (Equiv.refl _)
        (fun i ↦ directions i = .inverse)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyIn (Equiv.refl _)
        (fun i ↦ directions i = .inverse)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyOut (Equiv.refl _)
        (fun i ↦ directions i = .inverse)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .rateKey
        (Equiv.prodComm Rate Capacity) (fun _ ↦ True)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyOut (Equiv.refl _)
        (fun i ↦ directions i = .forward)) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_gateAll charge _) fun _ ↦
      FreeM₂.isChargeBound_bind (isChargeBound_subRound charge .capacityKeyIn (Equiv.refl _)
        (fun i ↦ directions i = .forward)) fun _ ↦
      isChargeBound_gateAll charge _
  case hle =>
    unfold lockstepCharge
    omega

end lockstepCharges

/-! ## Charges along lenses and minima -/

section charges

variable {Rate Capacity Memory : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] (extra : QuantumOracleSpec.{0, 0})

variable (Rate Capacity Memory) in
/-- The ports of the key lockstep as the hardwired ports with rounds. -/
def hardwiredParallelPort : (parallelSpec (spongeKeySpec Rate Capacity) id).Port →
    (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra)
      (hardwiredSpongePort Rate Capacity Memory extra)).Port
  | .inl port => .inl (hardwiredSpongePort Rate Capacity Memory extra port)
  | .inr round => .inr round

/-- **Charges of a lifted parallel program**: the charges of its ports. -/
theorem isChargeBound_mapLens_hardwiredParallelLens {L : LocalSig.{u, v}} {W : QReg → Type}
    {A : QReg}
    (charge : (parallelSpec ((hardwiredSpec Rate Capacity Memory).sum extra)
      (hardwiredSpongePort Rate Capacity Memory extra)).Port → ℕ)
    {y : QuantumComp L (parallelSpec (spongeKeySpec Rate Capacity) id) W A} {n : ℕ}
    (hy : IFreeM.IsChargeBound y
      (callCharge fun command ↦ charge (hardwiredParallelPort Rate Capacity Memory extra command))
      n) :
    IFreeM.IsChargeBound (IFreeM.mapLens (hardwiredParallelLens Rate Capacity Memory extra) y)
      (callCharge charge) n :=
  IFreeM.IsChargeBound.mapLens (c := callCharge charge)
    (hardwiredParallelLens Rate Capacity Memory extra)
    (isChargeBound_of_charge_le (fun _ a ↦ by
      rcases a with o | ⟨port | ⟨width, calls⟩, remainder, split⟩ <;> exact le_rfl) hy)

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
/-- **Two budgets give their minimum** for a charge below both charges. -/
theorem isChargeBound_min_of_le {P : IPFunctor.Endo QReg} {c c₁ c₂ : (A : QReg) → P.A A → ℕ}
    (hc : ∀ A a, c A a ≤ c₁ A a ∧ c A a ≤ c₂ A a) {Y : QReg → Type} {A : QReg}
    {x : IFreeM P Y A} {n₁ n₂ : ℕ} (h₁ : IFreeM.IsChargeBound x c₁ n₁)
    (h₂ : IFreeM.IsChargeBound x c₂ n₂) : IFreeM.IsChargeBound x c (min n₁ n₂) := by
  induction x using IFreeM.inductionOn generalizing n₁ n₂ with
  | pure _ _ => trivial
  | liftBind A a next ih =>
    obtain ⟨hc₁, hc₂⟩ := hc A a
    have e₁ := h₁.1
    have e₂ := h₂.1
    refine ⟨le_min (hc₁.trans e₁) (hc₂.trans e₂), fun b ↦ ?_⟩
    refine IFreeM.IsChargeBound.mono (ih b (h₁.2 b) (h₂.2 b)) ?_
    change min (n₁ - c₁ A a) (n₂ - c₂ A a) ≤ min n₁ n₂ - c A a
    omega

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
/-- A budget of `0` for a charge holds for every charge vanishing where it vanishes. -/
theorem isChargeBound_zero_of {P : IPFunctor.Endo QReg} {c c' : (A : QReg) → P.A A → ℕ}
    (hc : ∀ A a, c A a = 0 → c' A a = 0) {Y : QReg → Type} {A : QReg} {x : IFreeM P Y A}
    (h : IFreeM.IsChargeBound x c 0) : IFreeM.IsChargeBound x c' 0 := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => trivial
  | liftBind A a next ih =>
    have h0 : c A a = 0 := Nat.le_zero.mp h.1
    refine ⟨(hc A a h0).le, fun b ↦ ?_⟩
    have h2 : IFreeM.IsChargeBound (next b) c (0 - c A a) := h.2 b
    exact IFreeM.IsChargeBound.mono (ih b (h2.mono (Nat.zero_sub _).le)) (Nat.zero_le _)

end charges

/-! ## The engine for fixed final registers -/

section engine₂

variable {spec : QuantumOracleSpec.{0, 0}} {PortName : Type} (portOf : PortName → spec.Port)
  (R : QuantumRuntime spec) {A B C : QReg} {α β : Type}

theorem run_bind₂_eq_parallel {x₁ : QComp spec A B α} {x₂ : QComp (parallelSpec spec portOf) A B α}
    {k₁ : α → QComp spec B C β} {k₂ : α → QComp (parallelSpec spec portOf) B C β}
    (hx : R.run .instruments x₁ = (R.parallel portOf).run .instruments x₂)
    (hk : ∀ a, R.run .instruments (k₁ a) = (R.parallel portOf).run .instruments (k₂ a)) :
    R.run .instruments (x₁.bind k₁) = (R.parallel portOf).run .instruments (x₂.bind k₂) :=
  run_bind_eq_parallel portOf R hx fun u leaf ↦ by
    rcases leaf with ⟨rfl, a⟩
    exact hk a

theorem run_bind₂_liftOrdinary_parallel (x : QComp spec A B α) {k₁ : α → QComp spec B C β}
    {k₂ : α → QComp (parallelSpec spec portOf) B C β}
    (hk : ∀ a, R.run .instruments (k₁ a) = (R.parallel portOf).run .instruments (k₂ a)) :
    R.run .instruments (x.bind k₁) = (R.parallel portOf).run .instruments
      (QuantumComp₂.bind (QuantumComp.liftOrdinary (t := roundSpec spec portOf) x) k₂) :=
  run_bind_liftOrdinary_parallel portOf R x _ _ fun u leaf ↦ by
    rcases leaf with ⟨rfl, a⟩
    exact hk a

variable (weight : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)

theorem totalWeight_bind₂_liftOrdinary_parallel (x : QComp spec A B α)
    {k₁ : α → QComp spec B C β} {k₂ : α → QComp (parallelSpec spec portOf) B C β}
    (hk : ∀ a ρ, R.totalWeight .instruments weight (k₁ a) ρ =
      (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight) (k₂ a) ρ)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments weight (x.bind k₁) ρ = (R.parallel portOf).totalWeight .instruments
      (parallelWeight portOf weight)
      (QuantumComp₂.bind (QuantumComp.liftOrdinary (t := roundSpec spec portOf) x) k₂) ρ :=
  totalWeight_bind_liftOrdinary_parallel portOf R weight x _ _ (fun u leaf ρ' ↦ by
    rcases leaf with ⟨rfl, a⟩
    exact hk a ρ') ρ

/-- A program over the ports of `R`, as a program over its parallel ports: the same weights. -/
theorem totalWeight_liftOrdinary_parallel {W : QReg → Type}
    (x : QuantumComp LocalSig.instruments.{0} spec W A) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    (R.parallel portOf).totalWeight .instruments (parallelWeight portOf weight)
      (QuantumComp.liftOrdinary (t := roundSpec spec portOf) x) ρ =
        R.totalWeight .instruments weight x ρ :=
  R.totalWeight_liftOrdinary .instruments _ weight _ (fun _ _ ↦ rfl) x ρ

/-- Equal runs against `R` and `R.parallel portOf` observe the same distributions. -/
theorem evalDistMap_parallel_eq {W : QReg → Type}
    {x : QuantumComp LocalSig.instruments.{0} spec W A}
    {y : QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) W A}
    (h : R.run .instruments x = (R.parallel portOf).run .instruments y) {γ : Type*}
    [MeasurableSpace γ] (ρ : SubState A) (f : (Σ u, W u) → γ) :
    R.evalDistMap .instruments x ρ f = (R.parallel portOf).evalDistMap .instruments y ρ f := by
  unfold QuantumRuntime.evalDistMap QuantumRuntime.jointPost
  rw [h]
  rfl

/-- Equal runs against `R` and `R.parallel portOf` have the same event weights. -/
theorem eventWeight_parallel_eq {W : QReg → Type}
    {x : QuantumComp LocalSig.instruments.{0} spec W A}
    {y : QuantumComp LocalSig.instruments.{0} (parallelSpec spec portOf) W A}
    (h : R.run .instruments x = (R.parallel portOf).run .instruments y) (P : Matrix R.D R.D ℂ)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.eventWeight .instruments P x ρ = (R.parallel portOf).eventWeight .instruments P y ρ := by
  unfold QuantumRuntime.eventWeight
  rw [h]
  rfl

end engine₂

end leanSphincs.Quantum.Parallel

end
