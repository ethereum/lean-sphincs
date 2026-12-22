module

public import Proof.Quantum.Parallel.Graded

@[expose] public section

/-!
# Mixed sublayers of the parallel sponge simulation

A synchronized sublayer of the parallel QRPM simulation queries the three sponge functions at
once: lane `j` calls port `b j`, with the vector `b : Fin P → SpongePort` mixing `h`, `k` and `k'`
freely. Its register is the tuple of addresses and the tuple of responses with dependent factors
(`Lane`). The grouped signature `mixSpec` adds this one quantum port (`layerSpec`, result `Unit`)
to runtime 2 with record ports; the old ports are kept unchanged.

* **Grouped runtimes** (`mixR`, `mix1R`): `runtimeR` and `runtime1R`, extended by the layer port.
  Every lane reads the **same** decompressed databases: the layer operator is the port of the
  vector read `layerRead read b` (`hwPort`), with the hardwired read `read2` in runtime 2 and the
  view over `L` (`read1`) in runtime 1.
* **Classes** (`mixCls`): each old port keeps its class of runtime 2; the layer port is quantum.
* **Lane masses** (`hidAt`, `laneSet`, `laneMass`, `mixLaneMass`): lane `j` of a sublayer has its
  address in the hidden set of its own port `b j`, at a cell that is not hardwired.
-/

open Matrix
open scoped Kronecker ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

/-! ## Addresses and responses of the sponge ports -/

variable (X Z : Type)

/-- The address type of a sponge port. -/
def Addr : SpongePort → Type
  | .h => Z
  | .k => X
  | .k' => X

/-- The response type of a sponge port. -/
def Resp : SpongePort → Type
  | .h => X
  | .k => Z
  | .k' => Z

variable {X Z}

section inst

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

instance instFintypeAddr : (i : SpongePort) → Fintype (Addr X Z i)
  | .h => inferInstanceAs (Fintype Z)
  | .k => inferInstanceAs (Fintype X)
  | .k' => inferInstanceAs (Fintype X)

instance instDecidableEqAddr : (i : SpongePort) → DecidableEq (Addr X Z i)
  | .h => inferInstanceAs (DecidableEq Z)
  | .k => inferInstanceAs (DecidableEq X)
  | .k' => inferInstanceAs (DecidableEq X)

instance instFintypeResp : (i : SpongePort) → Fintype (Resp X Z i)
  | .h => inferInstanceAs (Fintype X)
  | .k => inferInstanceAs (Fintype Z)
  | .k' => inferInstanceAs (Fintype Z)

instance instDecidableEqResp : (i : SpongePort) → DecidableEq (Resp X Z i)
  | .h => inferInstanceAs (DecidableEq X)
  | .k => inferInstanceAs (DecidableEq Z)
  | .k' => inferInstanceAs (DecidableEq Z)

end inst

instance instAddCommGroupResp [AddCommGroup X] [AddCommGroup Z] :
    (i : SpongePort) → AddCommGroup (Resp X Z i)
  | .h => inferInstanceAs (AddCommGroup X)
  | .k => inferInstanceAs (AddCommGroup Z)
  | .k' => inferInstanceAs (AddCommGroup Z)

variable (X Z) in
/-- The register of a sublayer with ports `b`: the address tuple and the response tuple. -/
abbrev Lane {P : ℕ} (b : Fin P → SpongePort) : Type :=
  ((j : Fin P) → Addr X Z (b j)) × ((j : Fin P) → Resp X Z (b j))

/-! ## Reads -/

section reads

/-- The vector read of a sublayer: lane `j` reads port `b j` at its own address. -/
def layerRead {T : Type} (read : (i : SpongePort) → T → Addr X Z i → Resp X Z i) {P : ℕ}
    (b : Fin P → SpongePort) : T → ((j : Fin P) → Addr X Z (b j)) → (j : Fin P) → Resp X Z (b j) :=
  fun t a j ↦ read (b j) t (a j)

variable [AddCommGroup X] [AddCommGroup Z] {M : Type}

/-- The read of runtime 2 at a sponge port: the hardwired value, else the database. -/
def read2 : (i : SpongePort) → HwReg X Z M → Addr X Z i → Resp X Z i
  | .h => fun s z ↦ (s.2.1.1 z).getD (s.1.1.lookup z)
  | .k => fun s x ↦ (s.2.1.2.1 x).getD (s.1.2.1.lookup x)
  | .k' => fun s x ↦ (s.2.1.2.2 x).getD (s.1.2.2.lookup x)

/-- The read of runtime 1 at a sponge port: the view over `L`, else the database. -/
def read1 (L : Hw X Z) : (i : SpongePort) → HwReg X Z M → Addr X Z i → Resp X Z i
  | .h => fun s z ↦ ((hwView s.2.1 L).1 z).getD (s.1.1.lookup z)
  | .k => fun s x ↦ ((hwView s.2.1 L).2.1 x).getD (s.1.2.1.lookup x)
  | .k' => fun s x ↦ ((hwView s.2.1 L).2.2 x).getD (s.1.2.2.lookup x)

end reads

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-! ## The grouped signature -/

variable (X Z) in
/-- **The sublayer port**: one simultaneous call of `P` sponge lanes with ports `b`. -/
@[reducible]
def layerSpec (P : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Fin P → SpongePort
  In b := QReg.of (Lane X Z b)
  Out b := QReg.of (Lane X Z b)
  Result _ := Unit

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

variable (X Z S M') in
/-- **The grouped signature**: runtime 2's ports with record ports, then the sublayer port. -/
@[reducible]
def mixSpec (P : ℕ) : QuantumOracleSpec.{0, 0} :=
  (recHwSpec X Z S M').sum (layerSpec X Z P)

variable [AddCommGroup X] [AddCommGroup Z]

section kraus

variable {M : Type} [Fintype M] [DecidableEq M]

variable (X Z M) in
/-- The sublayer operator of runtime 2. -/
noncomputable def layerKraus2 (P : ℕ) : ∀ b : (layerSpec X Z P).Port, (layerSpec X Z P).Result b →
    Matrix ((layerSpec X Z P).Out b × QReg.of (HwReg X Z M))
      ((layerSpec X Z P).In b × QReg.of (HwReg X Z M)) ℂ :=
  fun b _ ↦ hwPort (layerRead (read2 (X := X) (Z := Z) (M := M)) b)

variable (X Z M) in
/-- The sublayer operator of runtime 1. -/
noncomputable def layerKraus1 (L : Hw X Z) (P : ℕ) :
    ∀ b : (layerSpec X Z P).Port, (layerSpec X Z P).Result b →
      Matrix ((layerSpec X Z P).Out b × QReg.of (HwReg X Z M))
        ((layerSpec X Z P).In b × QReg.of (HwReg X Z M)) ℂ :=
  fun b _ ↦ hwPort (layerRead (read1 (X := X) (Z := Z) (M := M) L) b)

variable (X Z M) in
/-- The sublayer step of runtime 2. -/
noncomputable def layerStep2 (P : ℕ) : ∀ b : (layerSpec X Z P).Port,
    SubInstrument ((layerSpec X Z P).In b × QReg.of (HwReg X Z M))
      ((layerSpec X Z P).Out b × QReg.of (HwReg X Z M)) ((layerSpec X Z P).Result b) :=
  fun b ↦ unitaryStep (hwPort_mem_unitaryGroup (layerRead (read2 (X := X) (Z := Z) (M := M)) b))

variable (X Z M) in
/-- The sublayer step of runtime 1. -/
noncomputable def layerStep1 (L : Hw X Z) (P : ℕ) : ∀ b : (layerSpec X Z P).Port,
    SubInstrument ((layerSpec X Z P).In b × QReg.of (HwReg X Z M))
      ((layerSpec X Z P).Out b × QReg.of (HwReg X Z M)) ((layerSpec X Z P).Result b) :=
  fun b ↦ unitaryStep
    (hwPort_mem_unitaryGroup (layerRead (read1 (X := X) (Z := Z) (M := M) L) b))

end kraus

section runtimes

variable [Nonempty X] [Nonempty Z]

variable (X Z) in
/-- **The grouped runtime 2**: `runtimeR` with the sublayer port. -/
@[reducible]
noncomputable def mixR (P : ℕ) (m₀ : Finset S × M') : QuantumRuntime (mixSpec X Z S M' P) :=
  (runtimeR (X := X) (Z := Z) m₀).extend (t := layerSpec X Z P)
    (layerStep2 X Z (Finset S × M') P)

variable (X Z) in
/-- **The grouped runtime 1**: `runtime1R` with the sublayer port of the view over `L`. -/
@[reducible]
noncomputable def mix1R (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M') :
    QuantumRuntime (mixSpec X Z S M' P) :=
  (runtime1R X Z L m₀).extend (t := layerSpec X Z P) (layerStep1 X Z (Finset S × M') L P)

end runtimes

/-! ## The labels -/

variable (X Z S M') in
/-- The classical ports of the grouped runtime: those of `extCls`; the sublayer is quantum. -/
def mixCls (P : ℕ) : (mixSpec X Z S M' P).Port → Bool
  | .inl i => extCls X Z (Finset S × M') (recSpec S M') i
  | .inr _ => false

/-- The read mass, extended by `0` on the sublayer. -/
noncomputable def mixReadMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (t := layerSpec X Z P) (D := QReg.of (HwReg X Z (Finset S × M')))
    (readMass (S := S) (M' := M') Hh Hk Hk') fun _ _ ↦ 0

/-! ## Lane masses -/

section lanes

variable {M : Type} [Fintype M] [DecidableEq M]

/-- An address of port `i` is in the hidden set of that port at a cell not hardwired in `W`. -/
def hidAt (Hh : Set Z) (Hk Hk' : Set X) : (i : SpongePort) → Addr X Z i → Hw X Z → Prop
  | .h => fun z W ↦ z ∈ Hh ∧ W.1 z = none
  | .k => fun x W ↦ x ∈ Hk ∧ W.2.1 x = none
  | .k' => fun x W ↦ x ∈ Hk' ∧ W.2.2 x = none

/-- Lane `j` of a sublayer queries a hidden cell of its port that is not hardwired. -/
def laneSet (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) (j : Fin P) :
    Set (Lane X Z b × HwReg X Z M) :=
  {p | hidAt Hh Hk Hk' (b j) (p.1.1 j) p.2.2.1}

/-- Some lane of a sublayer queries a hidden cell of its port that is not hardwired. -/
def layerSet (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) :
    Set (Lane X Z b × HwReg X Z M) :=
  {p | ∃ j, hidAt Hh Hk Hk' (b j) (p.1.1 j) p.2.2.1}

/-- The mass of the inputs of a sublayer with lane `j` at a hidden cell not hardwired. -/
noncomputable def laneMass (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (j : Fin P) (σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  diagMass (laneSet Hh Hk Hk' b j) σ

/-- The mass of the inputs of a sublayer with some lane at a hidden cell not hardwired. -/
noncomputable def layerMass (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  diagMass (layerSet Hh Hk Hk' b) σ

end lanes

variable (S M') in
/-- **The lane masses of the quantum calls**: the hidden mass at the scalar sponge ports, the sum
of the lane masses at a sublayer, `0` at the classical ports. -/
noncomputable def mixLaneMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := layerSpec X Z P)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun b σ ↦ ∑ j, laneMass Hh Hk Hk' b j σ

variable (X Z S M') in
/-- The clock of the grouped program: one unit per scalar sponge call and per sublayer, nothing for
the classical and record ports. -/
def mixClock (P : ℕ) (i : (mixSpec X Z S M' P).Port) : ℕ :=
  if mixCls X Z S M' P i then 0 else 1

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
