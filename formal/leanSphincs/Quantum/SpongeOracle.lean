module

public import leanSphincs.Quantum.Decomposition

@[expose] public section

/-!
# The three key tables of the sponge decomposition as quantum oracles

Slice T2 of `quantum-security/qrpm-design.md` (§3.2, §3.3). After the decomposition of
`Quantum/Decomposition.lean`, the permutation the adversary calls is
`spongePerm keys π = rateRound rateKey ∘ capacityRound capacityKeyOut ∘ π ∘ capacityRound
capacityKeyIn`, with `π` a uniform permutation of `Rate × Capacity` and the three keys uniform
random *functions*: `capacityKeyIn, capacityKeyOut : Rate → Capacity` and
`rateKey : Capacity → Rate`. The keys are tables; the compressed-oracle technique records which
cells of a table a program has queried. This file gives the tables their quantum oracle: one
port per table, each applying the additive oracle unitary of its function.

* `SpongeKeyPort`: the three ports `capacityKeyIn`, `capacityKeyOut`, `rateKey`.
* `spongeKeySpec Rate Capacity`: the signature. A capacity-key port acts on `Rate × Capacity` as
  `|x, z⟩ ↦ |x, z + key x⟩`; the rate-key port acts on `Capacity × Rate` as
  `|z, x⟩ ↦ |z, x + rateKey z⟩`. The query input comes first, then the response register.
* `spongeKeysRuntime keys`: the oracle of fixed keys, with no private memory.
* `spongeKeysEvalDistMap I x ρ f`: the observation of a program against uniformly random keys,
  the average over all `SpongeKeys` of the run against their oracle, as `qrpmEvalDistMap` is for
  one permutation and VCVio's `qromEvalDistMap` for one function.

The permutation `π` is not a port here: slice T3 combines the key oracles with a fixed `π` into
the oracle of `spongePerm keys π`, and the key tables are what the database of
`Quantum/SpongeDatabase.lean` records. Nothing in this file depends on the scheme.
-/

open MeasureTheory Quantum
open scoped ENNReal

universe u v w

namespace leanSphincs.Quantum

/-- The three oracle ports of the key tables of the sponge decomposition. -/
inductive SpongeKeyPort where
  /-- The table `capacityKeyIn : Rate → Capacity`, added into the capacity before `π`. -/
  | capacityKeyIn
  /-- The table `capacityKeyOut : Rate → Capacity`, added into the capacity after `π`. -/
  | capacityKeyOut
  /-- The table `rateKey : Capacity → Rate`, added into the rate after the capacity rounds. -/
  | rateKey
  deriving DecidableEq

instance : Fintype SpongeKeyPort where
  elems := {.capacityKeyIn, .capacityKeyOut, .rateKey}
  complete port := by cases port <;> simp

variable (Rate Capacity : Type) [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- The register of each port: the query input, then the response register. The capacity-key
ports query a rate and answer a capacity; the rate-key port queries a capacity and answers a
rate. -/
@[reducible]
def spongeKeyRegister : SpongeKeyPort → QReg
  | .capacityKeyIn => QReg.of (Rate × Capacity)
  | .capacityKeyOut => QReg.of (Rate × Capacity)
  | .rateKey => QReg.of (Capacity × Rate)

/-- **The signature of the three key tables**: one port per table on its register
`spongeKeyRegister`, each returning its register and reporting nothing classical. The signature
names no keys; `spongeKeysRuntime` fixes them. -/
@[reducible]
def spongeKeySpec : QuantumOracleSpec.{0, 0} where
  Port := SpongeKeyPort
  In := spongeKeyRegister Rate Capacity
  Out := spongeKeyRegister Rate Capacity
  Result _ := Unit

variable {Rate Capacity} [AddCommGroup Rate] [AddCommGroup Capacity]

/-- **The oracle of fixed keys**: each port applies the additive oracle unitary of its table,
`|x, z⟩ ↦ |x, z + capacityKeyIn x⟩`, `|x, z⟩ ↦ |x, z + capacityKeyOut x⟩` and
`|z, x⟩ ↦ |z, x + rateKey z⟩`. The oracle has no private memory: its private register is `Unit`,
in the basis state. -/
noncomputable def spongeKeysRuntime (keys : SpongeKeys Rate Capacity) :
    QuantumRuntime (spongeKeySpec Rate Capacity) where
  D := QReg.of Unit
  init := SubState.basis ()
  step
    | .capacityKeyIn => (oracleQuery keys.capacityKeyIn).frame Unit
    | .capacityKeyOut => (oracleQuery keys.capacityKeyOut).frame Unit
    | .rateKey => (oracleQuery keys.rateKey).frame Unit

/-- Every port of the key oracle is lossless: a unitary loses no trace. -/
theorem lossless_spongeKeysRuntime_step (keys : SpongeKeys Rate Capacity)
    (port : SpongeKeyPort) : ((spongeKeysRuntime keys).step port).Lossless := by
  cases port
  exacts [(lossless_oracleQuery keys.capacityKeyIn).frame Unit,
    (lossless_oracleQuery keys.capacityKeyOut).frame Unit,
    (lossless_oracleQuery keys.rateKey).frame Unit]

/-- The oracle's private register starts with trace one. -/
theorem trace_re_spongeKeysRuntime_init (keys : SpongeKeys Rate Capacity) :
    (spongeKeysRuntime keys).init.matrix.trace.re = 1 :=
  (congrArg Complex.re (SubState.trace_basis (A := Unit) ())).trans Complex.one_re

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg} {β : Type*}

/-- **An observation against uniformly random keys.** The three tables are drawn uniformly and
independently; the program `x` runs under the interpretation `I` of its local operations from the
substate `ρ` against `spongeKeysRuntime keys`; the observer sees `f keys leaf` for the leaf the
program reaches. -/
noncomputable def spongeKeysEvalDistMap [MeasurableSpace β] (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A)
    (f : SpongeKeys Rate Capacity → (Σ u, W u) → β) : Measure β :=
  sampledEvalDistMap spongeKeysRuntime I x ρ f

/-- The observation is the average, over all triples of tables, of the runs against them. -/
theorem spongeKeysEvalDistMap_eq_sum [MeasurableSpace β] (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A)
    (f : SpongeKeys Rate Capacity → (Σ u, W u) → β) :
    spongeKeysEvalDistMap I x ρ f =
      (Fintype.card (SpongeKeys Rate Capacity) : ℝ≥0∞)⁻¹ •
        ∑ keys : SpongeKeys Rate Capacity, (spongeKeysRuntime keys).evalDistMap I x ρ (f keys) :=
  sampledEvalDistMap_eq_sum _ I x ρ f

/-- The distribution of the leaf a program reaches against uniformly random keys, the keys not
observed. -/
noncomputable def spongeKeysEvalDist [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A) :
    Measure (Σ u, W u) :=
  sampledEvalDist spongeKeysRuntime I x ρ

/-- Observing the leaf itself gives the distribution of the leaf. -/
theorem spongeKeysEvalDistMap_id [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec Rate Capacity) W A) (ρ : SubState A) :
    spongeKeysEvalDistMap I x ρ (fun _ leaf ↦ leaf) = spongeKeysEvalDist I x ρ :=
  rfl

/-- A lossless program reaches some leaf with total mass the trace of its initial substate: the
key oracle loses nothing. -/
theorem spongeKeysEvalDist_apply_univ_of_lossless [MeasurableSpace (Σ u, W u)] {I : L.Interp}
    {x : QuantumComp L (spongeKeySpec Rate Capacity) W A} (hx : x.Lossless I) (ρ : SubState A) :
    spongeKeysEvalDist I x ρ Set.univ = ENNReal.ofReal ρ.matrix.trace.re := by
  rw [spongeKeysEvalDist, sampledEvalDist_apply_univ
    (fun keys ↦ (spongeKeysRuntime keys).lossless_run I hx (lossless_spongeKeysRuntime_step keys))
    trace_re_spongeKeysRuntime_init, mul_one]

end leanSphincs.Quantum

end
