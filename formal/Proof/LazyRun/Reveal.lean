module

public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import Proof.Generic.Definitions
public import Proof.Scheme.Basic

@[expose] public section

/-! Independently sampled digest coordinates: the exposed coordinates form a knowledge cache
(`Knowledge`), and `completion` samples the others uniformly. -/

open OracleComp OracleSpec ENNReal
namespace leanSphincs.Security.HiddenReveal

variable [Params]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
attribute [local instance] Classical.propDecidable

variable {ι : Type} [Fintype ι]
noncomputable local instance : DecidableEq ι := Classical.decEq ι
noncomputable local instance tableSampleable : SampleableType (ι → Digest) := SampleableType.ofFintype _

abbrev Knowledge (ι : Type) := QueryCache (ι →ₒ Digest)

noncomputable def completion (known : Knowledge ι) : ProbComp (ι → Digest) :=
  tableExtending known <$> ($ᵗ (ι → Digest) : ProbComp (ι → Digest))

end leanSphincs.Security.HiddenReveal
