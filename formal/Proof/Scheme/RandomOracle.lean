module

public import Proof.Scheme.Table

@[expose] public section

/-! The uncounted shared random-oracle interpreter (`romImpl`): a lifted hash computation runs as under
the random oracle, a lifted probabilistic one leaves the cache unchanged. -/

open OracleComp OracleSpec

namespace leanSphincs.Completeness

variable [Params]

noncomputable def romImpl : QueryImpl OracleWorld (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))

theorem simulate_lift_hash {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ romImpl (liftM oa : OracleComp OracleWorld α) = simulateQ randomOracle oa :=
  QueryImpl.simulateQ_add_liftM_right _ _ oa

theorem run_lift_prob {α : Type} (oa : ProbComp α) (cache : QueryCache HashSpec) :
    (simulateQ romImpl (liftM oa : OracleComp OracleWorld α)).run cache =
      (fun x => (x, cache)) <$> oa :=
  roSim.run_liftM _ oa cache

end leanSphincs.Completeness
