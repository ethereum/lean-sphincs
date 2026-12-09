module

public import Model.SignatureScheme

/-!
# Counting the work of a run

The cost of the queries of a computation (`withQueryCost`). The kinds of work that the games count
(`QueryKind`), a count for each kind (`QueryCounts`), and the adversary's oracles, which keep these
counts and the transcript of the signing oracle (`countedOracles`). The SUF-CMA game
(`Model/SufCma.lean`) and the signing game (`Model/Costs.lean`) run the adversary with these oracles
and bound its counts with probability one.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

/-- The kinds of work that the game counts. -/
inductive QueryKind where
  /-- `q_S`: the adversary's signing requests. -/
  | sign
  /-- `q_H`: the adversary's own calls of `π` and `π⁻¹`. -/
  | direct
  /-- `q_Gen`: the calls of `π` of key generation. -/
  | keygen
  /-- `q_Sign`: the calls of `π` of the signer, over all signing requests. -/
  | signer
  /-- `q_Verify`: the calls of `π` of the verification of the adversary's output. -/
  | verifier
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The count `n` for `kind`, and zero for the other kinds. -/
def QueryCounts.single (kind : QueryKind) (n : ℕ) : QueryCounts := Pi.single kind n

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The adversary's oracles in the game, with the transcript of the signing oracle and the counts as
state. A coin or a call of `π` or `π⁻¹` is passed on, a call counted as `direct`. A signing request
is counted as `sign` and answered by the signer, whose calls of `π` are counted as `signer`; the
message and the answer are added to the transcript. -/
noncomputable def countedOracles
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (secretKey : SecretKey) :
    QueryImpl (RandomPermutationOracles + (Message →ₒ Option Signature))
      (StateT (QueryLog (Message →ₒ Option Signature) × QueryCounts)
        (OracleComp RandomPermutationOracles))
  -- a coin, or a call of `π` or `π⁻¹`
  | .inl t => do
      -- count the call as `direct` (a coin costs nothing)
      modify fun state ↦ (state.1, state.2 + QueryCounts.single .direct (permutationCallCost t))
      -- pass the query on
      liftM (RandomPermutationOracles.query t)
  -- a signing request
  | .inr message => do
      -- sign the message, counting the signer's calls of `π`
      let (answer, calls) ←
        liftM (withQueryCost permutationCallCost (scheme.sign secretKey message))
      -- add the message and the answer to the transcript; count one `sign` and the signer's calls
      modify fun state ↦ (state.1 ++ [⟨message, answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      -- answer the adversary
      return answer

end leanSphincs.Model

end
