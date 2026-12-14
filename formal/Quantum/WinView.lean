module

public import Quantum.TraceAnswers

@[expose] public section

/-!
# The win outside `H` at the coin view

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The win outside `H` is classified at `f`, the coin
table at the honest inputs and the verifier's view elsewhere. This file defines `f` and carries
the verifier's acceptance to it:

* **the coin view** (`coinView`): the coin hash at a pool input, the union view of the
  verifier's read log at any other input;
* **answer functions agreeing on the queries of a computation evaluate it alike**
  (`evalWithAnswerFn_eq_of_forall_mem_queries`);
* **at a final state of a win outside `H`** with ideal values and read states, under the
  non-head condition and with distinct cells in the ideal history, the coin view agrees with
  the union view on the verifier's trace (`coinView_eq_of_mem_verifierTrace`), so the
  verification at the coin view makes the verifier's queries and returns its verdict
  (`queries_verify_coinView`, `verify_coinView_eq_verdict`), and accepts the forgery
  (`verify_coinView_of_mem_winValuedSet`).

**Status.** The root at the coin view (the classification's other hypothesis) needs a SHAKE256
table of the coin answers in the one-oracle world, and the classification itself is a later
part. No security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

/-- **Answer functions agreeing on the queries of a computation evaluate it alike.** -/
theorem evalWithAnswerFn_eq_of_forall_mem_queries {ι : Type} {spec : OracleSpec ι} {α : Type}
    (impl impl' : QueryImpl spec Id) (computation : OracleComp spec α)
    (h : ∀ t ∈ queries impl computation, impl' t = impl t) :
    evalWithAnswerFn impl' computation = evalWithAnswerFn impl computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at h
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
      evalWithAnswerFn_liftM_query, h t (List.mem_cons_self ..)]
    exact ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')

variable [Params]

section view

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The coin view** of a read log: the coin hash at a pool input, the union view of the log at
any other input. -/
noncomputable def coinView (log : ReadLog) : QueryImpl HashSpec Id := fun input ↦
  if input ∈ honestPool (coinSeeded 0 coins) then coinHashes coins (.inl input)
  else unionKeccak π log.toSpongeDatabases input

variable {seed coins}

/-- **On the verifier's trace the coin view is the union view of the read log**, at a final state
of a win outside `H` with ideal values and read states. -/
theorem coinView_eq_of_mem_verifierTrace (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p)
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey p.2.2) :
    coinView π coins p.2.2.2.2.1 t = unionKeccak π p.2.2.2.2.1.toSpongeDatabases t := by
  unfold coinView
  split_ifs with hin
  · exact (unionKeccak_eq_coinHashes_of_mem_winValuedSet π seed coins hgood hnodup ha ht
      hin).symm
  · rfl

/-- The verification at the coin view makes the verifier's queries. -/
theorem queries_verify_coinView (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) :
    queries (coinView π coins p.2.2.2.2.1)
        (Concrete.verify (coinData π seed coins).publicKey p.2.2.1.1.1 p.2.2.1.1.2 :
          OracleComp HashSpec Bool) =
      verifierTrace π (coinData π seed coins).publicKey p.2.2 :=
  queries_eq_of_forall_mem_queries _ _ _ fun _ ht ↦
    coinView_eq_of_mem_verifierTrace π hgood hnodup ha ht

/-- **The verification at the coin view returns the verifier's verdict.** -/
theorem verify_coinView_eq_verdict (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) :
    evalWithAnswerFn (coinView π coins p.2.2.2.2.1)
        (Concrete.verify (coinData π seed coins).publicKey p.2.2.1.1.1 p.2.2.1.1.2 :
          OracleComp HashSpec Bool) = p.2.2.2.1 := by
  rw [ha.2.1.2.2.2.2, evalWithAnswerFn_eq_of_forall_mem_queries _ _ _ fun _ ht ↦
    coinView_eq_of_mem_verifierTrace π hgood hnodup ha ht]

/-- **The verification at the coin view accepts the forgery** at a final state of a win outside
`H` with ideal values and read states. -/
theorem verify_coinView_of_mem_winValuedSet (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) :
    evalWithAnswerFn (coinView π coins p.2.2.2.2.1)
        (Concrete.verify (coinData π seed coins).publicKey p.2.2.1.1.1 p.2.2.1.1.2 :
          OracleComp HashSpec Bool) = true := by
  rw [verify_coinView_eq_verdict π hgood hnodup ha]
  exact (Bool.and_eq_true_iff.1 ha.1.1).2

end view

end leanSphincs.Quantum

end
