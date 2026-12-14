module

public import Quantum.CoinRoot

@[expose] public section

/-!
# The classification of a win outside `H`

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). At a final state of a win outside `H` with ideal
values and read states, under the non-head condition and with distinct cells in the ideal
history, the classical classification (`accepted_full_classification`) applies at the coin view
(`coinView`) with the SHAKE256 table of the coins (`coinShakeTable`): the verification there
accepts the forgery (`verify_coinView_of_mem_winValuedSet`) and the root there is the coins'
root (`root_eq_coinView_treeRoot`). So the forgery is a canonical opening at the coin view, or
a tree hit, or a landed index with a WOTS+C or FORS exception
(`classification_of_mem_winValuedSet`).

**Status.** The cases are stated at the coin view; reading them as events of the final
databases with targets read off the coins, and bounding those, are later parts. No security
theorem is proved here.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

open _root_.Quantum SufCma Security.SignatureWitness Concrete

variable [Params]

/-- **The classification of a win outside `H`**: at a final state of a win outside `H` with
ideal values and read states, under the non-head condition and with distinct cells in the ideal
history, the forgery is, at the coin view with the SHAKE256 table of the coins, a canonical
opening, a tree hit, or a landed index with a WOTS+C or FORS exception. -/
theorem classification_of_mem_winValuedSet (π : Equiv.Perm SpongeState) {seed : MasterSeed}
    {coins : Coins} [inst : ShakeTable] (hinst : inst = coinShakeTable coins)
    (hb : 0 < keptHeight topLayer) (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter (coinView π coins p.2.2.2.2.1)
        (coinData π seed coins).publicKey.parameter seed
        (index (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey p.2.2.1.1.1
          p.2.2.1.1.2) lay = some (counter lay)) ∧
      CanonicalOpening (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey seed
        p.2.2.1.1.1 p.2.2.1.1.2 counter
        (chosenWord (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey.parameter
          seed (index (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey
            p.2.2.1.1.1 p.2.2.1.1.2))) ∨
    (∃ j, j < numLayers ∧ TreeHit (coinView π coins p.2.2.2.2.1)
      (coinData π seed coins).publicKey seed p.2.2.1.1.1 p.2.2.1.1.2 j) ∨
    (Landed (index (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey
        p.2.2.1.1.1 p.2.2.1.1.2) ∧
      ((∃ lay, WotsException (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey
          seed p.2.2.1.1.1 p.2.2.1.1.2 lay) ∨
        ForsException (coinView π coins p.2.2.2.2.1) (coinData π seed coins).publicKey seed
          p.2.2.1.1.1 p.2.2.1.1.2)) := by
  subst hinst
  let _ : ShakeTable := coinShakeTable coins
  exact accepted_full_classification _ _ seed _ _ hb
    (root_eq_coinView_treeRoot seed coins π p.2.2.2.2.1)
    (verify_coinView_of_mem_winValuedSet π hgood hnodup ha)

end leanSphincs.Quantum

end
