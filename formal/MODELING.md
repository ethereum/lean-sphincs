<!-- DRAFT. Intended to land in the repo (proposed path: formal/MODELING.md, linked from a root
     AGENTS.md so coding agents load it). Everything marked TODO(gh) is a decision for Gottfried.
     Bullets marked [candidate] are Claude's suggestions from reading the code, not settled rules. -->

# Modelling rules for security statements

This file is intended to guide how security notions are defined in `formal/Model/` and stated in
`formal/Statements/`. It is mostly targeted at agents, but human contributors should read it as well.

It does not constrain the actual proofs under `formal/Proof/` at all.

A reviewer likely reads `Scheme/`, `Model/` and `Statements/` and nothing else.
Consequently, what goes in there should be as easy to read and understand as possible, very clear and self-contained:
- Whatever they need in order to believe a headline theorem means what it says must be in those three folders.
- The headline theorems must be enough to assess whether the scheme works and is secure.

## 1. What belongs where

- `Model/` holds the definitions a headline statement refers to. Definitions that exist only for
  the proofs live in `Proof/`.
- `Model/` contains no lemmas beyond what is needed to state definitions.
- `Model/` is the single source of truth for what the model is. Nothing outside it defines,
  restates or claims to be part of the model.
- Definitions that are only relevant for quantum security should go under `Model/Quantum/`. The
  quantum part may reference the classical part, whereas the classical part should be
  self-contained, so a reader only interested in classical security does not need to read the
  quantum parts.

## 2. One scheme

Every theorem is about `Spec.scheme`, or about a variant whose relation to it the reader can see.

- A statement about a variant of the scheme (for example the hashes replaced by
  independent random functions) must make the relation to `Spec.scheme` visible in `Model/` or
  `Statements/`: either the variant is obtained from `Spec` by a definition the reader can see,
  or a headline theorem states the equality.
- [candidate] Every step between `Spec.scheme` and what a game actually runs is visible and
  justified in `Model/` or `Statements/`. A step that could change the meaning if an unstated
  assumption failed (for example that a computation uses no further randomness) states that
  assumption where the reader can see it.

## 3. Relation to the classical model

The classical notion is `Model.StronglyUnforgeable` over `Model.forgeryGame`
(`Model/SufCma.lean`, `Model/RandomPermutationModel.lean`). A new notion is defined by its
differences from that one, and each difference is listed and justified.

TODO(gh): this is the subtle part. The list below only names the aspects on which a new notion
has to take a position; the rule for each is yours to write.

| Aspect | Classical reference | Rule for a new notion |
|---|---|---|
| Users | One game for `numUsers` users; single-user is `numUsers = 1` | TODO |
| How the scheme enters the game | The game takes a `Model.SignatureScheme` and runs key generation, signing and verification itself | TODO |
| Sampling of the primitive | Lazily sampled permutation | TODO |
| What work is counted | `QueryKind`s; a counting mode selects which are charged to `q` | TODO |
| Work of the honest parties | Chargeable (`keygen`, `signer`, `verifier`) | TODO |
| Signing limits | The headline theorems cap only the requests to the forgery's user (`signTarget`); requests to other users are uncapped | TODO |
| Budget semantics | Part of the winning event, not imposed on the adversary | keep |
| Freshness | `(user, message, some signature)` not in the transcript | keep |
| Shape of the bound | `q · 2^-bits` for all `q ≥ 1` | TODO |

- TODO(gh): must there be a headline theorem relating a new notion, restricted to classical
  adversaries, to `StronglyUnforgeable`?

## 4. Quantum-specific choices

- [candidate] Signing queries are classical. State this in the definition's docstring.
- [candidate] Oracle access is by XOR into a response register; the permutation is offered in both
  directions. Classical and coherent choice of port/direction are separate, named notions.
- [candidate] Depth and width are separate parameters; the docstring says exactly what one unit of
  each is.
- TODO(gh): anything on QROM vs QRPM. They are inherently separate results (no tight reduction),
  so the rule is probably "both are stated; neither is presented as implying the other".

## 5. Statements

- [candidate] Every hypothesis and every constant in a headline theorem is explained in its
  docstring.
- [candidate] A headline theorem's type closes over `Model` and `Scheme` only (already enforced by
  `ClosureAudit` in `AxiomsCheck.lean`).
- TODO(gh): relation between the polynomial bound and the bit-security convention of
  `SECURITYMODEL.md`.

## 6. Checklist for a PR that adds or changes a notion

- [ ] `SECURITYMODEL.md` describes the notion and, for every aspect of section 3, how it differs
      from the classical one.
- [ ] `StatementsCheck.lean` pins the new definitions.
- [ ] None of the past issues of section 7 recurs.

## 7. Past issues

Concrete problems found in review, kept as examples of what the rules above exclude. Add to this
list; do not generalise from it.

- Proof-only definitions in `Model/` (§1): syntactic budget invariants (`Bounded`), win
  probabilities without budgets, intermediate games.
- A file under `Proof/` named and titled as "the model" (`Proof/Quantum/Model.lean`, "The quantum
  random-permutation model") that was a second, proof-internal formulation of the oracle (§1). A
  reformulation used only by proofs, likely with a proof of equivalence to the actual model, says
  so in its name and its docstring.
- A hand-copied transcription of `Spec` with fixed hash functions, whose agreement with `Spec` was
  proved only under `Proof/` (§2).
- A helper that fixed the leftover coins of a probabilistic computation to a constant, with only
  a docstring saying there were none (§2).
- An additive constant in a bound that accounted for the verifier's calls, explained only in
  prose (§5).

## OVERFLOW (collect open questions that are relevant, but should probably not go into this file)

- TODO(gh): should `Spec` itself become generic in its hashes (today the generic twin `Spec.Gen`
  is in `Proof/Spec/Twin.lean`), so that both the permutation and the random-function
  instantiations are definitional?
