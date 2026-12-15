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

- `Model/` holds the definitions a headline statement refers to. Definitions that
  exist only for the proofs (syntactic budget invariants such as `Bounded`, un-budgeted win
  probabilities, intermediate games) live in `Proof/`.
- Nothing under `Proof/` is named or documented as "the model". A second formulation of
  a model object used only by proofs (likely with a proof of equivalence to the actual model) 
  says so in its name and its docstring.
- `Model/` contains no lemmas beyond what is needed to state definitions.
- Definitions that are only relevant for quantum security should go under `Model/Quantum/`. The quantum part may reference the classical part, whereas the classical part should be self-contained, so a reader only interested in classical security does not need to read the quantum parts.

## 2. One scheme

The object of every theorem is `Spec.scheme`.

- A statement about a variant of the scheme (for example the hashes replaced by
  independent random functions) must make the relation to `Spec.scheme` visible in `Model/` or
  `Statements/`: either the variant is obtained from `Spec` by a definition the reader can see,
  or a headline theorem states the equality.
- [candidate] Honest algorithms enter a game as a `Model.SignatureScheme`, not as a bare record of
  functions, unless the file explains why that is impossible.
- [candidate] No silent resolution of randomness: a helper that fixes leftover coins of a
  probabilistic computation to a constant must come with a visible statement that there are none.

## 3. Relation to the classical model

The classical notion is `Model.StronglyUnforgeable` over `Model.forgeryGame`
(`Model/SufCma.lean`, `Model/RandomPermutationModel.lean`). A new notion is defined by its
differences from that one, and each difference is listed and justified.

TODO(gh): this is the subtle part; the table is Claude's reading of the current state, to be
replaced by the rule you want.

| Aspect | Classical (`Model/SufCma.lean`) | Quantum as of PR #108 | Rule |
|---|---|---|---|
| Users | One game, `numUsers` users; single-user is `numUsers = 1` | Separate single-user and multi-user games | TODO |
| Scheme | Generic `SignatureScheme` | `Honest` record at a fixed world | TODO |
| Permutation | Lazily sampled | Uniform `Equiv.Perm`, sampled up front | TODO |
| Key generation and verification | Run inside the game, against the same oracle | Precomputed functions of the world | TODO |
| What is counted | Six `QueryKind`s; a counting mode selects which are charged to `q` | Direct layers and signing requests only | TODO |
| Honest parties' permutation calls | Chargeable (`keygen`, `signer`, `verifier`) | Not counted (a `+920` appears in one bound) | TODO |
| Per-user signing limit | `signTarget`: requests to the forgery's user | Every user at most `s` | TODO |
| Budget semantics | In the winning event, not imposed on the adversary | Same | keep |
| Freshness | `(user, message, some signature)` not in the transcript | Same | keep |
| Shape of the bound | `q · 2^-bits` for all `q ≥ 1` | Explicit polynomial in `P`, `q`; separate half-success clause | TODO |
| Adversary randomness | Coins oracle | Measurements | n/a |

- TODO(gh): must there be a headline theorem relating the quantum notion restricted to classical
  queries to `StronglyUnforgeable`? (`MeasuredRpmSecure` is the nearest existing notion.)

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
  docstring, including additive terms that account for honest work.
- [candidate] A headline theorem's type closes over `Model` and `Scheme` only (already enforced by
  `ClosureAudit` in `AxiomsCheck.lean`).
- TODO(gh): relation between the polynomial bound and the bit-security convention of
  `SECURITYMODEL.md`.

## 6. Checklist for a PR that adds or changes a notion

- [ ] `SECURITYMODEL.md` describes the notion and its differences from the classical one.
- [ ] `StatementsCheck.lean` pins the new definitions.
- [ ] Section 3's table has a row for every difference.

## OVERFLOW (collect open questions that are relevant, but should probably not go into this file)

- TODO(gh): should `Spec` itself become generic in its hashes (today the generic twin `Spec.Gen`
  is in `Proof/Spec/Twin.lean`), so that both the permutation and the random-function
  instantiations are definitional?

