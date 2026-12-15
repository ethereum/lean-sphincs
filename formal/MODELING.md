<!-- DRAFT. Intended to land in the repo (proposed path: formal/MODELING.md, linked from a root
     AGENTS.md so coding agents load it). Everything marked TODO(gh) is a decision for Gottfried.
     Bullets marked [candidate] are Claude's suggestions from reading the code, not settled rules. -->

# Modelling rules for security statements

This file guides how security notions are defined in `formal/Model/` and stated in
`formal/Statements/`. It is mostly targeted at agents, but human contributors should read it as
well.

It can also help a reader of the formalisation, since it explains why things are where they are.
A reader who wants to find something should start elsewhere: [`README.md`](README.md) says what
each folder holds and lists the headline theorems with what each one says, and
[`SECURITYMODEL.md`](SECURITYMODEL.md) explains the unforgeability notion they are stated in (the
game, what counts as the adversary's work, bits of security).

It does not constrain the actual proofs under `formal/Proof/` at all.

A reviewer likely reads `Scheme/`, `Model/` and `Statements/` and nothing else.
Consequently, what goes in there should be as easy to read and understand as possible, very clear and self-contained:
- Whatever they need in order to believe a headline theorem means what it says must be in those three folders.
- The headline theorems must be enough to assess whether the scheme works and is secure.
- External dependencies may be (implicitly) part of the model that a reviewer may need to trust (or check): e.g., the quantum game's meaning depends on VCVio's `QComp` and `QuantumRuntime`. Such dependencies should be stated explicitly.

## 1. What belongs where

[`README.md`](README.md) says what each folder holds. The guidelines behind that layout:

- `Scheme/` should hold the specification of leanSPHINCS itself and of the primitives it is built
  from (Keccak-f and the sponges over it): what an implementation has to match. It should contain
  no security notions and no proofs. The scheme is `Spec.scheme` (`Scheme/Spec.lean`), a value of
  the type `Model.SignatureScheme`, which fixes the interface (seed sampling, key generation,
  signing, verification) and which oracles the algorithms may call. That type is part of
  `Model/`; `Scheme/` builds on it, not the other way round.
- `Model/` should hold all definitions relevant to modelling security notions: what a signature
  scheme is, the idealised primitives and how an adversary accesses them, the games, the winning
  conditions, what is counted, and the security predicates. "Security notion" is meant broadly:
  correctness is one, and so are the costs of the honest parties, since they enter the
  bit-security levels. Up to explicit external dependencies (currently VCVio and Mathlib),
  `Model/` is the single source of truth for them: no other folder of this repository defines a
  part of the model or claims to.
- `Statements/` should hold the headline theorems: what is claimed about `Spec.scheme`, in terms
  of the notions of `Model/`.
- A definition that exists only for the proofs should live in `Proof/`, even if it resembles a
  model object.
- `Model/` should contain no lemmas beyond what is needed to state definitions.
- Definitions that are only relevant for quantum security should go under `Model/Quantum/`. The
  quantum part may reference the classical part, whereas the classical part should be
  self-contained, so a reader only interested in classical security does not need to read the
  quantum parts.

## 2. The scheme

The leanSPHINCS scheme is meant to use Keccak-256 and SHAKE256 as its hash functions. To allow a
security analysis in the random permutation model (RPM), this is formally modelled by describing
`Spec.scheme` (`Scheme/Spec.lean`) relative to a permutation `π` of the Keccak state, and making
the construction of Keccak-256 and SHAKE256 from `π` part of the scheme. With `π` set to Keccak-f
this is the scheme that is deployed; a security notion decides how `π` is answered in its game.

`Spec.scheme` is a `Model.SignatureScheme`, for either profile (`standard` or `automated`). Its
only randomness is the seed from which a key is generated.

A security notion and each theorem about it should be explicit about the model it is in: the
random permutation model (RPM), where `π` is a random permutation, or the random oracle model
(ROM), where Keccak-256 and SHAKE256 themselves are random oracles; likewise for their quantum
counterparts (QRPM, QROM).

Since the construction of the hashes from `π` is part of `Spec.scheme`, a notion in the (quantum)
random oracle model cannot use `Spec.scheme` as it stands and has to adjust it. These adjustments
should be explained explicitly, and may need explicit theorems that tie the adjusted object to
the actual `Spec.scheme`.

## 3. The classical model

The reference notion is `Model.StronglyUnforgeable` (`Model/SufCma.lean`): strong unforgeability
against a classical adversary in the random permutation model. [`SECURITYMODEL.md`](SECURITYMODEL.md)
explains it: the game, what counts as the adversary's work, and how bits of security are defined.
Every other notion is best understood, and should be explained, as a departure from it.

The properties that matter when defining a new notion:

- One game covers any number of users; one user is the case `numUsers = 1`.
- The game takes a `Model.SignatureScheme` and runs key generation, signing and verification
  itself, against the same `π` as the adversary.
- The game does not restrict the adversary. It counts the work of each run by kind (`QueryKind`),
  in calls of the permutation, including the calls made by the honest parties.
- A counting mode selects which kinds are charged to the adversary's budget `q`. `maxSignings`
  limits only the signing requests for the user of the forgery.
- Both budgets are part of the winning event.
- `k` bits of security means `advantage ≤ q · 2^-k` for every `q ≥ 1`. The number is only
  meaningful together with the counting mode. The cost bounds of `Statements/Costs.lean`
  translate between modes.

### What a new notion should say

A new notion should make clear where it stands on each of the points above:

- how users are handled, and how the scheme and the honest algorithms enter the game;
- how the idealised primitive is sampled and accessed;
- what is counted, in which unit, and which of it is charged to the adversary, in particular the
  work of the honest parties;
- which signing requests are limited;
- whether budgets are part of the event;
- what counts as a fresh forgery;
- the shape of the bound, and how it relates to bits of security as defined here.

TODO(gh): rules for these points, and whether a headline theorem must relate a new notion,
restricted to classical adversaries, to `StronglyUnforgeable`.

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
- The QROM notion of PR #102 ran a second transcription of the scheme's algorithms over two fixed
  hash functions (`Model/Quantum/HashScheme.lean`) instead of `Spec.scheme`. The adjustment was
  explained only by a docstring saying the text was that of `Spec`; the lemmas relating it to a
  generic form of `Spec` were under `Proof/`, so the reader had to compare the two by hand (§2).
- An additive constant in a bound that accounted for the verifier's calls, explained only in
  prose (§5).

## OVERFLOW (collect open questions that are relevant, but should probably not go into this file)

- TODO(gh): should `Spec` itself become generic in its hashes (today the generic twin `Spec.Gen`
  is in `Proof/Spec/Twin.lean`), so that both the permutation and the random-function
  instantiations are definitional?
