# leanSPHINCS: Audit Scope

The purpose of the audit is to provide an independent expert assessment of leanSPHINCS, a stateless
hash-based signature scheme for Ethereum. leanSPHINCS is a variant of SLH-DSA (FIPS 205, the
standardized SPHINCS+). It places FORS (16 trees of height 10) under a three-layer hypertree
(heights 18, 5 and 5) of WOTS+C one-time keys (36 chains of length 16, target sum 340). Its hash
values are Keccak-256 outputs truncated to 18 bytes, and its keys and secrets are derived with
SHAKE256. The scheme is specified in Lean 4 (`formal/Scheme/Spec.lean`), comes with a Lean 4 proof of
its security, and has an on-chain verifier written in EVM inline assembly (`evm/src/LeanSphincs.sol`).

The scope covers:

- **the specification:** `formal/Scheme/` (the scheme, Keccak-f[1600], Keccak-256 and SHAKE256);
- **the security model:** `formal/Model/`;
- **the headline theorems:** `formal/Statements/` (security, correctness, costs, and the equivalence
  of the lazy and eager random permutation models);
- **the proofs:** `formal/Proof/`, with `AxiomsCheck.lean`, `StatementsCheck.lean` and the known-answer
  tests in `formal/Tests/`;
- **the EVM verifier:** `evm/src/LeanSphincs.sol` and the code of `evm/gen.py` that emits it;
- **the Python reference:** `evm/sphincs.py`, which produces the test vectors that link the Lean
  specification to the EVM verifier.

The audit aims to answer, with evidence, the following questions.

1. Is the signature scheme (its syntax, functionality, properties and limitations) a good fit for
   the intended use, transaction signing on Ethereum? This includes the stateless signature limits
   (340,000 signatures for standard users and 32,610,000 for automated users), which the
   application must enforce.
2. Is the security game in Lean a correct instantiation of strong unforgeability under chosen-message
   attacks (SUF-CMA)?
3. Is SUF-CMA, with a single key and a classical adversary, an adequate notion for the Ethereum L1
   (quantum) threat model? In particular, what do multi-key (multi-user) and quantum adversaries change?
4. Is the random permutation model (RPM) used in the Lean proofs sound, and is it a standard model
   for sponge-based hash functions?
5. What evidence justifies instantiating the random permutation with Keccak-f[1600], so that SUF-CMA
   carries over to the scheme over the real permutation?
6. Does the proven security level provide an adequate security margin if the security properties of
   Keccak-f[1600] degrade because of improved attacks? In particular, which properties of Keccak-256
   and SHAKE256 does the scheme actually rely on, and how much of the 143-bit level would remain if
   attacks on them, or on their truncation to 18 bytes, became faster than generic ones?
7. Do the Lean statements prove the claim: SUF-CMA with forgery probability at most q / 2^143 for
   the stated signature limits? Is the counting mode `{direct, verifier}` (q counts the adversary's
   calls of the permutation and its inverse, and the calls of the final verification; key
   generation and the signer are not charged) an appropriate measure of the adversary's work?
8. Does the Lean proof assume anything about the security of the underlying components beyond the
   random permutation model?
9. Does the Lean proof rely on any unproved hypothesis, axiom or opaque definition, or on any
   certificate or computation outside the Lean kernel?
10. Is the EVM verifier a faithful implementation of the verifier of `formal/Scheme/Spec.lean`, with
    Keccak-f[1600] as the permutation? This includes the generator `evm/gen.py`, the reference
    `evm/sphincs.py` from which it is generated, and the test vectors shared with `formal/Tests/`.
