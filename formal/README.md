# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of LeanSPHINCS. |
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | The specification of leanSPHINCS, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random
  permutation model, at 143 bits, for one user. See [`SECURITYMODEL.md`](SECURITYMODEL.md) for nuances on the bit-security notion.
- `multiUserUnforgeabilityStandardUsers` and `multiUserUnforgeabilityAutomatedUsers` (`Statements/Security.lean`):
  strong unforgeability for up to `2^k` users, at `143 − k` bits (see [`SECURITYMODEL.md`](SECURITYMODEL.md)).
- `multiUserUnforgeabilityStandardSignMode` and `multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`):
  strong unforgeability for up to `2^10`, `2^20`, `2^30` and `2^40` users, at 126 to 139 bits by a tight proof (see
  [`SECURITYMODEL.md`](SECURITYMODEL.md)).
- `correctness` (`Statements/Correctness.lean`): for a seed and a message, the signer returns a valid signature, except
  with negligible probability.

### Performance

- `fixedCostsStandardUsers` and `fixedCostsAutomatedUsers` (`Statements/Costs.lean`): worst-case costs of key
  generation and of verification.
- `signingCostStandardUsers` and `signingCostAutomatedUsers` (`Statements/Costs.lean`): worst-case cost of
  signing a message that an adversary chooses, except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The security game (with several users), the definition of bits of security, the multi-user theorems and users of
both profiles are explained in [`SECURITYMODEL.md`](SECURITYMODEL.md).

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.

The numeric obligation of each key is proved from a certificate that the kernel checks: the JSON certificates
`scripts/law/certs/std_348900.json` (348,900 signatures) and `scripts/law/certs/auto_34845500.json` (34,845,500
signatures), turned into the Lean files of `Proof/Rom/LoadLaw/Data/` and `Proof/Rom/LoadLaw/Check/`.
`python3 -I scripts/law/regen.py` regenerates all of those Lean files from the two certificates, byte for byte,
and removes the generated files it no longer writes (`--check` only reports differences; accepts `[ROOT]`).
`python3 -I scripts/law/cert.py run 20 348900 5/2 OUT.json gamma=1025/1024 premerge=2e-8` and
`python3 -I scripts/law/cert.py run 28 34845500 3 OUT.json G=11 GF=13 gamma=257/256 premerge=5e-9` regenerate the
two certificates themselves, byte for byte, in a few minutes each. The scripts need Python 3 and its standard
library only.

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
