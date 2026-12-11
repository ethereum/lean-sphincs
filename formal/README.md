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
lake check            # every proof, built in a sandbox, then exported and replayed in Lean's kernel
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.

Run these commands from `formal/` to select the pinned toolchain. `lake check` exports the declarations and checks
their proof terms in Lean's kernel outside the build. The command requires Linux and bubblewrap (`bwrap`), with
unprivileged user namespaces or a setuid `bwrap`. Where `lake check` cannot run, report `lake build` as a build result
without kernel replay.

### Replay from source or from an export

The commands above build, export and replay the checked out source. With a Lean export, check its recorded digest and
use the toolchain that produced it:

```sh
lake check --from-export=path/to/export.ndjson
```

This checks the supplied declarations. It does not compare them with the checkout. To check that link, build and export
the pinned source with its pinned dependencies.

`lake check --paranoid` also runs the additional checkers bundled with the selected toolchain. Report each checker's
outcome separately. An interrupted checker has not accepted or rejected the export.

`python3 scripts/certificates.py regen` regenerates every certificate file in `Proof/Certificates/H28/`
(`B28` at 32,610,000 signatures, `B20` at 340,000 signatures including its tail heavy cover) and
`Proof/LifetimesH28.lean`, byte for byte, overwriting only the files it writes (requires Python 3.12 or later
and `numpy`; accepts `[ROOT]` and `--jobs N`).

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
