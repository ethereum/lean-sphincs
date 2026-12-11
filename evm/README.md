These EVM tools take the parameters from [scripts/scheme.py](../scripts/scheme.py). After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
cd formal && lake exe cache get && lake build && cd .. && python3 scripts/check.py --built
python3 scripts/check.py             # fails if a generated file is stale, or gas.json or formal/BUILT records other files
```

`scripts/check.py` runs neither Lean nor Forge:

- `--built` records a SHA-256 digest of the Lean sources in `formal/BUILT` without building them. `formal/BUILT` shows that someone recorded the sources, not that a build ran. To check the proofs, run the commands of [formal/README.md](../formal/README.md#check).
- The check of `gas.json` compares the hashes of the verifier and of its tests with the ones recorded there, not the gas values. To measure the gas, run `python3 evm/gen.py --measure`.
