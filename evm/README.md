These EVM tools take the parameters from [scripts/scheme.py](../scripts/scheme.py). After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
cd formal && lake exe cache get && lake build && cd .. && python3 scripts/check.py --built
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```

## Geas Verifier

`evm/geas/LeanSphincs.eas` is a hand-written [Geas](https://github.com/fjl/geas) EVM assembly implementation of the same `verify(bytes32,bytes32,bytes32,bytes32,bytes)` ABI (target: `cancun`). `evm/geas/LeanSphincsDeploy.eas` wraps it into deployable creation bytecode (`evm/geas/LeanSphincs.bin`).

```sh
geas -a -stackcheck -bin -o /dev/null evm/geas/LeanSphincs.eas
geas -a -bin -o evm/geas/LeanSphincs.bin evm/geas/LeanSphincsDeploy.eas
cd evm && forge test -vv --match-path test/LeanSphincsGeas.t.sol
```
