The standalone EVM verifier of leanSPHINCS is written in [geas](https://github.com/fjl/geas)
(`#pragma target "prague"`) and assembled with pinned `geas v0.3.3` (with stack checking and
`geas -f -check` enforced). Building and testing follow the same `Makefile` + `forge test`
workflow as [ethereum/sys-asm](https://github.com/ethereum/sys-asm):

```sh
make build                   # formats-check and assemble asm/*.eas -> bytecode/*.hex (auto-installs geas v0.3.3 via Go)
make check                   # verify asm/*.eas formatting, zero stack-comment warnings, and bytecode match
make test                    # run make check + forge test
make fmt                     # format asm/*.eas with geas -f -w
forge test                   # run Foundry tests directly (ABI, deployer, library, digit-sum, and vectors)
```

Pass `GEAS=geas` if pinned `geas v0.3.3` is already on your `PATH`. To update the manifest
(`bytecode/leansphincs.json`) after editing `asm/*.eas`, run `python3 scripts/check.py --write`
from the repository root.

## Artifacts

| File | Purpose |
| --- | --- |
| [asm/main.eas](asm/main.eas) | Standalone `geas` verifier runtime (`#pragma target "prague"`, using `.selector(...)` for the Solidity ABI) |
| [asm/ctor.eas](asm/ctor.eas) | Minimal non-payable 18-byte Prague constructor (`#bytes code: .assemble("main.eas")`) |
| [bytecode/leansphincs.hex](bytecode/leansphincs.hex) | Deployed runtime bytecode (`15,126` bytes, plain hex) |
| [bytecode/leansphincs_initcode.hex](bytecode/leansphincs_initcode.hex) | Creation bytecode (`15,144` bytes = 18-byte non-payable constructor + runtime, for `CREATE` / `CREATE2`) |
| [bytecode/leansphincs.json](bytecode/leansphincs.json) | Manifest (raw binary `sha256` and `keccak256` digests, byte lengths, `geas` version, selector, ABI, scheme parameters) |
| [src/ILeanSphincs.sol](src/ILeanSphincs.sol) | Pure external Solidity interface (`STATICCALL`) matching `bytecode/leansphincs.hex` |
| [src/LeanSphincs.sol](src/LeanSphincs.sol) | Typed internal library pinning `RUNTIME_CODEHASH` (`isValidVerifier`, `requireValidVerifier`, `verify`, `verifyChecked`, `verifyMemory`, `verifyMemoryChecked`) |
| [src/LeanSphincsDeployer.sol](src/LeanSphincsDeployer.sol) | Minimal `CREATE` / `CREATE2` deployer embedding `bytecode/leansphincs_initcode.hex` and verifying `extcodehash` |
| [test/LeanSphincs.t.sol](test/LeanSphincs.t.sol) | Foundry suite testing vectors, bit flips, ABI edge cases, `CREATE2` deployer, library helpers, and digit summation |

## ABI and `STATICCALL` usage

The standalone contract implements:

```solidity
verify(bytes calldata pk, bytes calldata message, bytes calldata sig) external pure returns (bool)
```

Selector: `0xde8f50a1` (computed in `asm/main.eas` via `.selector("verify(bytes,bytes,bytes)")`).

- `pk` is the 40-byte public key `P || root` (20-byte public seed + 20-byte top Merkle root).
- `message` is the 40-byte message.
- `sig` is the 6,772-byte signature `R || FORS || 3 × (WOTS+C || Merkle path)`.
- Invalid inputs (wrong `pk`, `message`, or `sig` length, off-sum codeword, or root mismatch) return ABI `false` (32 zero bytes).
- Malformed calldata (non-zero `callvalue`, wrong selector, overflowing or truncated ABI offsets/lengths, or non-canonical offsets `!= (0x60, 0xc0, 0x120)` for valid 40/40/6,772 lengths) reverts. Calls made via Solidity (`abi.encodeCall`, `LeanSphincs.verify`, `LeanSphincs.verifyMemory`) always produce canonical offsets; raw calldata forwarders must not forward deduplicated or reordered ABI tails.
- Both standard ABI-padded calls (`7,108` bytes) and exact unpadded signature calls (`0x144 + 6772 = 7,096` bytes) are accepted, as well as extra trailing bytes past `0x144 + 6772`. Following standard Solidity `bytes` ABI decoding, the 24-byte padding slots after `pk` (`0xac..0xc3`) and `message` (`0x10c..0x123`) and any trailing bytes past `0x144 + 6772` are ignored; callers needing replay/nullifier uniqueness must key on the decoded `(pk, message, sig)` rather than raw calldata.

### Calling from Solidity

Pin the verifier address once at deployment via `LeanSphincs.requireValidVerifier` (or deploy via `LeanSphincsDeployer`), or use `LeanSphincs.verifyChecked` when the address is variable:

```solidity
// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {ILeanSphincs} from "./ILeanSphincs.sol";
import {LeanSphincs} from "./LeanSphincs.sol";

contract Consumer {
    ILeanSphincs public immutable verifier;

    constructor(address verifierAddr) {
        verifier = LeanSphincs.requireValidVerifier(verifierAddr);
    }

    function check(
        bytes calldata pk, bytes calldata message, bytes calldata sig
    ) external view returns (bool) {
        return LeanSphincs.verify(verifier, pk, message, sig);
    }
}
```
