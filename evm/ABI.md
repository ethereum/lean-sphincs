# Verifier call interface

`evm/src/LeanSphincs.sol` exposes `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig) returns (bool)`.
Encode a call with the Solidity ABI, for example with `abi.encodeCall`:

| Argument | Value |
| --- | --- |
| `P`, `root` | The two 18-byte halves of the 36-byte public key, each at the start of its word and followed by 14 zero bytes |
| `m0` | Bytes 0 to 31 of the 36-byte message |
| `m1` | Bytes 32 to 35 of the message, at the start of its word and followed by 28 zero bytes |
| `sig` | The 5,646-byte signature, as dynamic `bytes` |

Given sufficient gas, a decoded call returns `true` when the signature verifies and the key and message padding is zero.
It returns `false` for an incorrect signature length, nonzero padding in `P`, `root` or `m1`, or a signature that does
not verify. Calldata that the ABI decoder rejects reverts before verification. A caller that uses a low-level call must
check that the call succeeded and returned exactly 32 bytes encoding the Boolean `true` before treating the signature as
accepted.

The decoder accepts more than one encoding of the same arguments. `check()` in `test/LeanSphincs.t.sol` makes each
valid call with the signature at offset `0xc0`, with a padding byte set and with a byte after the padding, and requires
`true` from each. To identify a call by its arguments, use the decoded tuple or its canonical encoding, not the raw
calldata.

`test/LeanSphincsAbi.t.sol` checks that calldata the decoder rejects reverts: the selector alone, a call one byte short,
and a signature offset or length that points past the end of the calldata. Each case is a call with an empty signature,
which returns `false`, changed in one place.
