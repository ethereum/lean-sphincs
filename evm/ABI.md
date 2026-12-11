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
not verify. Missing arguments cause a revert before verification. A caller that uses a low-level call must check that
the call succeeded and returned exactly 32 bytes encoding the Boolean `true` before treating the signature as accepted.

In the ABI tests, a trailing word and changes to the last byte of the dynamic signature padding leave verification
unchanged. These are different encodings of the same decoded arguments. To identify a call by those arguments, use the
decoded tuple or its canonical encoding, not the raw calldata.

`evm/test/LeanSphincsAbi.t.sol` uses the generated `python_key0_0` vector for canonical acceptance and the two encoding
tests. It uses separate calls for the wrong signature length and missing arguments. The tests prescribe no behavior for
other noncanonical encodings.
