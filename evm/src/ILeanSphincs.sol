// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

/// @title ILeanSphincs
/// @notice Interface of the standalone leanSPHINCS verifier runtime (`evm/bytecode/leansphincs.hex`).
/// @dev `pk` is the 40-byte public key `P || root`; `message` is 40 bytes; `sig` is 6772 bytes.
///      Invalid inputs (including wrong lengths for `pk`, `message`, or `sig`) return `false`.
///      Malformed calldata, non-zero `callvalue`, or non-canonical ABI offsets (anything other than
///      `0x60, 0xc0, 0x120`) for valid 40/40/6772 lengths revert. Calls made through Solidity
///      (`abi.encodeCall` or `LeanSphincs.verify`/`verifyMemory`) always emit canonical offsets;
///      raw calldata forwarders must not pass deduplicated or reordered ABI tails.
///      Following standard Solidity `bytes` ABI decoding, the 24-byte padding slots after `pk`
///      and `message` and any trailing bytes past `sig` are ignored; callers needing replay
///      protection must key on the decoded `(pk, message, sig)` rather than raw calldata.
interface ILeanSphincs {
    function verify(
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool);
}
