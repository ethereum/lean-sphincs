// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

/// @title ILeanSphincs
/// @notice Interface of the standalone leanSPHINCS verifier runtime (`evm/bytecode/leansphincs.hex`).
/// @dev `pk` is the 40-byte public key `P || root`; `message` is 40 bytes; `sig` is 6772 bytes.
///      Invalid inputs (including wrong lengths for `pk`, `message`, or `sig`) return `false`.
///      Malformed calldata, non-zero `callvalue`, non-canonical ABI offsets (anything other than
///      `0x60, 0xc0, 0x120`), or non-zero ABI padding bytes (`0xac..0xc4`, `0x10c..0x124`,
///      `0x1bb8..0x1bc4`) for valid 40/40/6772 lengths revert. Calls made through Solidity
///      (`abi.encodeCall` or `LeanSphincs.verify`/`verifyMemory`) always emit canonical offsets
///      and all-zero padding; raw calldata forwarders must not pass deduplicated/reordered tails
///      or dirty padding. Extra trailing bytes past `7108` are ignored; callers needing replay
///      protection should key on the decoded `(pk, message, sig)` rather than raw calldata.
interface ILeanSphincs {
    function verify(
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool);
}
