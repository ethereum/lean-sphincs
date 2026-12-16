// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

import {ILeanSphincs} from "./ILeanSphincs.sol";

/// @title LeanSphincs
/// @notice Typed internal library for verifying leanSPHINCS signatures against the canonical verifier runtime.
/// @dev Calls the standalone verifier runtime (`evm/bytecode/leansphincs.hex`, 15126 bytes, assembled from
///      `evm/asm/main.eas` with geas v0.3.3). Callers should validate the verifier address once at
///      deployment via `requireValidVerifier` (or deploy via `LeanSphincsDeployer`) so `extcodehash` is pinned
///      to `RUNTIME_CODEHASH`. Deployed bytecode uses PUSH0 (EIP-3855, Shanghai+).
library LeanSphincs {
    /// @notice Exact byte length of a leanSPHINCS public key: P (20) || root (20).
    uint256 internal constant PUBLIC_KEY_BYTES = 40;

    /// @notice Exact byte length of a leanSPHINCS message.
    uint256 internal constant MESSAGE_BYTES = 40;

    /// @notice Exact byte length of a leanSPHINCS signature: R (20) || FORS (3740) ||
    ///         three layers of (WOTS+C (804) || Merkle path).
    uint256 internal constant SIGNATURE_BYTES = 6772;

    /// @notice Keccak-256 codehash of `evm/bytecode/leansphincs.hex` (15126 bytes).
    bytes32 internal constant RUNTIME_CODEHASH = 0x74a3ee42dba2a43a41e44f14b948e27d9681f399de050b9adc5e1618d4695a27;

    /// @notice Thrown when a verifier address does not hold the exact expected runtime bytecode.
    error InvalidVerifierCodehash(address verifier, bytes32 actual, bytes32 expected);

    /// @notice Returns true iff `verifier` holds the exact pinned verifier runtime bytecode.
    function isValidVerifier(address verifier) internal view returns (bool) {
        return verifier.codehash == RUNTIME_CODEHASH;
    }

    /// @notice Validates that `verifier` holds the exact pinned runtime and returns it typed as `ILeanSphincs`.
    function requireValidVerifier(address verifier) internal view returns (ILeanSphincs) {
        bytes32 actual = verifier.codehash;
        if (actual != RUNTIME_CODEHASH) {
            revert InvalidVerifierCodehash(verifier, actual, RUNTIME_CODEHASH);
        }
        return ILeanSphincs(verifier);
    }

    /// @notice Verifies a 6772-byte signature in calldata for a 40-byte message under a 40-byte public key.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanSphincsDeployer`);
    ///      this pure helper does not check `verifier.codehash`.
    function verify(
        ILeanSphincs verifier,
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) internal pure returns (bool) {
        if (pk.length != PUBLIC_KEY_BYTES || message.length != MESSAGE_BYTES || sig.length != SIGNATURE_BYTES) {
            return false;
        }
        return verifier.verify(pk, message, sig);
    }

    /// @notice Verifies `verifier.codehash == RUNTIME_CODEHASH` and then checks a calldata signature.
    /// @dev Convenience entry point when `verifier` is not a validated immutable; reverts with `InvalidVerifierCodehash`
    ///      if `verifier` does not hold the pinned runtime bytecode.
    function verifyChecked(
        address verifier,
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) internal view returns (bool) {
        return verify(requireValidVerifier(verifier), pk, message, sig);
    }

    /// @notice Verifies a 6772-byte signature in memory for a 40-byte message under a 40-byte public key.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanSphincsDeployer`);
    ///      this pure helper does not check `verifier.codehash`.
    function verifyMemory(
        ILeanSphincs verifier,
        bytes memory pk,
        bytes memory message,
        bytes memory sig
    ) internal pure returns (bool) {
        if (pk.length != PUBLIC_KEY_BYTES || message.length != MESSAGE_BYTES || sig.length != SIGNATURE_BYTES) {
            return false;
        }
        return verifier.verify(pk, message, sig);
    }

    /// @notice Verifies `verifier.codehash == RUNTIME_CODEHASH` and then checks a memory signature.
    /// @dev Convenience entry point when `verifier` is not a validated immutable; reverts with `InvalidVerifierCodehash`
    ///      if `verifier` does not hold the pinned runtime bytecode.
    function verifyMemoryChecked(
        address verifier,
        bytes memory pk,
        bytes memory message,
        bytes memory sig
    ) internal view returns (bool) {
        return verifyMemory(requireValidVerifier(verifier), pk, message, sig);
    }
}
