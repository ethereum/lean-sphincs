// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanSphincs} from "../src/LeanSphincs.sol";

/// Calldata that the ABI decoder rejects reverts. Each case is the 196-byte call with an empty signature, which the
/// verifier decodes and answers false, changed in one place.
contract LeanSphincsAbiTest {
    LeanSphincs private immutable verifier = new LeanSphincs();

    function testEmptySignatureReturnsFalse() public view {
        (bool success, bytes memory output) = address(verifier).staticcall(emptyCall());
        require(success && output.length == 32 && !abi.decode(output, (bool)), "the base call does not return false");
    }

    function testSelectorAloneReverts() public view {
        reverts(abi.encodePacked(LeanSphincs.verify.selector));
    }

    function testTruncatedCallReverts() public view {
        bytes memory data = emptyCall();
        assembly {
            mstore(data, sub(mload(data), 1))
        }
        reverts(data);
    }

    function testSignatureLengthPastCalldataReverts() public view {
        bytes memory data = emptyCall();
        data[data.length - 1] = 0x01; // the length word, the last word of the call: one byte declared, none sent
        reverts(data);
    }

    function testSignatureOffsetPastCalldataReverts() public view {
        bytes memory data = emptyCall();
        data[4 + 4 * 32 + 31] = 0xc0; // the offset word: one word further on, past the end of the call
        reverts(data);
    }

    function emptyCall() private view returns (bytes memory data) {
        data = abi.encodeCall(verifier.verify, (bytes32(0), bytes32(0), bytes32(0), bytes32(0), new bytes(0)));
        require(data.length == 196, "unexpected calldata length");
    }

    function reverts(bytes memory data) private view {
        (bool success,) = address(verifier).staticcall(data);
        require(!success, "calldata that the ABI decoder rejects does not revert");
    }
}
