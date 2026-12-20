module

public import LeanSphincsFv.Supported
public import EthLib.Cryptography.Hash.Keccak

/-!
# The sizes and the Keccak-256 digests of the runtime and of the initcode

- The runtime has 10,362 bytes and the initcode 10,380: the 18 bytes of the constructor, then the
  runtime.
- The Keccak-256 digest of the runtime is `RUNTIME_CODEHASH` of `evm/src/LeanSphincs.sol`, the
  `EXTCODEHASH` of the deployed verifier.
- The kernel checks each digest, evaluating `keccak256` itself, so no `native_decide` is used.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak

/-- A lane of a code stored as a number is eight shifts of the number.

Read through a list, each byte costs the kernel a walk from the start of the code. Each shift
costs one step. -/
theorem laneAt_ofNat (n size : Nat) :
    Internal.laneAt (NatCode.ofNat n size) = fun i =>
      (NatCode.natByte n size i).toUInt64 |||
      (NatCode.natByte n size (i + 1)).toUInt64 <<< 8 |||
      (NatCode.natByte n size (i + 2)).toUInt64 <<< 16 |||
      (NatCode.natByte n size (i + 3)).toUInt64 <<< 24 |||
      (NatCode.natByte n size (i + 4)).toUInt64 <<< 32 |||
      (NatCode.natByte n size (i + 5)).toUInt64 <<< 40 |||
      (NatCode.natByte n size (i + 6)).toUInt64 <<< 48 |||
      (NatCode.natByte n size (i + 7)).toUInt64 <<< 56 := by
  funext i
  simp only [Internal.laneAt, NatCode.byteAtOrZero_ofNat]

/-- Keccak-256 of a code stored as a number, as the sponge over the lanes of the number. -/
theorem keccak256_ofNat (n size : Nat) :
    keccak256 (NatCode.ofNat n size) =
      Lanes4.bytes (Internal.keccak256Read (m := Id) (fun S => pure (keccakF S)) size
        (Internal.laneAt (NatCode.ofNat n size))) := by
  rw [EthLib.Cryptography.Hash.Keccak.keccak256, keccak256With, keccak256ToLanesWith,
    NatCode.size_ofNat]
  rfl

/-- The runtime has 10,362 bytes. -/
theorem CODE_size : CODE.size = 10362 := NatCode.size_ofNat _ _

/-- The initcode has 10,380 bytes. -/
theorem INITCODE_size : INITCODE.size = 10380 := NatCode.size_ofNat _ _

/-- The Keccak-256 digest of the runtime, `RUNTIME_CODEHASH`:
`0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba`. -/
theorem CODE_keccak256 :
    (keccak256 CODE).toList =
      [0x7f, 0x4f, 0x01, 0x06, 0x47, 0x48, 0xf9, 0x15,
       0xda, 0x5d, 0x27, 0x61, 0x16, 0x2d, 0x08, 0x99,
       0xc9, 0x0e, 0x50, 0xe4, 0x07, 0x16, 0x30, 0xbe,
       0x24, 0xcd, 0xe7, 0xe2, 0x20, 0x03, 0x75, 0xba] := by
  rw [CODE, keccak256_ofNat, laneAt_ofNat]
  decide +kernel

/-- The Keccak-256 digest of the initcode:
`0x9fcb03c933fd8ac29bfe772c8a364251a62022f2e58598d7fc67d029854a058c`. -/
theorem INITCODE_keccak256 :
    (keccak256 INITCODE).toList =
      [0x9f, 0xcb, 0x03, 0xc9, 0x33, 0xfd, 0x8a, 0xc2,
       0x9b, 0xfe, 0x77, 0x2c, 0x8a, 0x36, 0x42, 0x51,
       0xa6, 0x20, 0x22, 0xf2, 0xe5, 0x85, 0x98, 0xd7,
       0xfc, 0x67, 0xd0, 0x29, 0x85, 0x4a, 0x05, 0x8c] := by
  rw [INITCODE, keccak256_ofNat, laneAt_ofNat]
  decide +kernel

end LeanSphincsFv
