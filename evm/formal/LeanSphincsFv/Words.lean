module

public import LeanSphincsFv.Dispatch

/-!
# The words of a call, as the code computes them

- The words the body reads from the calldata, and the digest of the message.
- The fields the code takes from the digest: the tree and leaf of the hypertree, and the FORS
  indices.
- The addresses of FIPS 205 that the code builds, as words whose bytes from 10 to 32 are the
  address, after the last 10 bytes of `P`.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm

variable {fork : Fork}

/-! ## Words of the calldata -/

/-- The word at `R`: `R`, then the first 12 bytes of the FORS openings. -/
abbrev rRaw (message : Message fork) : U256 := loadWord message.calldata 0x144 32

/-- The word at `P`: `P`, then the first 12 bytes of the root. -/
abbrev pRaw (message : Message fork) : U256 := loadWord message.calldata 0x84 32

/-- The word at the root: the root, then 12 bytes of padding. -/
abbrev rootRaw (message : Message fork) : U256 := loadWord message.calldata 0x98 32

/-- The first 32 bytes of the message. -/
abbrev m0Word (message : Message fork) : U256 := loadWord message.calldata 0xe4 32

/-- The word of the last 8 bytes of the message, then their padding. -/
abbrev m1Raw (message : Message fork) : U256 := loadWord message.calldata 0x104 32

/-! ## The digest -/

/-- The word stored at 0x3c: its first 20 bytes are the frame, 0x00 and 18, then the context. -/
abbrev FRAMEW : U256 :=
  0x126c65616e535048494e43533a3136302d7631000000000000000000000000#256

/-- The 120 bytes of the digest: `R`, `P`, the root, the frame and the message. -/
def preimage (R P root m0 m1 : U256) : ByteArray :=
  memoryReadBytes (wordBytes R) 0 20 ++ (memoryReadBytes (wordBytes P) 0 20 ++
    (memoryReadBytes (wordBytes root) 0 20 ++ (memoryReadBytes (wordBytes FRAMEW) 0 20 ++
      (wordBytes m0 ++ memoryReadBytes (wordBytes m1) 0 8))))

/-- The digest of a call: the hash of its preimage. -/
abbrev hmsgW (message : Message fork) : U256 :=
  keccak (preimage (rRaw message) (pRaw message) (rootRaw message) (m0Word message)
    (m1Raw message))

/-! ## The fields of the digest and the addresses -/

/-- The last 10 bytes of `P`, in the 10 high bytes of a word. -/
abbrev tailW (message : Message fork) : U256 :=
  bitwiseShl 176#256 (bitwiseShr 96#256 (pRaw message))

/-- The tree of the bottom layer: 25 bits of the digest. -/
abbrev treeW (message : Message fork) : U256 :=
  bitwiseAnd 33554431#256 (bitwiseShr 48#256 (hmsgW message))

/-- The leaf of the bottom layer: 5 bits of the digest. -/
abbrev leaf0W (message : Message fork) : U256 :=
  bitwiseAnd 31#256 (bitwiseShr 40#256 (hmsgW message))

/-- The address word of layer 0, at its tree. -/
abbrev lay0W (message : Message fork) : U256 :=
  bitwiseOr (tailW message) (bitwiseShl 104#256 (treeW message))

/-- The address word of the key pair of layer 0. -/
abbrev kp0W (message : Message fork) : U256 :=
  bitwiseOr (lay0W message) (bitwiseShl 64#256 (leaf0W message))

/-- The address word of the FORS key. -/
abbrev rootsAdrsW (message : Message fork) : U256 :=
  bitwiseOr 316912650057057350374175801344#256 (kp0W message)

/-- The address word of the FORS trees, without their height and index. -/
abbrev forsBaseW (message : Message fork) : U256 :=
  bitwiseOr 237684487542793012780631851008#256 (kp0W message)

/-- The first 10 bytes of `P`, as the code keeps them in memory. -/
abbrev P10 (P : U256) : ByteArray := memoryReadBytes (wordBytes P) 0 10

/-- The first 10 bytes of `P` are 10 bytes. -/
theorem size_P10 (P : U256) : (P10 P).size = 10 :=
  size_memoryReadBytes (by rw [size_wordBytes]; omega)

end LeanSphincsFv
