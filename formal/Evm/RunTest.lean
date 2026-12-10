import Evm.Contract
import Tests.Spec

open leanSphincs leanSphincs.Evm

def kec (d : Evm.Bytes) : Evm.Bytes := Keccak.digestBytes (Keccak.keccak256 d)

def runOn (pk m sig : Evm.Bytes) (off : ℕ := 0) : Option Evm.Bytes :=
  let cd := List.replicate off 7 ++ sig ++ List.replicate 40 9
  run contract ⟨kec, cd⟩
    [ofBytes (pk.take 18 ++ List.replicate 14 0), ofBytes (pk.drop 18 ++ List.replicate 14 0), ofBytes (m.take 32),
     ofBytes (m.drop 32 ++ List.replicate 28 0), BitVec.ofNat 256 off, BitVec.ofNat 256 sig.length]

/-! The parsed contract, run with real Keccak-256 on the test vector of `Tests/Spec.lean`: it accepts the
signature (also at another calldata offset), and rejects a changed signature or message. -/

#guard runOn Tests.Spec.publicKey Tests.Spec.message Tests.Spec.signature == some (Word.bytes 1)
#guard runOn Tests.Spec.publicKey Tests.Spec.message Tests.Spec.signature 100 == some (Word.bytes 1)
#guard runOn Tests.Spec.publicKey Tests.Spec.message (Tests.Spec.signature.set 100 0) == some (Word.bytes 0)
#guard runOn Tests.Spec.publicKey (Tests.Spec.message.set 0 1) Tests.Spec.signature == some (Word.bytes 0)
