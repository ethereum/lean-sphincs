module

public import Proof.VcvModel.RandomPermutationModel

/-!
# A signature scheme (VCVio internal formulation)
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.VcvModel

/-- A signature scheme over the VCVio model's oracles. -/
structure SignatureScheme (Seed PublicKey SecretKey Message Signature : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → Message → OracleComp RandomPermutationOracles (Option Signature)
  verify : PublicKey → Message → Signature → OracleComp RandomPermutationOracles Bool

end leanSphincs.VcvModel

end
