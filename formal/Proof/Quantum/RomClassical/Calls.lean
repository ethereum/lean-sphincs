module

public import Proof.Quantum.RomClassical.Fixed
public import Proof.Quantum.RomAverage.Internal

@[expose] public section

/-!
# The classical calls of the QROM game

A short Keccak-256 or SHAKE256 query at an address (`RomAverage.ShortSpec`) is asked of the QROM
game's digest, resp. expansion port, from the basis input `(a, 0)`, and its answer read from the
response register (`romCalls`). Against the oracle of `H`, `X` the port adds `H a`, resp. `X a`, so the
call reads `H a`, resp. `X a` (`romCalls_answer`): the answers of `RomAverage.answerImpl H X`
(`answerImpl_romAnswer`).

The tables are read by the proofs through `digestEquiv` and `expansionEquiv p`, the bit orders of
`Codec.romKeccak` and `Codec.romShake` (`keccakAt_eq`, `shakeAt_eq`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.RomClassical

open Spec QuantumBridge _root_.Quantum.Qrom Quantum.Codec _root_.leanSphincs.QuantumGame.Embedding
open Quantum.RomAverage (ShortSpec keccakAt shakeAt)

/-- The calls of the short ports: a digest query at `a` on the digest port, an expansion query at
`a` on the expansion port, each from the basis input `(a, 0)`, read from the response register. -/
def romCalls : Calls (romReg Address) ShortSpec where
  port
    | .inl _ => false
    | .inr _ => true
  enc
    | .inl a => ((a, 0) : Address × DigestResponse)
    | .inr a => ((a, 0) : Address × ExpansionResponse)
  dec
    | .inl _ => fun o ↦ (o : Address × DigestResponse).2
    | .inr _ => fun o ↦ (o : Address × ExpansionResponse).2

/-- The answers of the two tables to the short ports. -/
def romAnswer (H : Address → DigestResponse) (X : Address → ExpansionResponse) :
    (t : ShortSpec.Domain) → ShortSpec.Range t
  | .inl a => H a
  | .inr a => X a

theorem romCalls_answer (H : Address → DigestResponse) (X : Address → ExpansionResponse)
    (t : ShortSpec.Domain) :
    romCalls.dec t (romAct H X (romCalls.port t) (romCalls.enc t)) = romAnswer H X t := by
  rcases t with a | a
  · exact zero_add (H a)
  · exact zero_add (X a)

theorem answerImpl_romAnswer (H : Address → DigestResponse) (X : Address → ExpansionResponse) :
    answerImpl (romAnswer H X) = Quantum.RomAverage.answerImpl H X := by
  funext t
  rcases t with n | a | a <;> rfl

/-- The bit order of `Codec.romKeccak`: a digest register as a Keccak-256 output. -/
def digestEquiv : DigestResponse ≃ BitVec 256 := (bitsEquiv 256).symm

/-- The bit order of `Codec.romShake`: an expansion register as a SHAKE256 output. -/
def expansionEquiv (p : Profile) : ExpansionResponse ≃ @ShakeOutput p.params :=
  (bitsEquiv (8 * 20480)).symm.trans
    { toFun := fun v ↦ v.cast (shakeOutputBits_eq p).symm
      invFun := fun v ↦ v.cast (shakeOutputBits_eq p)
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp }

theorem keccakAt_eq (H : Address → DigestResponse) (x : HashInput) :
    keccakAt digestEquiv H x = romKeccak address H x :=
  rfl

theorem shakeAt_eq (p : Profile) (X : Address → ExpansionResponse) :
    @shakeAt p.params (expansionEquiv p) X = romShake address X p :=
  rfl

end leanSphincs.QuantumGame.RomClassical
