module

public import Comparison.EthBuffer
public import Proof.Evm.Bytes

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec
open EthLib.Execution.Evm (bufferBytes wordBytes)
open EthLib.Base.ByteOrder (ofBE toBE)

theorem ofBE_eq (bs : List UInt8) : ofBE bs = Spec.toNat bs :=
  EthLib.Base.ByteOrder.ofBE_eq_foldl bs

private theorem pack (n x : Nat) (l : List UInt8) :
    EthLib.Base.ByteOrder.toBE.go n x l = be n x ++ l := by
  induction n generalizing x l with
  | zero => rfl
  | succ n ih => rw [EthLib.Base.ByteOrder.toBE.go, ih, be_succ, List.append_assoc]; rfl

theorem wordBytes_eq (w : Wd) : (wordBytes w).data.toList = bytes w := by
  simp [wordBytes, EthLib.Base.U256.toBeBytes, toBE, pack, bytes]

theorem buffer_eq (bs : List UInt8) (i n : Nat) :
    (bufferBytes ⟨bs.toArray⟩ i n).data.toList = slice bs i n := by
  exact bufferRead_eq ⟨bs.toArray⟩ i n

end Comparison.Eth
