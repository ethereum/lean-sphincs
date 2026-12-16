module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

theorem return_false (H : Hashes Id) (c : Input) (st : List Wd) (m : Mem) (room : st.length ≤ 32) :
    Done H c 0x3b0a st m (.ret (answer false)) 13 := by
  have b : Body H c 0x3b0a st m 0x3b12 243 (0 :: 32 :: st) (store m 0 0) 13 :=
    body (ops := Listing.b3b0a.ops) (top := 32) rfl (by change st.length + 6 ≤ 1024; omega) rfl (by decide)
  have mem : store m 0 0 0 32 = answer false := by
    change [] ++ (bytes 0).take 32 ++ [] = bytes 0
    simp [List.take_of_length_le (length_bytes _).le]
  rw [← mem]
  exact Done.ret b (by decide)

end leanSphincs.Evm.Geas
