module

public import Proof.Evm.Execution

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-- ABI dispatcher failures follow conditional branches to `REVERT(0,0)`,
not the verifier's successful `RETURN` of a false word. -/
inductive Rejects (H : Hashes Id) (c : Input) : ℕ → List Wd → Mem → ℕ → Prop where
  | branch {pc st m gas b xs u fee top d v rest}
    (body : Body program H c 950 pc st m b (d :: v :: xs) u fee top)
    (exit : b.exit = 87) (dest : v ≠ 0 → Dest program d.toNat) (paid : fee+10+rest ≤ gas)
    (cont : Rejects H c (if v = 0 then pc + b.encode.length else d.toNat) xs u rest) :
    Rejects H c pc st m gas
  | revert {pc st m gas b xs u fee top}
    (body : Body program H c 950 pc st m b (0 :: 0 :: xs) u fee top)
    (exit : b.exit = 253) (paid : fee ≤ gas) : Rejects H c pc st m gas

variable {H : Hashes Id} {c : Input} {pc gas g : ℕ} {st : List Wd} {m : Mem}

theorem Rejects.more (h : Rejects H c pc st m gas) (le : gas ≤ g) : Rejects H c pc st m g := by
  cases h with
  | branch body exit dest paid cont => exact .branch body exit dest (paid.trans le) cont
  | revert body exit paid => exact .revert body exit (paid.trans le)

theorem Rejects.not_runs {out : Bytes} {cap : ℕ} (h : Rejects H c pc st m gas) :
    ¬ Runs program H c cap out pc st m g := by
  intro run
  induction h generalizing g with
  | branch body exit _ _ _ ih =>
    cases run with
    | branch body' _ _ _ k =>
      obtain ⟨rfl,e,rfl⟩ := Runs.bodies body body'
      cases e
      exact ih k
    | jump body' exit' _ _ _ | ret body' exit' _ _ _ =>
      obtain ⟨rfl,_,_⟩ := Runs.bodies body body'
      rw [exit] at exit'
      contradiction
  | revert body exit _ =>
    cases run with
    | jump body' exit' _ _ _ | branch body' exit' _ _ _ | ret body' exit' _ _ _ =>
      obtain ⟨rfl,_,_⟩ := Runs.bodies body body'
      rw [exit] at exit'
      contradiction

theorem Rejects.not_returns {out : Bytes} (h : Rejects H c 0 [] zero gas) :
    ¬ Returns image H c g out := by
  rintro ⟨_,_,_,run⟩
  exact h.not_runs run

end leanSphincs.Evm
