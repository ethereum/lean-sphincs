module

public import Proof.Evm.Frame

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-- A bytecode image is a contiguous sequence of blocks up to the INVALID
before solc's metadata. In particular no PUSH immediate can be a jump target. -/
def wellFormed (b : Block) : Bool :=
  b.ops.all (fun o => o.tag < 256 && ! ([86,87,243,253,254].contains o.tag) && o.imm < 256^o.width) &&
    [86,87,243,253,254].contains b.exit

def Encodes (xs : List Segment) (raw : Bytes) : Prop :=
  (xs.all fun s => wellFormed s.block) = true ∧
    (xs.getLast?.map (fun s => s.block.exit)) = some 254 ∧
    ∃ metadata : Bytes, raw = xs.flatMap (fun s => s.block.encode) ++ metadata

set_option maxRecDepth 4096 in
theorem runtime_encoded : Encodes image runtime := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold runtime
  exact ⟨_, rfl⟩

/-- The gas here is gas available on entry to the call frame, not transaction gas. -/
def Returns (xs : List Segment) (H : Hashes Id) (c : Input) (gas : ℕ) (out : Bytes) : Prop :=
  ∃ cap credit, credit + memCost cap ≤ gas ∧ Runs (assemble xs) H c cap out 0 [] zero credit

namespace Runs

variable {code : Program} {H : Hashes Id} {c : Input} {cap cap' pc gas gas' : ℕ}
  {st : List Wd} {μ : Mem} {out out' : Bytes}

private theorem bodies {b b' : Block} {xs ys : List Wd} {m n : Mem} {fee top fee' top' : ℕ}
    (a : Body code H c cap pc st μ b xs m fee top)
    (a' : Body code H c cap' pc st μ b' ys n fee' top') :
    b = b' ∧ xs = ys ∧ m = n := by
  have e := Option.some.inj (a.fetch.symm.trans a'.fetch)
  subst b'
  have h := Option.some.inj (a.exec.symm.trans a'.exec)
  cases h
  exact ⟨rfl,rfl,rfl⟩

theorem deterministic (run : Runs code H c cap out pc st μ gas)
    (run' : Runs code H c cap' out' pc st μ gas') : out = out' := by
  induction run generalizing gas' with
  | jump body exit _ _ _ ih =>
    cases run' with
    | jump body' _ _ _ k =>
      obtain ⟨rfl,h,rfl⟩ := bodies body body'
      cases h
      exact ih k
    | branch body' exit' _ _ _ | ret body' exit' _ _ _ =>
      obtain ⟨rfl,_,_⟩ := bodies body body'
      rw [exit] at exit'
      contradiction
  | branch body exit _ _ _ ih =>
    cases run' with
    | branch body' _ _ _ k =>
      obtain ⟨rfl,h,rfl⟩ := bodies body body'
      cases h
      exact ih k
    | jump body' exit' _ _ _ | ret body' exit' _ _ _ =>
      obtain ⟨rfl,_,_⟩ := bodies body body'
      rw [exit] at exit'
      contradiction
  | ret body exit _ _ result =>
    cases run' with
    | ret body' _ _ _ result' =>
      obtain ⟨rfl,h,rfl⟩ := bodies body body'
      cases h
      exact result.symm.trans result'
    | jump body' exit' _ _ _ | branch body' exit' _ _ _ =>
      obtain ⟨rfl,_,_⟩ := bodies body body'
      rw [exit] at exit'
      contradiction

end Runs

theorem Returns.unique {xs : List Segment} {H : Hashes Id} {c : Input} {gas gas' : ℕ}
    {out out' : Bytes} (h : Returns xs H c gas out) (h' : Returns xs H c gas' out') : out = out' := by
  obtain ⟨_, _, _, run⟩ := h
  obtain ⟨_, _, _, run'⟩ := h'
  exact run.deterministic run'

end leanSphincs.Evm
