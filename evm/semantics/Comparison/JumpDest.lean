module

public import Comparison.Decode

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

private theorem at_append {bs : Bytes} {pc : Nat} {a b : Bytes} (h : At bs pc (a ++ b)) :
    At bs pc a ∧ At bs (pc + a.length) b := by
  obtain ⟨rest, h⟩ := h
  refine ⟨⟨b ++ rest, by rw [h, List.append_assoc]⟩, ⟨rest, ?_⟩⟩
  rw [← List.drop_drop, h, List.append_assoc, List.drop_left]

/-- Walk back from a segment entry through the instruction boundaries of every
preceding well-formed block. Each backend supplies its opcode-width calculation
and what the scan does when it reaches the target. -/
theorem scan {bs : Bytes} {n : Nat} {xs : List Segment} (enc : Encodes xs bs)
    (dest : Dest (assemble xs) n) (P : Nat → Prop)
    (hit : ∀ h : n < (ByteArray.mk bs.toArray).size, (ByteArray.mk bs.toArray)[n] = 91 → P n)
    (pass : ∀ {o : Op} {pc : Nat}, o.tag < 256 → At bs pc o.encode →
      pc + o.encode.length ≤ n → P (pc + o.encode.length) → P pc) : P 0 := by
  have ops {os : List Op} {pc : Nat} (ht : ∀ o ∈ os, o.tag < 256)
      (hat : At bs pc (os.flatMap Op.encode)) (le : pc + (os.flatMap Op.encode).length ≤ n)
      (h : P (pc + (os.flatMap Op.encode).length)) : P pc := by
    induction os generalizing pc with
    | nil => exact h
    | cons o os ih =>
      rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc] at le h
      rw [List.flatMap_cons] at hat
      obtain ⟨a, b⟩ := at_append hat
      apply pass (ht o List.mem_cons_self) a (by omega)
      exact ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) b le h
  have block {b : Block} {pc : Nat} (good : wellFormed b = true)
      (hat : At bs pc b.encode) (le : pc + b.encode.length ≤ n) (h : P (pc + b.encode.length)) :
      P pc := by
    have ⟨hops, hexit⟩ := Bool.and_eq_true_iff.mp good
    have hx : b.exit = 86 ∨ b.exit = 87 ∨ b.exit = 243 ∨ b.exit = 253 ∨ b.exit = 254 := by
      simpa using hexit
    have ex : b.encode = (b.ops ++ [(⟨b.exit, 0⟩ : Op)]).flatMap Op.encode := by
      have w : (⟨b.exit, 0⟩ : Op).width = 0 := by
        rcases hx with h | h | h | h | h <;> simp [Op.width, h]
      simp [Block.encode, Op.encode, w, be]
    rw [ex] at hat h le
    refine ops (fun o m => ?_) hat le h
    rcases List.mem_append.mp m with m | m
    · have := List.all_eq_true.mp hops o m
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1
    · simp only [List.mem_singleton] at m
      subst m
      change b.exit < 256
      omega
  obtain ⟨ok, -, md, code⟩ := enc
  have walk {segs : List Segment} {pc d : Nat} (pos : pc + d = n)
      (good : (segs.all fun s => wellFormed s.block) = true)
      (loc : At bs pc (segs.flatMap fun s => s.block.encode)) (target : Dest (assemble segs) d) : P pc := by
    induction segs generalizing pc d with
    | nil => obtain ⟨_, eq, _⟩ := target; contradiction
    | cons s ss ih =>
      obtain ⟨b, hb, first⟩ := target
      rw [List.flatMap_cons] at loc
      obtain ⟨here, later⟩ := at_append loc
      rw [assemble] at hb
      split at hb
      · subst d
        simp only [Nat.add_zero] at pos
        subst pc
        cases hb
        obtain ⟨os, eq⟩ := List.head?_eq_some_iff.mp first
        rw [Block.encode, eq, List.flatMap_cons, List.append_assoc] at here
        obtain ⟨lt, byte⟩ := read_tag (a := ByteArray.mk bs.toArray) rfl (at_append here).1
        exact hit lt byte
      split at hb
      · contradiction
      · have g := Bool.and_eq_true_iff.mp good
        apply block g.1 here (by rw [s.checked]; omega)
        exact ih (d := d - s.size) (by rw [s.checked]; omega) g.2 later ⟨b, hb, first⟩
  exact walk (Nat.zero_add _) ok ⟨md, by rwa [List.drop_zero]⟩ dest

end Comparison.Bridge
