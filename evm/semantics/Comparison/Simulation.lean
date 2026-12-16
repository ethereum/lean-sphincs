module

public import Comparison.Bridge
public import Proof.Evm.Reject

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

/-- Only the instructions in the executable prefix, not solc metadata. -/
def Supported (k : Nat) : Prop :=
  k ∈ [1,2,3,16,17,18,20,21,22,23,26,27,28,52,54,80,91] ∨
  (95 ≤ k ∧ k ≤ 159) ∨ k ∈ [32,53,55,82]

instance (k : Nat) : Decidable (Supported k) := by unfold Supported; infer_instance

set_option maxRecDepth 4096 in
theorem supported : (image.all fun s => s.block.ops.all fun o => decide (Supported o.tag)) = true := by
  decide +kernel

private theorem locate {xs : List Segment} {pc : Nat} {b : Block}
    (h : assemble xs pc = some b) (tail : Bytes) :
    (∃ s ∈ xs, s.block = b) ∧ At (xs.flatMap (fun s => s.block.encode) ++ tail) pc b.encode := by
  induction xs generalizing pc with
  | nil => contradiction
  | cons s ss ih =>
    rw [assemble] at h
    split at h
    · subst pc
      cases h
      exact ⟨⟨s, by simp, rfl⟩, _, by rw [List.flatMap_cons, List.append_assoc, List.drop_zero]⟩
    split at h
    · contradiction
    · rename_i le
      obtain ⟨⟨t, ht, eq⟩, pos⟩ := ih h
      refine ⟨⟨t, List.mem_cons_of_mem _ ht, eq⟩, ?_⟩
      unfold At
      rw [List.flatMap_cons, List.append_assoc, List.drop_append,
        List.drop_eq_nil_of_le (show s.block.encode.length ≤ pc by rw [s.checked]; omega),
        List.nil_append, s.checked]
      exact pos

theorem fetch {pc : Nat} {b : Block} (h : assemble image pc = some b) :
    At runtime pc b.encode ∧ ∀ o ∈ b.ops, Valid o ∧ Supported o.tag := by
  obtain ⟨ok, _, suffix, eq⟩ := runtime_encoded
  obtain ⟨⟨s, hs, rfl⟩, pos⟩ := locate h suffix
  refine ⟨eq.symm ▸ pos, fun o ho => ?_⟩
  have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s hs)).1
  have valid := List.all_eq_true.mp good o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  exact ⟨⟨valid.1.1, valid.2⟩,
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp supported s hs) o ho)⟩

def Grows (s t : State) :=
  s.cost ≤ t.cost ∧ s.top ≤ t.top ∧ t.stk.length ≤ s.stk.length + 1

private theorem either {p : Prop} [Decidable p] {a b : Option State} {t : State}
    (h : (if p then a else b) = some t) : a = some t ∨ b = some t := by
  split at h <;> simp [h]

theorem grows {s t : State} {H : Hashes Id} {c : Input} {o : Op}
    (h : step H c s o = some t) : Grows s t := by
  simp only [step, swap, bind, pure] at h
  iterate 5
    obtain h | h := either h
    swap
  cases hs : s.stk
  · rw [hs] at h; contradiction
  rename_i x xs
  rw [hs] at h
  dsimp only at h
  iterate 4
    obtain h | h := either h
    swap
  cases ht : xs
  · rw [ht] at h; contradiction
  rename_i y ys
  rw [ht] at h
  dsimp only at h
  obtain h | h := either h
  swap
  obtain h | h := either h
  cases hu : ys
  · rw [hu] at h; contradiction
  rw [hu] at h
  dsimp only at h
  swap
  obtain h | h := either h
  all_goals
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    first
    | obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := h
    | obtain ⟨_, _, rfl⟩ := h
    simp [Grows, touch, *]
  all_goals first | omega | split <;> omega

theorem monotone {H : Hashes Id} {c : Input} {ops : List Op} {s t : State}
    (h : ops.foldlM (step H c) s = some t) : s.cost ≤ t.cost ∧ s.top ≤ t.top := by
  induction ops generalizing s with
  | nil => cases h; exact ⟨le_rfl, le_rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, ht⟩ := h
    have inc := grows hu
    exact ⟨inc.1.trans (ih ht).1, inc.2.1.trans (ih ht).2⟩

structure SoundAt {α : Type} (p : Program) (M : Model α) : Prop where
  normal : ∀ o, Supported o.tag → NormalAt p M o
  jump : JumpAt p M
  branch : BranchAt p M
  ret : ReturnAt p M
  weaken : ∀ {c cap pc xs m g g' e}, g' ≤ g → M.rep c cap pc xs m g e → M.rep c cap pc xs m g' e

abbrev Sound {α : Type} (M : Model α) := SoundAt .solidity M

variable {α : Type} {M : Model α} {cap pc g : Nat} {c : Input} {out : Bytes}

inductive Executes (M : Model α) (out : Bytes) : α → Prop where
  | last {e} : M.finish e out → Executes M out e
  | next {e f} : M.move e f → Executes M out f → Executes M out e

/-- Some moves of `M` lead to a frame where `stop` holds. -/
inductive Halts (M : Model α) (stop : α → Prop) : α → Prop where
  | last {e} : stop e → Halts M stop e
  | next {e f} : M.move e f → Halts M stop f → Halts M stop e

/-- `REVERT(0, 0)` leads to `stop`, the model's empty revert. -/
def RevertAt (p : Program) (M : Model α) (stop : α → Prop) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {xs : List Wd} {m : Mem} {e : α},
    At p.code pc [253] → M.rep c cap pc (0 :: 0 :: xs) m g e → stop e

abbrev Revert (M : Model α) := RevertAt .solidity M

theorem straight (a : Sound M) {Q : α → Prop} (back : ∀ {e f}, M.move e f → Q f → Q e)
    {ops : List Op} {s t : State} {suffix : Bytes} {e : α}
    (loc : At runtime pc (ops.flatMap Op.encode ++ suffix))
    (valid : ∀ o ∈ ops, Valid o ∧ Supported o.tag)
    (depth : s.stk.length + ops.length ≤ 1024)
    (exec : ops.foldlM (step M.hashes c) s = some t) (fits : t.top ≤ cap) (paid : t.cost ≤ g)
    (rep : M.rep c cap pc s.stk s.mem (g-s.cost) e)
    (k : ∀ f, M.rep c cap (pc + (ops.flatMap Op.encode).length) t.stk t.mem (g-t.cost) f → Q f) :
    Q e := by
  induction ops generalizing pc s e with
  | nil => cases exec; exact k e rep
  | cons o os ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at exec
    obtain ⟨u, hu, ht⟩ := exec
    have inc := (grows hu).2.2
    rw [List.length_cons] at depth
    obtain ⟨tail, loc⟩ := loc
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc] at loc
    have v := valid o List.mem_cons_self
    have mono := monotone ht
    obtain ⟨f, mv, hf⟩ := a.normal o v.2 v.1 ⟨_, loc⟩ (by omega) hu (mono.2.trans fits)
      (mono.1.trans paid) rep
    apply back mv
    refine ih ⟨tail, ?_⟩ (fun x hx => valid x (List.mem_cons_of_mem _ hx)) (by omega) ht hf ?_
    · rw [← List.drop_drop, loc, List.drop_left, List.append_assoc]
    · rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc] at k
      exact k

theorem block_run (a : Sound M) {Q : α → Prop} (back : ∀ {e f}, M.move e f → Q f → Q e)
    {st xs : List Wd} {m u : Mem} {b : Block}
    {fee top : Nat} {e : α} (body : Body (assemble image) M.hashes c cap pc st m b xs u fee top)
    (paid : fee ≤ g) (rep : M.rep c cap pc st m g e)
    (k : ∀ f pos, At runtime pos [UInt8.ofNat b.exit] → pos+1 = pc+b.encode.length →
      M.rep c cap pos xs u (g-fee) f → Q f) : Q e := by
  obtain ⟨loc, ok⟩ := fetch body.fetch
  refine straight a back loc ok body.depth body.exec body.fits paid rep (fun f hf => k f _ ?_ ?_ hf)
  · obtain ⟨tail, h⟩ := loc
    refine ⟨tail, ?_⟩
    rw [← List.drop_drop, h, Block.encode, List.append_assoc, List.drop_left]
  · simp [Block.encode, Nat.add_assoc]

theorem simulate (a : Sound M) {st : List Wd} {m : Mem} {e : α}
    (run : Runs (assemble image) M.hashes c cap out pc st m g) (rep : M.rep c cap pc st m g e) :
    Executes M out e := by
  induction run generalizing e with
  | jump body exit dest paid _ ih =>
    refine block_run a Executes.next body (by omega) rep ?_
    intro f pos loc _ hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := a.jump loc dest (by omega) hf
    exact .next mv (ih (a.weaken (by omega) rep'))
  | branch body exit dest paid _ ih =>
    refine block_run a Executes.next body (by omega) rep ?_
    intro f pos loc next hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := a.branch loc dest (by omega) hf
    rw [next] at rep'
    exact .next mv (ih (a.weaken (by omega) rep'))
  | ret body exit fits paid res =>
    refine block_run a Executes.next body paid rep ?_
    intro f pos loc _ hf
    rw [exit] at loc
    rw [← res]
    exact .last (a.ret loc fits hf)

/-- A local rejection is an empty revert of the model, from every frame related to its start. -/
theorem reject {stop : α → Prop} (a : Sound M) (rev : Revert M stop) {st : List Wd} {m : Mem}
    {e : α} (run : Rejects M.hashes c pc st m g) (rep : M.rep c 950 pc st m g e) :
    Halts M stop e := by
  induction run generalizing e with
  | branch body exit dest paid _ ih =>
    refine block_run a Halts.next body (by omega) rep ?_
    intro f pos loc next hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := a.branch loc dest (by omega) hf
    rw [next] at rep'
    exact .next mv (ih (a.weaken (by omega) rep'))
  | revert body exit paid =>
    refine block_run a Halts.next body paid rep ?_
    intro f pos loc _ hf
    rw [exit] at loc
    exact .last (rev loc hf)

end Comparison.Bridge
