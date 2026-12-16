module

public import Comparison.Simulation
public import Proof.Geas.Step

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

structure GeasRules {α : Type} (M : Model α) (stop : α → Prop) : Prop where
  base : SoundAt .geas M
  extra : ∀ o, o.tag ∈ [24,81,83,88] → Extra M o
  revert : RevertAt .geas M stop

def Matches (ret : Bytes → Prop) (rev : Prop) (out : SmallStep.Halt) : Prop :=
  (rev ↔ out = .revert []) ∧ ∀ b, ret b ↔ out = .ret b

namespace GeasSim
open Geas (limit)

/-- All operations in the listing have rules. The only REVERT piece pushes two zeros. -/
private def checked (b : Geas.Piece) : Bool :=
  b.ops.all (fun o => decide (Supported o.tag ∨ o.tag ∈ [24,81,83,88])) &&
    (b.exit != 253 || b == Geas.Listing.b3b12)

private def check : Geas.Table → Bool
  | .leaf _ b => checked b
  | .fork _ l r => check l && check r

private theorem checked_listing : check Geas.listing = true := by decide +kernel

private theorem checked_get {t : Geas.Table} {pc : Nat} {b : Geas.Piece}
    (all : check t = true) (h : t.get pc = some b) : checked b = true := by
  induction t with
  | leaf p b' =>
    rw [Geas.Table.get] at h
    split at h
    · cases h; exact all
    · contradiction
  | fork cut l r il ir =>
    rw [check, Bool.and_eq_true] at all
    rw [Geas.Table.get] at h
    split at h
    · exact il all.1 h
    · exact ir all.2 h

private theorem reverts {H : Hashes Id} {c : Input} {pc next fee : Nat} {a n : Wd}
    {st xs : List Wd} {m u : Mem} (b : Geas.Body H c pc st m next 253 (a :: n :: xs) u fee) :
    a = 0 ∧ n = 0 := by
  obtain ⟨ops,top,fetch,_,run,_⟩ := b.run
  have h := (Bool.and_eq_true_iff.mp (checked_get checked_listing fetch)).2
  change (false || (Geas.Piece.mk ops 253 next == Geas.Listing.b3b12)) = true at h
  simp only [Bool.false_or, beq_iff_eq, Geas.Listing.b3b12, Geas.Piece.mk.injEq] at h
  rw [h.1] at run
  change some (State.mk (0 :: 0 :: st) m 5 0) = some _ at run
  cases run
  exact ⟨rfl,rfl⟩

variable {α : Type} {M : Model α} {stop : α → Prop} {c : Input} {pc g : Nat} {e : α}
  {xs ys : List Wd} {m u : Mem} {Q : α → Prop}

private theorem ops_run (r : GeasRules M stop) (back : ∀ {x y}, M.move x y → Q y → Q x)
    {ops : List Op} {s t : State} {tail : Bytes}
    (loc : Geas.deployed.drop pc = ops.flatMap Op.encode ++ tail)
    (form : Geas.formed pc ops = true) (known : ∀ o ∈ ops, Supported o.tag ∨ o.tag ∈ [24,81,83,88])
    (depth : s.stk.length + ops.length ≤ 1024)
    (exec : ops.foldlM (Geas.straight M.hashes c) s = some t) (fits : t.top ≤ limit) (paid : t.cost ≤ g)
    (rep : M.rep c limit pc s.stk s.mem (g-s.cost) e)
    (k : ∀ f, M.rep c limit (pc + (ops.flatMap Op.encode).length) t.stk t.mem (g-t.cost) f → Q f) :
    Q e := by
  induction ops generalizing pc s e with
  | nil => cases exec; exact k e rep
  | cons o os ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at exec
    obtain ⟨u, hu, ht⟩ := exec
    have mono := Geas.fold_mono ht
    obtain ⟨_,_,eq,inc⟩ := Geas.split_step hu
    have size : u.stk.length ≤ s.stk.length + 1 := by rw [eq]; exact inc
    rw [List.length_cons] at depth
    rw [List.flatMap_cons, List.append_assoc] at loc
    rw [Geas.formed, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at form
    have atpc : At Geas.deployed pc o.encode := ⟨_,loc⟩
    have move : ∃ f, M.move e f ∧ M.rep c limit (pc + o.encode.length) u.stk u.mem (g-u.cost) f := by
      by_cases extra : o.tag ∈ [24,81,83,88]
      · exact r.extra o extra (fun h => eq_of_beq (by simpa only [h, ite_true] using form.1.2))
          atpc (by omega) hu (mono.2.trans fits) (mono.1.trans paid) rep
      · have base := (known o List.mem_cons_self).resolve_right extra
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at extra
        have h := form.1.2
        rw [ite_eq_right extra.2.2.2, decide_eq_true_eq] at h
        have st : step M.hashes c s o = some u := by
          unfold Geas.straight at hu
          split at hu <;> first | exact hu | grind
        exact r.base.normal o base ⟨form.1.1.1,h⟩ atpc (by omega) st
          (mono.2.trans fits) (mono.1.trans paid) rep
    obtain ⟨f,mv,hf⟩ := move
    rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc] at k
    exact back mv (ih (SmallStep.drop_after loc) form.2 (fun x hx => known x (List.mem_cons_of_mem _ hx))
      (by omega) ht hf k)

private theorem piece (r : GeasRules M stop) (back : ∀ {x y}, M.move x y → Q y → Q x)
    {next exit fee : Nat} (b : Geas.Body M.hashes c pc xs m next exit ys u fee)
    (paid : fee ≤ g) (rep : M.rep c limit pc xs m g e)
    (k : ∀ f pos, (exit = 0 → pos = next) →
      (exit ≠ 0 → At Geas.deployed pos [UInt8.ofNat exit] ∧ pos+1 = next) →
      M.rep c limit pos ys u (g-fee) f → Q f) : Q e := by
  obtain ⟨ops,top,fetch,depth,exec,fits⟩ := b.run
  obtain ⟨form,len,tail,loc⟩ := Geas.layout.fetch fetch
  have known := (Bool.and_eq_true_iff.mp (checked_get checked_listing fetch)).1
  simp only [Geas.Piece.bytes, List.length_append, List.append_assoc] at loc len
  refine ops_run r back loc form (fun o ho => of_decide_eq_true (List.all_eq_true.mp known o ho))
    depth exec fits paid rep (fun f hf => k f _ ?_ ?_ hf)
  · intro h; simpa [h] using len
  · intro h
    rw [ite_eq_right h] at loc
    exact ⟨⟨_,SmallStep.drop_after loc⟩,by simpa [h,Nat.add_assoc] using len⟩

private theorem steps (r : GeasRules M stop) (back : ∀ {x y}, M.move x y → Q y → Q x)
    {next fee : Nat} (s : Geas.Steps M.hashes c pc xs m next ys u fee)
    (paid : fee ≤ g) (rep : M.rep c limit pc xs m g e)
    (k : ∀ f, M.rep c limit next ys u (g-fee) f → Q f) : Q e := by
  induction s generalizing e g with
  | refl => exact k _ rep
  | line b =>
    refine piece r back b paid rep ?_
    intro f pos endpc _ hf
    rw [endpc rfl] at hf
    exact k _ hf
  | jump b dst =>
    refine piece r back b (by omega) rep ?_
    intro f pos _ ex hf
    obtain ⟨_,mv,h⟩ := r.base.jump (ex (by decide)).1 dst (by omega) hf
    exact back mv (k _ (r.base.weaken (by omega) h))
  | branch b dst =>
    refine piece r back b (by omega) rep ?_
    intro f pos _ ex hf
    obtain ⟨loc,len⟩ := ex (by decide)
    obtain ⟨_,mv,h⟩ := r.base.branch loc dst (by omega) hf
    rw [len] at h
    exact back mv (k _ (r.base.weaken (by omega) h))
  | trans _ _ ih jh =>
    exact ih (by omega) rep fun _ hf => jh (by omega) hf fun _ hh => k _ (r.base.weaken (by omega) hh)
  | more _ _ ih => exact ih (by omega) rep fun _ hf => k _ (r.base.weaken (by omega) hf)

def Outcome (M : Model α) (stop : α → Prop) (out : SmallStep.Halt) (e : α) : Prop :=
  match out with
  | .ret b => Executes M b e
  | .revert b => b = [] ∧ Halts M stop e

private theorem back {out : SmallStep.Halt} {f : α} (mv : M.move e f)
    (h : Outcome M stop out f) : Outcome M stop out e := by
  cases out with
  | ret => exact Executes.next mv h
  | revert => exact ⟨h.1,.next mv h.2⟩

/-- Keep an arbitrary reserve through the entire execution, including early
exits. At RETURN and REVERT the backend receives the reserve as gas credit. -/
theorem doneWith (r : GeasRules M stop) (reserve : Nat) (post : SmallStep.Halt → α → Prop)
    (next : ∀ {x y out}, M.move x y → post out y → post out x)
    (ret : ∀ {pos} {a n : Wd} {st mem f}, At Geas.deployed pos [243] →
      a.toNat + n.toNat ≤ limit → M.rep c limit pos (a :: n :: st) mem reserve f →
      post (.ret (mem a.toNat n.toNat)) f)
    (rev : ∀ {pos st mem f}, At Geas.deployed pos [253] →
      M.rep c limit pos (0 :: 0 :: st) mem reserve f → post (.revert []) f)
    {out : SmallStep.Halt} (h : Geas.Done M.hashes c pc xs m out g)
    (full : Geas.Full m) (rep : M.rep c limit pc xs m (g + reserve) e) : post out e := by
  induction h generalizing e with
  | ret b fit =>
    refine piece r next b (by omega) rep ?_
    intro f pos _ ex hf
    exact ret (ex (by decide)).1 fit (r.base.weaken (by omega) hf)
  | revert b _ =>
    obtain ⟨rfl,rfl⟩ := reverts b
    rw [List.eq_nil_of_length_eq_zero (b.full full (0 : Wd).toNat (0 : Wd).toNat)]
    refine piece r next b (by omega) rep ?_
    intro f pos _ ex hf
    exact rev (ex (by decide)).1 (r.base.weaken (by omega) hf)
  | pre s _ ih =>
    exact steps r next s (by omega) rep fun _ hf => ih (s.full full) (r.base.weaken (by omega) hf)
  | more _ le ih => exact ih full (r.base.weaken (Nat.add_le_add_right le _) rep)

theorem done (r : GeasRules M stop) {out : SmallStep.Halt} (h : Geas.Done M.hashes c pc xs m out g)
    (full : Geas.Full m) (rep : M.rep c limit pc xs m g e) : Outcome M stop out e :=
  doneWith r 0 (Outcome M stop) back
    (fun loc fits hf => Executes.last (r.base.ret loc (.inr fits) hf))
    (fun loc hf => ⟨rfl, Halts.last (r.revert loc hf)⟩) h full rep

end GeasSim

theorem geas_simulate {α : Type} {M : Model α} {stop : α → Prop} (rules : GeasRules M stop)
    {c : Input} {e : α} {out : SmallStep.Halt} (run : Geas.Done M.hashes c 0 [] zero out 76378)
    (init : M.rep c Geas.limit 0 [] zero 76378 e) : GeasSim.Outcome M stop out e :=
  GeasSim.done rules run Geas.full_zero init

end Comparison.Bridge
