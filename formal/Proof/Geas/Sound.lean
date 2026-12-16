module

public import Proof.Geas.Step

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec SmallStep

variable {code : Bytes} {H : Hashes Id} {c : Input} {pc q fee gas rest : ℕ}
  {xs ys : List Wd} {m u : Mem} {out : Halt}

/-- Credit at an instruction boundary, including the remaining expansion reserve. -/
private def Safe (code : Bytes) (H : Hashes Id) (c : Input) (pc : ℕ) (xs : List Wd)
    (m : Mem) (out : Halt) (gas : ℕ) : Prop :=
  ∀ {T G : ℕ}, T ≤ limit → gas + memCost limit ≤ G + memCost T → Exec code H c ⟨pc,xs,m,T,G⟩ out

private theorem weaken (h : Safe code H c pc xs m out gas) (le : gas ≤ rest) :
    Safe code H c pc xs m out rest := fun t g => h t (le_trans (Nat.add_le_add_right le _) g)

private theorem one {o : Op} {r : State} {tail : Bytes}
    (lay : code.drop pc = o.encode ++ tail)
    (valid : o.tag < 256 ∧ o.tag ≠ 86 ∧ o.tag ≠ 87 ∧ o.tag ≠ 243 ∧ o.tag ≠ 253)
    (arg : (if o.tag = 88 then o.imm == pc else decide (o.imm < 256^o.width)) = true)
    (run : straight H c ⟨xs,m,0,0⟩ o = some r) (fit : r.top ≤ limit) (depth : r.stk.length ≤ 1024)
    (k : Safe code H c (pc + o.encode.length) r.stk r.mem out gas) :
    Safe code H c pc xs m out (r.cost + gas) := by
  intro T G ht hg
  obtain ⟨tag,nj,nb,nr,nv⟩ := valid
  have hop : opAt code pc = o.tag := opAt_of lay tag
  have hi : (if o.tag = 88 then pc else immAt code pc) = o.imm := by
    split at arg <;> rename_i he
    · rw [ite_eq_left he]; exact (eq_of_beq arg).symm
    · rw [ite_eq_right he]; exact (SmallStep.decode lay tag (of_decide_eq_true arg)).2
  have hlen : o.encode.length = 1 + width o.tag := by simp [Op.encode, length_be, width_tag, Nat.add_comm]
  have cap : max T r.top ≤ limit := max_le ht fit
  have h₁ := memCost_mono (le_max_left T r.top)
  have h₂ := memCost_mono cap
  have pay : r.cost + expand T (max T r.top) ≤ G := by unfold expand; omega
  refine .next ?_ (k cap (G := G - (r.cost + expand T (max T r.top))) (by unfold expand; omega))
  cases o
  simp only [exec1, hop, hi, nj, nb, nr, nv, or_self, ite_false, run, depth, pay, and_self,
    ite_true, hlen, Nat.add_assoc]

private theorem ops_safe {ops : List Op} {tail : Bytes} {f t top : ℕ}
    (lay : code.drop pc = ops.flatMap Op.encode ++ tail) (valid : formed pc ops = true)
    (run : ops.foldlM (straight H c) ⟨xs,m,f,t⟩ = some ⟨ys,u,fee,top⟩)
    (depth : xs.length + ops.length ≤ 1024) (fits : top ≤ limit)
    (k : Safe code H c (pc + (ops.flatMap Op.encode).length) ys u out rest) :
    Safe code H c pc xs m out (fee - f + rest) := by
  induction ops generalizing pc xs m f t with
  | nil => cases run; rw [Nat.sub_self, Nat.zero_add]; exact k
  | cons o os ih =>
    rw [List.foldlM_cons] at run
    cases e : straight H c ⟨xs,m,f,t⟩ o with
    | none => rw [e] at run; cases run
    | some r =>
      rw [e] at run
      obtain ⟨s,step,rfl,le⟩ := split_step e
      have later := fold_mono run
      dsimp only at later
      rw [List.length_cons] at depth
      rw [List.flatMap_cons, List.append_assoc] at lay
      rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc] at k
      rw [formed, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at valid
      intro T G ht hg
      exact one lay valid.1.1 valid.1.2 step (by omega) (by omega)
        (ih (drop_after lay) valid.2 run (by omega) k) ht (by omega)

private theorem Body.safe {exit : ℕ} (lay : Layout code) (b : Body H c pc xs m q exit ys u fee)
    (k : ∀ p, (exit = 0 → p = q) → (exit ≠ 0 → exit < 256 → opAt code p = exit ∧ p+1 = q) →
       Safe code H c p ys u out rest) : Safe code H c pc xs m out (fee+rest) := by
  obtain ⟨ops,top,get,depth,run,fits⟩ := b.run
  obtain ⟨valid,len,tail,bytes⟩ := lay.fetch get
  simp only [Piece.bytes, List.append_assoc] at bytes len
  refine ops_safe bytes valid run depth fits (k _ ?_ ?_)
  · intro h; simpa [h] using len
  · intro h lt
    rw [ite_eq_right h] at bytes
    exact ⟨opAt_of (drop_after bytes) lt, by simpa [h,Nat.add_assoc] using len⟩

private theorem Steps.safe (lay : Layout code) (s : Steps H c pc xs m q ys u gas)
    (k : Safe code H c q ys u out rest) : Safe code H c pc xs m out (gas+rest) := by
  induction s generalizing rest with
  | refl => rw [Nat.zero_add]; exact k
  | line b => exact b.safe lay fun _ eq _ => (eq rfl).symm ▸ k
  | more _ le ih => exact weaken (ih k) (Nat.add_le_add_right le _)
  | trans _ _ i j => rw [Nat.add_assoc]; exact i (j k)
  | jump b dst =>
    rw [Nat.add_assoc]
    refine b.safe lay ?_
    intro p _ e T G ht hg
    have h := (e (by decide) (by decide)).1
    have mT := memCost_mono ht
    refine .next ?_ (k ht (G := G-8) (by omega))
    simp only [exec1, h, true_or, ite_true, SmallStep.exec1, lay.dest dst, true_and]
    rw [ite_eq_left (by omega)]
  | branch b dst =>
    rw [Nat.add_assoc]
    refine b.safe lay ?_
    intro p _ e T G ht hg
    obtain ⟨h,len⟩ := e (by decide) (by decide)
    have mT := memCost_mono ht
    refine .next ?_ (k ht (G := G-10) (by omega))
    simp only [exec1, h, true_or, or_true, ite_true, SmallStep.exec1, show (87 : ℕ) ≠ 86 by decide,
      ite_false, len]
    rw [ite_eq_left ⟨fun hv => lay.dest (dst hv), by omega⟩]

private theorem Done.safe (lay : Layout code) (h : Done H c pc xs m out gas) :
    Safe code H c pc xs m out gas := by
  induction h with
  | more _ le ih => exact weaken ih le
  | pre s _ ih => exact s.safe lay ih
  | @ret pc st m next a n xs u fee b fits | @revert pc st m next a n xs u fee b fits =>
    refine b.safe (rest := 0) lay ?_
    intro p _ e T G ht hg
    have op := (e (by decide) (by decide)).1
    have lim : (if n = 0 then T else max T (a.toNat+n.toNat)) ≤ limit := by split <;> omega
    have pay : expand T (if n = 0 then T else max T (a.toNat+n.toNat)) ≤ G := by
      have := memCost_mono lim
      unfold expand; omega
    apply Exec.halt
    simp [exec1, op, SmallStep.exec1]
    exact pay

theorem Done.sound (lay : Layout code) (h : Done H c 0 [] zero out gas) (hg : gas + memCost limit ≤ q) :
    Exec code H c (start q) out := h.safe lay (T := 0) (G := q) (by decide) (by simpa [memCost,words] using hg)

end leanSphincs.Evm.Geas
