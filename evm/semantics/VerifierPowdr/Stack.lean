module

public import VerifierPowdr.Helpers

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (Operation UInt256)
open EvmSemantics.EVM (Step StepRunning)

/-! ## Words -/

theorem liftW_eq {v : Wd} {u : UInt256} (h : v.toNat = u.toNat) : liftW v = u := by
  obtain ⟨⟨u, hu⟩⟩ := u
  change UInt256.mk v.toFin = _
  congr 1
  exact Fin.ext h

theorem liftW_flag (p : Prop) [Decidable p] : liftW (flag p) = if p then UInt256.ofNat 1 else UInt256.ofNat 0 := by
  unfold flag
  split <;> rfl

theorem lift_add (x y : Wd) : liftW (x + y) = liftW x + liftW y := by
  apply liftW_eq
  show (x + y).toNat = (x.toFin + y.toFin).val
  rw [BitVec.toNat_add, Fin.val_add]
  rfl

theorem lift_mul (x y : Wd) : liftW (x * y) = liftW x * liftW y := by
  apply liftW_eq
  show (x * y).toNat = (x.toFin * y.toFin).val
  rw [BitVec.toNat_mul, Fin.val_mul]
  rfl

theorem lift_sub (x y : Wd) : liftW (x - y) = liftW x - liftW y := by
  apply liftW_eq
  show (x - y).toNat = (x.toFin - y.toFin).val
  rw [BitVec.toNat_sub, Fin.sub_def]
  rfl

theorem lift_lt (x y : Wd) : liftW (flag (x < y)) = UInt256.lt (liftW x) (liftW y) := by
  rw [liftW_flag, UInt256.lt, lift_nat, lift_nat]
  by_cases h : x.toNat < y.toNat
  · rw [ite_eq_left (BitVec.lt_def.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (BitVec.lt_def.1 h')), ite_eq_right h]

theorem lift_gt (x y : Wd) : liftW (flag (x > y)) = UInt256.gt (liftW x) (liftW y) := by
  rw [liftW_flag, UInt256.gt, lift_nat, lift_nat]
  by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left (BitVec.lt_def.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (BitVec.lt_def.1 h')), ite_eq_right h]

theorem lift_slt (x y : Wd) :
    liftW (flag (x.toInt < y.toInt)) = UInt256.slt (liftW x) (liftW y) := by
  have hs : ∀ w : Wd, w.toInt = (liftW w).toSignedNat := by
    intro w
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [UInt256.toSignedNat, lift_nat, UInt256.size]
    by_cases h1 : 2 * w.toNat < 2^256 <;> by_cases h2 : w.toNat < 2^256/2 <;>
      simp only [h1, h2, ite_true, ite_false] <;> omega
  rw [liftW_flag, UInt256.slt, hs, hs]

theorem lift_eq (x y : Wd) : liftW (flag (x = y)) = UInt256.eq (liftW x) (liftW y) := by
  rw [liftW_flag, UInt256.eq, lift_nat, lift_nat]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (congrArg BitVec.toNat h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (BitVec.eq_of_toNat_eq h'))]

theorem lift_iszero (x : Wd) : liftW (flag (x = 0)) = UInt256.isZero (liftW x) := by
  rw [liftW_flag, UInt256.isZero, lift_nat]
  by_cases h : x = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; rfl)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ x.toNat = 0 from fun h' => h (BitVec.eq_of_toNat_eq h'))]

theorem lift_and (x y : Wd) : liftW (x &&& y) = UInt256.land (liftW x) (liftW y) := by
  apply liftW_eq
  simp only [UInt256.land, UInt256.toNat, Fin.land, liftW, BitVec.toNat_and]
  exact (Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ y.isLt)).symm

theorem lift_or (x y : Wd) : liftW (x ||| y) = UInt256.lor (liftW x) (liftW y) := by
  apply liftW_eq
  simp only [UInt256.lor, UInt256.toNat, Fin.lor, liftW, BitVec.toNat_or]
  exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.isLt y.isLt)).symm

theorem lift_byte (x y : Wd) : liftW (byte x y) = UInt256.byteAt (liftW x) (liftW y) := by
  apply liftW_eq
  unfold byte UInt256.byteAt
  by_cases h : x.toNat < 32
  · rw [ite_eq_left h, ite_eq_right (show ¬ (liftW x).toNat ≥ 32 by rw [lift_nat]; omega)]
    show (y >>> (8 * (31 - x.toNat)) &&& 255).toNat =
      ((y.toNat >>> (8 * (31 - x.toNat))) &&& 255) % 2^256
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (by decide))]
    rfl
  · rw [ite_eq_right h, ite_eq_left (show (liftW x).toNat ≥ 32 by rw [lift_nat]; omega)]
    rfl

theorem lift_shl (x y : Wd) : liftW (y <<< x.toNat) = UInt256.shiftLeft (liftW y) (liftW x) := by
  apply liftW_eq
  unfold UInt256.shiftLeft
  rw [BitVec.toNat_shiftLeft]
  by_cases h : x.toNat ≥ 256
  · rw [ite_eq_left (show (liftW x).toNat ≥ 256 by rw [lift_nat]; omega)]
    apply Nat.mod_eq_zero_of_dvd
    rw [Nat.shiftLeft_eq]
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 h) _
  · rw [ite_eq_right (show ¬ (liftW x).toNat ≥ 256 by rw [lift_nat]; omega)]
    show _ = ((y.toNat <<< x.toNat) % 2^256) % 2^256
    rw [Nat.mod_mod]

theorem lift_shr (x y : Wd) : liftW (y >>> x.toNat) = UInt256.shiftRight (liftW y) (liftW x) := by
  apply liftW_eq
  unfold UInt256.shiftRight
  rw [BitVec.toNat_ushiftRight]
  by_cases h : x.toNat ≥ 256
  · rw [ite_eq_left (show (liftW x).toNat ≥ 256 by rw [lift_nat]; omega), Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) h))
  · rw [ite_eq_right (show ¬ (liftW x).toNat ≥ 256 by rw [lift_nat]; omega)]
    show _ = (y.toNat >>> x.toNat) % 2^256
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) y.isLt)).symm

theorem lift_ofNat (n : Nat) : liftW (BitVec.ofNat 256 n) = UInt256.ofNat n := by
  apply liftW_eq
  simp only [UInt256.ofNat, UInt256.toNat, UInt256.size, BitVec.toNat_ofNat]
  rfl

/-! ## One step -/

variable {prog : Bridge.Program}

theorem tick_rep {c cap pc xs m g e} (r : RepFor prog c cap pc xs m g e) {tag : UInt8} {tail : List UInt8}
    (atpc : At prog.code pc (tag :: tail)) {ys : List Wd} {cost : Nat} (le : cost ≤ g)
    (depth : ys.length ≤ 1024) :
    RepFor prog c cap (pc + 1) ys m (g - cost)
      { e with stack := ys.map liftW, pc := e.pc.succ, gasAvailable := e.gasAvailable - cost } := by
  have cr := r.credit
  have p := r.paid
  exact
    { running := r.running, notPre := r.notPre, fork := r.fork
      code := r.code, data := r.data, value := r.value, pos := r.succ atpc, stack := rfl
      reads := r.reads, bound := r.bound, paid := by dsimp only; omega, depth }

theorem tick_normal {o : Op} {tag : UInt8} {op : Operation} (cost : Nat)
    (enc : o.encode = [tag]) (dec : EvmSemantics.EVM.Decode.opcodeOf tag = some op)
    (avail : op.availableInFork .Cancun = true) (simple : Simple op = true)
    (costs : ∀ {c : Input} {s t : State}, step hashes c s o = some t →
      t.mem = s.mem ∧ t.cost = s.cost + cost ∧ t.stk.length ≤ s.stk.length + 1)
    (sem : ∀ {c : Input} {s t : State} {e : Frame}, step hashes c s o = some t →
      s.stk.length < 1024 → e.stack = s.stk.map liftW → e.executionEnv.weiValue = liftW c.value →
      e.executionEnv.calldata = ⟨c.data.toArray⟩ → e.decodedOp = some op → e.fork = .Cancun →
      cost ≤ e.gasAvailable →
      StepRunning e
        { e with stack := t.stk.map liftW, pc := e.pc.succ, gasAvailable := e.gasAvailable - cost }) :
    NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hc rep
  have cr := rep.credit
  obtain ⟨hm, hcs, hl⟩ := costs hstep
  rw [enc] at atpc ⊢
  refine ⟨_, Move.running rep.running rep.notPre
    (sem hstep depth rep.stack rep.value rep.data (rep.decode atpc dec avail simple) rep.fork
      (by omega)), ?_⟩
  rw [hm, show g - t.cost = g - s.cost - cost by omega]
  exact tick_rep rep atpc (by omega) (by omega)

/-! ## The instructions -/

theorem bin_normal {o : Op} {k : Nat} {op : Operation} {Fp : UInt256 → UInt256 → UInt256}
    (h : o.tag = k) (hk : k ∈ [1, 2, 3, 16, 17, 18, 20, 22, 23, 26, 27, 28])
    (dec : EvmSemantics.EVM.Decode.opcodeOf (UInt8.ofNat k) = some op)
    (avail : op.availableInFork .Cancun = true) (simple : Simple op = true)
    (hcost : EvmSemantics.EVM.Gas.baseCost .Cancun op = if k = 2 then 5 else 3)
    (arity : op.pushArity ≤ op.popArity + 1)
    (ctor : ∀ (e : Frame) (a b : UInt256) (rest : List UInt256), e.decodedOp = some op →
      EvmSemantics.EVM.Gas.baseCost e.fork op ≤ e.gasAvailable → e.stack = a :: b :: rest →
      e.stack.length + op.pushArity ≤ 1024 + op.popArity →
      StepRunning e
        { e with
          stack := Fp a b :: rest
          pc := e.pc.succ
          gasAvailable := e.gasAvailable - EvmSemantics.EVM.Gas.baseCost e.fork op })
    (hF : ∀ x y v, bin k x y = some v → liftW v = Fp (liftW x) (liftW y)) : NormalAt prog (modelFor prog) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  have le : tag ≤ 95 := by simp at hk; omega
  refine (@tick_normal prog _ _ _ (if tag = 2 then 5 else 3) (enc_of (o := ⟨tag, imm⟩) le) dec avail simple
    (fun hs => ?_) (@fun c s t e hs hd he _ _ hop hf hg => ?_) :)
  · obtain ⟨_, _, _, _, hxs, _, ht, hm, hcs⟩ := step_bin hk hs
    exact ⟨hm, hcs, by rw [ht, hxs]; simp⟩
  · obtain ⟨x, y, ys, v, hxs, hb, ht, _, _⟩ := step_bin hk hs
    have hb' : EvmSemantics.EVM.Gas.baseCost e.fork op = if tag = 2 then 5 else 3 := by
      rw [hf]; exact hcost
    rw [hxs] at hd
    have r := ctor e (liftW x) (liftW y) (ys.map liftW) hop (by rw [hb']; exact hg)
      (by rw [he, hxs]; rfl)
      (by rw [he, hxs]; simp only [List.length_map, List.length_cons] at hd ⊢; omega)
    rw [hb', ← hF x y v hb] at r
    rw [ht]
    exact r

theorem iszero_normal {o : Op} (h : o.tag = 21) : NormalAt prog (modelFor prog) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal prog _ _ _ 3 (enc_of (o := ⟨21, imm⟩) (by simp)) rfl rfl rfl (fun hs => ?_)
    (@fun c s t e hs hd he _ _ hop _ hg => ?_) :)
  · obtain ⟨_, _, hxs, ht, hm, hc⟩ := step_iszero hs
    exact ⟨hm, hc, by rw [ht, hxs]; simp only [List.length_cons]; omega⟩
  · obtain ⟨x, ys, hxs, ht, _, _⟩ := step_iszero hs
    rw [hxs] at hd
    have r := StepRunning.iszero e (liftW x) (ys.map liftW) hop hg (by rw [he, hxs]; rfl)
      (by rw [he, hxs]; simp only [List.length_map, List.length_cons] at hd ⊢
          simp only [Operation.pushArity, Operation.popArity]; omega)
    rw [← lift_iszero] at r
    rw [ht]
    exact r

theorem pop_normal {o : Op} (h : o.tag = 80) : NormalAt prog (modelFor prog) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal prog _ _ _ 2 (enc_of (o := ⟨80, imm⟩) (by simp)) rfl rfl rfl (fun hs => ?_)
    (@fun c s t e hs hd he _ _ hop _ hg => ?_) :)
  · obtain ⟨_, _, hxs, ht, hm, hc⟩ := step_pop hs
    exact ⟨hm, hc, by rw [ht, hxs]; simp only [List.length_cons]; omega⟩
  · obtain ⟨x, ys, hxs, ht, _, _⟩ := step_pop hs
    rw [hxs] at hd
    have r := StepRunning.pop e (liftW x) (ys.map liftW) hop hg (by rw [he, hxs]; rfl)
      (by rw [he, hxs]; simp only [List.length_map, List.length_cons] at hd ⊢
          simp only [Operation.pushArity, Operation.popArity]; omega)
    rw [ht]
    exact r

theorem jumpdest_normal {o : Op} (h : o.tag = 91) : NormalAt prog (modelFor prog) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  have pu := fun {c : Input} {s t : State} (hs : step hashes c s ⟨91, imm⟩ = some t) =>
    step_push (v := 0) (.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rfl hs
  refine (@tick_normal prog _ _ _ 1 (enc_of (o := ⟨91, imm⟩) (by simp)) rfl rfl rfl (fun hs => ?_)
    (@fun c s t e hs hd he _ _ hop _ hg => ?_) :)
  · obtain ⟨ht, hm, hc⟩ := pu hs
    exact ⟨hm, hc, by rw [ht]; simp⟩
  · have r := StepRunning.jumpdest e hop hg
      (by rw [he]; simp only [List.length_map] at hd ⊢
          simp only [Operation.pushArity, Operation.popArity]; omega)
    rw [(pu hs).1]
    simp only [↓reduceIte]
    rw [← he]
    exact r

theorem callvalue_normal {o : Op} (h : o.tag = 52) : NormalAt prog (modelFor prog) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  have pu := fun {c : Input} {s t : State} (hs : step hashes c s ⟨52, imm⟩ = some t) =>
    step_push (v := c.value) (.inr (.inl rfl)) ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
      rfl hs
  refine (@tick_normal prog _ _ _ 2 (enc_of (o := ⟨52, imm⟩) (by simp)) rfl rfl rfl (fun hs => ?_)
    (@fun c s t e hs hd he hv _ hop _ hg => ?_) :)
  · obtain ⟨ht, hm, hc⟩ := pu hs
    exact ⟨hm, hc, by rw [ht]; simp⟩
  · have r := StepRunning.callvalue e hop hg (by rw [he, List.length_map]; exact hd)
    rw [(pu hs).1]
    simp only [eq_false (show (52 : Nat) ≠ 91 by decide), ↓reduceIte, List.map_cons]
    rw [← he, ← hv]
    exact r

theorem calldatasize_normal {o : Op} (h : o.tag = 54) : NormalAt prog (modelFor prog) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  have pu := fun {c : Input} {s t : State} (hs : step hashes c s ⟨54, imm⟩ = some t) =>
    step_push (v := BitVec.ofNat 256 c.data.length) (.inr (.inr rfl))
      ⟨fun h => absurd h (by decide), fun _ => rfl⟩ rfl hs
  refine (@tick_normal prog _ _ _ 2 (enc_of (o := ⟨54, imm⟩) (by simp)) rfl rfl rfl (fun hs => ?_)
    (@fun c s t e hs hd he _ hdata hop _ hg => ?_) :)
  · obtain ⟨ht, hm, hc⟩ := pu hs
    exact ⟨hm, hc, by rw [ht]; simp⟩
  · have r := StepRunning.calldatasize e hop hg (by rw [he, List.length_map]; exact hd)
    have hsz : liftW (BitVec.ofNat 256 c.data.length) =
        UInt256.ofNat e.executionEnv.calldata.size := by
      rw [hdata, lift_ofNat]
      simp [ByteArray.size]
    rw [(pu hs).1]
    simp only [eq_false (show (54 : Nat) ≠ 91 by decide), ↓reduceIte, List.map_cons]
    rw [← he, hsz]
    exact r

private theorem bin_of {k : Nat} {x y v w : Wd} (h : bin k x y = some v) (hw : bin k x y = some w) :
    v = w := Option.some.inj (h.symm.trans hw)

theorem stack_normal {o : Op} (h : o.tag ∈ [1, 2, 3, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 52, 54,
    80, 91]) : NormalAt prog (modelFor prog) o := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact bin_normal (Fp := fun a b => a + b) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.add (fun x y v hb => by rw [bin_of hb rfl]; exact lift_add x y)
  · exact bin_normal (Fp := fun a b => a * b) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.mul (fun x y v hb => by rw [bin_of hb rfl]; exact lift_mul x y)
  · exact bin_normal (Fp := fun a b => a - b) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.sub (fun x y v hb => by rw [bin_of hb rfl]; exact lift_sub x y)
  · exact bin_normal (Fp := UInt256.lt) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.lt (fun x y v hb => by rw [bin_of hb rfl]; exact lift_lt x y)
  · exact bin_normal (Fp := UInt256.gt) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.gt (fun x y v hb => by rw [bin_of hb rfl]; exact lift_gt x y)
  · exact bin_normal (Fp := UInt256.slt) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.slt (fun x y v hb => by rw [bin_of hb rfl]; exact lift_slt x y)
  · exact bin_normal (Fp := UInt256.eq) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.eq (fun x y v hb => by rw [bin_of hb rfl]; exact lift_eq x y)
  · exact iszero_normal h
  · exact bin_normal (Fp := UInt256.land) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.and (fun x y v hb => by rw [bin_of hb rfl]; exact lift_and x y)
  · exact bin_normal (Fp := UInt256.lor) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.or (fun x y v hb => by rw [bin_of hb rfl]; exact lift_or x y)
  · exact bin_normal (Fp := UInt256.byteAt) h (by simp) rfl rfl rfl rfl (by decide)
      StepRunning.byte_ (fun x y v hb => by rw [bin_of hb rfl]; exact lift_byte x y)
  · exact bin_normal (Fp := fun a b => UInt256.shiftLeft b a) h (by simp) rfl rfl rfl rfl
      (by decide) StepRunning.shl (fun x y v hb => by rw [bin_of hb rfl]; exact lift_shl x y)
  · exact bin_normal (Fp := fun a b => UInt256.shiftRight b a) h (by simp) rfl rfl rfl rfl
      (by decide) StepRunning.shr (fun x y v hb => by rw [bin_of hb rfl]; exact lift_shr x y)
  · exact callvalue_normal h
  · exact calldatasize_normal h
  · exact pop_normal h
  · exact jumpdest_normal h

end Comparison.Pw
