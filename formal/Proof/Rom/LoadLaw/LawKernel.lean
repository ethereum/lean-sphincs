module

public import Proof.Rom.LoadLaw.Law

@[expose] public section

/-!
# The kernel-tuned form of the law pipeline, equal to the readable one

The chunk checks of `Proof/Rom/LoadLaw/Check/` run the convolution pipeline of `Proof/Rom/LoadLaw/Law.lean` in the
kernel (`decide +kernel`). The hot loop is written for the kernel's evaluator, which keeps the checks fast: direct
recursors (`List.rec`, `LawOp.casesOn`) instead of compiled structural recursion, `Bool` comparisons (`Nat.blt`,
`Nat.ble`, `Nat.beq`) with `cond`, the GMP primitives `Nat.add`/`Nat.mul`/`Nat.div` with literal constants, and
`fz`, which evaluates a number before it is used so that no chain of pending additions builds up.

Each kernel-tuned function is proved equal to its readable counterpart by a general theorem (`mergeR_eq`,
`carryR_eq`, …, `runOpsR_eq`), and `chunkOkR_eq : chunkOkR … = chunkOk …`. A chunk is checked as
`chunkOkR … = true` by the kernel and read back as `chunkOk … = true`; the soundness proof is about `chunkOk`.
-/

namespace leanSphincs.Rom.LoadLaw

/-! ## Forcing and literals -/

/-- Kernel strictness: evaluate `a` to a numeral, then continue with it. Semantically `k a` (`fz_eq`). -/
@[reducible] def fz {β : Sort _} (a : ℕ) (k : ℕ → β) : β :=
  Nat.casesOn (motive := fun _ => β) a (k 0) (fun n => k (Nat.succ n))

theorem fz_eq {β : Sort _} (a : ℕ) (k : ℕ → β) : fz a k = k a := by
  cases a <;> rfl

theorem Fx_eq_lit : Fx = 340282366920938463463374607431768211456 := rfl

theorem mulUp_eq_lit (p q : ℕ) :
    mulUp p q = (p * q + 340282366920938463463374607431768211455) / 340282366920938463463374607431768211456 := by
  unfold mulUp
  rw [Fx_eq_lit, Nat.add_sub_assoc (by decide)]

theorem nat_blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) :=
  Bool.eq_iff_iff.2 (by rw [Nat.blt_eq, decide_eq_true_iff])

theorem nat_ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.2 (by rw [Nat.ble_eq, decide_eq_true_iff])

theorem nat_beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_iff])

theorem cond_blt {α : Sort _} (a b : ℕ) (u v : α) : cond (Nat.blt a b) u v = if a < b then u else v := by
  rw [nat_blt_eq_decide]; by_cases h : a < b <;> simp [h]

theorem cond_ble {α : Sort _} (a b : ℕ) (u v : α) : cond (Nat.ble a b) u v = if a ≤ b then u else v := by
  rw [nat_ble_eq_decide]; by_cases h : a ≤ b <;> simp [h]

theorem cond_beq {α : Sort _} (a b : ℕ) (u v : α) : cond (Nat.beq a b) u v = if a = b then u else v := by
  rw [nat_beq_eq_decide]; by_cases h : a = b <;> simp [h]

/-! ## The list operations -/

/-- `shiftScale`, kernel-tuned. -/
noncomputable def shiftScaleR (sh q : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun x _ ih => fz (Nat.add x.1 sh) fun j =>
      fz (Nat.div (Nat.add (Nat.mul x.2 q) 340282366920938463463374607431768211455)
        340282366920938463463374607431768211456) fun m => (j, m) :: ih) l

theorem shiftScaleR_eq (sh q : ℕ) : ∀ l, shiftScaleR sh q l = shiftScale sh q l
  | [] => rfl
  | (i, p) :: xs => by
    show fz _ (fun j => fz _ (fun m => (j, m) :: shiftScaleR sh q xs)) = _
    rw [fz_eq, fz_eq, shiftScaleR_eq sh q xs, shiftScale, mulUp_eq_lit]
    rfl

/-- `mergeAdd`, kernel-tuned: the outer recursion on the first list, the inner one on the second. -/
noncomputable def mergeR (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun ys => ys)
    (fun x xs ih ys => List.rec (motive := fun _ => List (ℕ × ℕ)) (x :: xs)
      (fun y ys ihy => cond (Nat.blt x.1 y.1) (x :: ih (y :: ys))
        (cond (Nat.blt y.1 x.1) (y :: ihy) (fz (Nat.add x.2 y.2) fun m => (x.1, m) :: ih ys))) ys) xs

theorem mergeR_eq : ∀ xs ys, mergeR xs ys = mergeAdd xs ys
  | [], ys => rfl
  | x :: xs, ys => by
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      show cond (Nat.blt x.1 y.1) (x :: mergeR xs (y :: ys))
        (cond (Nat.blt y.1 x.1) (y :: mergeR (x :: xs) ys) (fz (Nat.add x.2 y.2) fun m => (x.1, m) :: mergeR xs ys)) = _
      rw [cond_blt, cond_blt, fz_eq, ihy, mergeR_eq xs, mergeR_eq xs, mergeAdd, mergeAdd, mergeAddCons]
      rfl

/-- `carryGo`, kernel-tuned. -/
noncomputable def carryR (tiny : ℕ) (l : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun y ys ih c => fz (Nat.add y.2 c) fun a =>
      List.casesOn (motive := fun _ => List (ℕ × ℕ)) ys [(y.1, a)] fun _ _ =>
        cond (Nat.blt a tiny) (ih a) ((y.1, a) :: ih 0)) l

theorem carryR_cons (tiny : ℕ) (y : ℕ × ℕ) (ys : List (ℕ × ℕ)) (c : ℕ) :
    carryR tiny (y :: ys) c = fz (Nat.add y.2 c) fun a =>
      List.casesOn (motive := fun _ => List (ℕ × ℕ)) ys [(y.1, a)] fun _ _ =>
        cond (Nat.blt a tiny) (carryR tiny ys a) ((y.1, a) :: carryR tiny ys 0) := rfl

theorem carryR_eq (tiny : ℕ) : ∀ l c, carryR tiny l c = carryGo tiny l c
  | [], _ => rfl
  | (i, m) :: [], c => by
    rw [carryR_cons, fz_eq, carryGo]
    rfl
  | (i, m) :: y :: ys, c => by
    rw [carryR_cons, fz_eq]
    show cond (Nat.blt (Nat.add m c) tiny) (carryR tiny (y :: ys) (Nat.add m c))
      ((i, Nat.add m c) :: carryR tiny (y :: ys) 0) = _
    rw [cond_blt, carryR_eq tiny (y :: ys), carryR_eq tiny (y :: ys), carryGo]
    rfl

/-- `groupGo`, kernel-tuned (the list first). -/
noncomputable def groupGoR (l : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ)) (fun k acc => [(k, acc)])
    (fun y _ ih k acc => cond (Nat.beq y.1 k) (fz (Nat.add acc y.2) fun a => ih k a) ((k, acc) :: ih y.1 y.2)) l

theorem groupGoR_eq : ∀ l k acc, groupGoR l k acc = groupGo k acc l
  | [], _, _ => rfl
  | (i, m) :: ys, k, acc => by
    show cond (Nat.beq i k) (fz (Nat.add acc m) fun a => groupGoR ys k a) ((k, acc) :: groupGoR ys i m) = _
    rw [cond_beq, fz_eq, groupGoR_eq ys, groupGoR_eq ys, groupGo]
    rfl

/-- `groupKeys`, kernel-tuned. -/
noncomputable def groupKeysR (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.casesOn (motive := fun _ => List (ℕ × ℕ)) l [] fun y ys => groupGoR ys y.1 y.2

theorem groupKeysR_eq : ∀ l, groupKeysR l = groupKeys l
  | [] => rfl
  | (i, m) :: ys => by
    show groupGoR ys i m = _
    rw [groupGoR_eq, groupKeys]

/-- `geo.dropWhile (· < i)`, kernel-tuned. -/
noncomputable def dropLtR (i : ℕ) (geo : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun g gs ih => cond (Nat.blt g i) ih (g :: gs)) geo

theorem dropLtR_eq (i : ℕ) : ∀ geo, dropLtR i geo = geo.dropWhile (· < i)
  | [] => rfl
  | g :: gs => by
    show cond (Nat.blt g i) (dropLtR i gs) (g :: gs) = _
    rw [cond_blt, dropLtR_eq i gs, List.dropWhile_cons]
    by_cases h : g < i <;> simp [h]

/-- `roundKeys`, kernel-tuned. -/
noncomputable def roundKeysR (isplit : ℕ) (l : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun y _ ih geo => cond (Nat.ble y.1 isplit) ((y.1, y.2) :: ih geo)
      (List.casesOn (motive := fun _ => List (ℕ × ℕ)) (dropLtR y.1 geo) ((y.1, y.2) :: ih [])
        fun g gs => (g, y.2) :: ih (g :: gs))) l

theorem roundKeysR_eq (isplit : ℕ) : ∀ l geo, roundKeysR isplit l geo = roundKeys isplit geo l
  | [], _ => rfl
  | (i, m) :: ys, geo => by
    show cond (Nat.ble i isplit) ((i, m) :: roundKeysR isplit ys geo)
      (List.casesOn (motive := fun _ => List (ℕ × ℕ)) (dropLtR i geo) ((i, m) :: roundKeysR isplit ys [])
        fun g gs => (g, m) :: roundKeysR isplit ys (g :: gs)) = _
    rw [cond_ble, roundKeys, dropLtR_eq]
    split_ifs with h
    · rw [roundKeysR_eq isplit ys]
    · generalize geo.dropWhile (· < i) = d
      cases d <;> simp [roundKeysR_eq isplit ys]

/-- `compact`, kernel-tuned. -/
noncomputable def compactR (e : LawEnv) (Y : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  carryR e.tiny (groupKeysR (roundKeysR e.isplit Y e.geo)) 0

theorem compactR_eq (e : LawEnv) (Y : List (ℕ × ℕ)) : compactR e Y = compact e Y := by
  rw [compactR, compact, roundKeysR_eq, groupKeysR_eq, carryR_eq]

/-! ## Operations, runs and chunks -/

/-- `applyOp`, kernel-tuned. -/
noncomputable def applyOpR (e : LawEnv) (S : LawState) (op : LawOp) : LawState :=
  LawOp.casesOn (motive := fun _ => LawState) op
    (fun sh q => ⟨S.X, mergeR S.Y (shiftScaleR sh q S.X)⟩)
    ⟨carryR e.tiny S.Y 0, []⟩
    ⟨compactR e (regrid e.dG S.X), []⟩
    ⟨compactR e S.Y, []⟩

theorem applyOpR_eq (e : LawEnv) (S : LawState) (op : LawOp) : applyOpR e S op = applyOp e S op := by
  cases op with
  | add sh q => show LawState.mk _ _ = _; rw [mergeR_eq, shiftScaleR_eq]; rfl
  | carry => show LawState.mk _ _ = _; rw [carryR_eq]; rfl
  | regrid => show LawState.mk _ _ = _; rw [compactR_eq]; rfl
  | compact => show LawState.mk _ _ = _; rw [compactR_eq]; rfl

/-- `runOps`, kernel-tuned: each new state is brought to a constructor before the next operation, so the fields are
read directly. -/
noncomputable def runOpsR (e : LawEnv) (ops : List LawOp) : LawState → LawState :=
  List.rec (motive := fun _ => LawState → LawState) (fun S => S)
    (fun op _ ih S => LawState.casesOn (motive := fun _ => LawState) (applyOpR e S op) fun X Y => ih ⟨X, Y⟩) ops

theorem runOpsR_eq (e : LawEnv) : ∀ ops S, runOpsR e ops S = runOps e ops S
  | [], _ => rfl
  | op :: ops, S => by
    show LawState.casesOn (motive := fun _ => LawState) (applyOpR e S op) (fun X Y => runOpsR e ops ⟨X, Y⟩) = _
    rw [applyOpR_eq]
    generalize h : applyOp e S op = T
    cases T with
    | mk X Y =>
      show runOpsR e ops ⟨X, Y⟩ = _
      rw [runOpsR_eq e ops]
      simp only [runOps, List.foldl_cons, h]

/-- Equality of sparse laws, kernel-tuned. -/
noncomputable def eqPairsR (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool)
    (fun ys => List.casesOn (motive := fun _ => Bool) ys true fun _ _ => false)
    (fun x _ ih ys => List.casesOn (motive := fun _ => Bool) ys false fun y ys =>
      and (Nat.beq x.1 y.1) (and (Nat.beq x.2 y.2) (ih ys))) xs

theorem eqPairsR_eq : ∀ xs ys, eqPairsR xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (a, b) :: xs, (c, d) :: ys => by
    show and (Nat.beq a c) (and (Nat.beq b d) (eqPairsR xs ys)) = _
    rw [eqPairsR_eq xs ys, nat_beq_eq_decide, nat_beq_eq_decide]
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> by_cases h3 : xs = ys <;> simp [h1, h2, h3]

/-- `chunkOk`, kernel-tuned. -/
noncomputable def chunkOkR (e : LawEnv) (ops : List LawOp) (a b : ℕ) (Sa Sb : LawState) : Bool :=
  and (Nat.ble a b)
    (LawState.casesOn (motive := fun _ => Bool) (runOpsR e ((ops.drop a).take (b - a)) Sa) fun X Y =>
      and (eqPairsR X Sb.X) (eqPairsR Y Sb.Y))

/-- **The kernel-tuned chunk check is the readable one.** -/
theorem chunkOkR_eq (e : LawEnv) (ops : List LawOp) (a b : ℕ) (Sa Sb : LawState) :
    chunkOkR e ops a b Sa Sb = chunkOk e ops a b Sa Sb := by
  unfold chunkOkR chunkOk
  rw [runOpsR_eq]
  generalize runOps e ((ops.drop a).take (b - a)) Sa = T
  cases T with
  | mk X Y =>
    show and (Nat.ble a b) (and (eqPairsR X Sb.X) (eqPairsR Y Sb.Y)) = _
    rw [eqPairsR_eq, eqPairsR_eq]
    cases Sb with
    | mk X' Y' =>
      rw [nat_ble_eq_decide]
      by_cases h1 : a ≤ b <;> by_cases h2 : X = X' <;> by_cases h3 : Y = Y' <;> simp [h1, h2, h3]

end leanSphincs.Rom.LoadLaw
