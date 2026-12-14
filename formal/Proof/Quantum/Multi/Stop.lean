module

public import Model.Quantum.MultiSufCma
public import Proof.Quantum.Budget.Stop

@[expose] public section

/-!
# Stopping the multi-user adversary

`stopFrom rq rb rs` runs a program over the tagged interface of `Model/Quantum/MultiSufCma.lean`
until its first command whose direct cost exceeds the remaining depth `rq`, whose signing cost
exceeds the remaining total `rb`, or whose cost to some user `u` exceeds that user's remaining
`rs u`, and fails there with no mass (`QuantumGame.abort`) before issuing the command. A user who
has spent its budget blocks only further requests to itself. `stop q B s a` stops the adversary at
every public-key vector, from the constant per-user budget `s`.

* `isChargeBound_stopFrom_direct`, `isChargeBound_stopFrom_signing`,
  `isChargeBound_stopFrom_user`, `bounded_stop`: the stopped program is bounded on every path;
* `stopFrom_eq_self`, `stop_eq_of_bounded`: stopping changes nothing in a program already bounded
  on every path;
* `logSigns_stopFrom`, `logged_stop`: logging commutes with stopping;
* `length_logAfter`, `count_logAfter`: each command appends exactly its signing charge to the log,
  and its charge to user `u` to that user's entries, also when the signer answers `none`;
* `branch_run_countFrom_stopFrom`: against every runtime, the counted logged run of the stopped
  program is that of the original program restricted, branch by branch, to the leaves whose
  totals and per-user log counts fit the budgets;
* `countLawOf_signCount_ne_length`, `length_eq_sum_userCount`: the number of signing requests is
  the length of the log on almost every path, and the length of the log is the sum of the
  per-user counts.

Charges are classical functions of the commands, so nothing is measured to enforce a budget, and
nothing requires losslessness.
-/

open IPFunctor MeasureTheory
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

variable {J : Type} {T : J → QReg} {n : ℕ}

theorem charge_onQueries (cost : TaggedPort n J → ℕ) :
    Charge.OnQueries (spec := taggedSpec n T) (charge cost) :=
  fun _ _ ↦ rfl

/-- The entries of a log addressed to user `u`. -/
def logCount (u : Fin n) (log : Log n) : ℕ :=
  (log.filter fun e => decide (e.1 = u)).length

theorem userCount_eq (u : Fin n) (z : GameResult n) : userCount u z = logCount u z.1.2 := rfl

/-- A command fits the remaining budgets when none of its three kinds of cost exceeds them. -/
abbrev Fits {A : QReg} (rq rb : ℕ) (rs : Fin n → ℕ)
    (c : QuantumComp.Cmd .instruments (taggedSpec n T) A) : Prop :=
  charge direct A c ≤ rq ∧ charge signing A c ≤ rb ∧ ∀ u, charge (atUser u) A c ≤ rs u

/-- Run until the first command that does not fit the remaining depth `rq`, total `rb` and
per-user budgets `rs`, and fail there. -/
noncomputable def stopFrom {X : QReg → Type} :
    {A : QReg} → ℕ → ℕ → (Fin n → ℕ) → IFreeM (Cmds (taggedSpec n T)) X A →
      IFreeM (Cmds (taggedSpec n T)) X A
  | _, _, _, _, .pure x => .pure x
  | _, rq, rb, rs, .liftBind c k =>
      if Fits rq rb rs c then
        .liftBind c fun b ↦ stopFrom (rq - charge direct _ c) (rb - charge signing _ c)
          (fun u ↦ rs u - charge (atUser u) _ c) (k b)
      else abort

/-- The adversary stopped before its first direct round beyond `q`, signing request beyond `B`
overall, or signing request beyond `s` to one user. -/
noncomputable def stop (q B s : ℕ) (a : TaggedAdversary n T) : TaggedAdversary n T :=
  fun pk ↦ stopFrom q B (fun _ ↦ s) (a pk)

section
variable {X : QReg → Type} {A : QReg} {rq rb : ℕ} {rs : Fin n → ℕ}
  {c : (Cmds (taggedSpec n T)).A A}
  {k : (b : (Cmds (taggedSpec n T)).B A c) → IFreeM (Cmds (taggedSpec n T)) X
    ((Cmds (taggedSpec n T)).src A c b)}

theorem stopFrom_liftBind_of_fits (h : Fits rq rb rs c) :
    stopFrom rq rb rs (.liftBind c k) =
      .liftBind c fun b ↦ stopFrom (rq - charge direct _ c) (rb - charge signing _ c)
        (fun u ↦ rs u - charge (atUser u) _ c) (k b) := by
  rw [stopFrom, ite_eq_left h]

theorem stopFrom_liftBind_of_not (h : ¬ Fits rq rb rs c) :
    stopFrom rq rb rs (.liftBind c k) = abort := by
  rw [stopFrom, ite_eq_right h]

end

/-! ## Charges -/

section
variable {X : QReg → Type} {A : QReg}

/-- A stopped program makes at most `rq` direct rounds on every path. -/
theorem isChargeBound_stopFrom_direct (rq rb : ℕ) (rs : Fin n → ℕ)
    (x : IFreeM (Cmds (taggedSpec n T)) X A) :
    IFreeM.IsChargeBound (stopFrom rq rb rs x) (charge direct) rq := by
  induction x using IFreeM.inductionOn generalizing rq rb rs with
  | pure _ _ => trivial
  | liftBind _ c k ih =>
      by_cases h : Fits rq rb rs c
      · rw [stopFrom_liftBind_of_fits h]
        exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.1, fun b ↦ ih b _ _ _⟩
      · rw [stopFrom_liftBind_of_not h]
        exact isChargeBound_abort (charge_onQueries _) rq

/-- A stopped program makes at most `rb` signing requests on every path. -/
theorem isChargeBound_stopFrom_signing (rq rb : ℕ) (rs : Fin n → ℕ)
    (x : IFreeM (Cmds (taggedSpec n T)) X A) :
    IFreeM.IsChargeBound (stopFrom rq rb rs x) (charge signing) rb := by
  induction x using IFreeM.inductionOn generalizing rq rb rs with
  | pure _ _ => trivial
  | liftBind _ c k ih =>
      by_cases h : Fits rq rb rs c
      · rw [stopFrom_liftBind_of_fits h]
        exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.2.1, fun b ↦ ih b _ _ _⟩
      · rw [stopFrom_liftBind_of_not h]
        exact isChargeBound_abort (charge_onQueries _) rb

/-- A stopped program makes at most `rs u` signing requests to user `u` on every path. -/
theorem isChargeBound_stopFrom_user (rq rb : ℕ) (rs : Fin n → ℕ) (u : Fin n)
    (x : IFreeM (Cmds (taggedSpec n T)) X A) :
    IFreeM.IsChargeBound (stopFrom rq rb rs x) (charge (atUser u)) (rs u) := by
  induction x using IFreeM.inductionOn generalizing rq rb rs with
  | pure _ _ => trivial
  | liftBind _ c k ih =>
      by_cases h : Fits rq rb rs c
      · rw [stopFrom_liftBind_of_fits h]
        exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.2.2 u, fun b ↦ ih b _ _ _⟩
      · rw [stopFrom_liftBind_of_not h]
        exact isChargeBound_abort (charge_onQueries _) (rs u)

/-- Stopping changes nothing in a program bounded on every path. -/
theorem stopFrom_eq_self {x : IFreeM (Cmds (taggedSpec n T)) X A} {rq rb : ℕ} {rs : Fin n → ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) rq)
    (hb : IFreeM.IsChargeBound x (charge signing) rb)
    (hs : ∀ u, IFreeM.IsChargeBound x (charge (atUser u)) (rs u)) :
    stopFrom rq rb rs x = x := by
  induction x using IFreeM.inductionOn generalizing rq rb rs with
  | pure _ _ => rfl
  | liftBind _ c k ih =>
      replace hq := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
      replace hb := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hb
      replace hs := fun u ↦ (IFreeM.isChargeBound_liftBind_iff _ _ _).1 (hs u)
      rw [stopFrom_liftBind_of_fits ⟨hq.1, hb.1, fun u ↦ (hs u).1⟩]
      exact congrArg (IFreeM.liftBind c)
        (funext fun b ↦ ih b (hq.2 b) (hb.2 b) fun u ↦ (hs u).2 b)

end

variable {P : ℕ} {I : Type} {R : I → QReg}

/-- The stopped adversary is bounded by `q` rounds, `B` signing requests and `s` per user on
every path. -/
theorem bounded_stop (q B s : ℕ) (a : Adversary n P R) : Bounded (stop q B s a) q B s := fun pk ↦
  ⟨isChargeBound_stopFrom_direct q B _ (a pk), isChargeBound_stopFrom_signing q B _ (a pk),
    fun u ↦ isChargeBound_stopFrom_user q B (fun _ ↦ s) u (a pk)⟩

/-- Stopping a bounded adversary changes nothing. -/
theorem stop_eq_of_bounded {q B s : ℕ} {a : Adversary n P R} (ha : Bounded a q B s) :
    stop q B s a = a :=
  funext fun pk ↦ stopFrom_eq_self (ha pk).1 (ha pk).2.1 (ha pk).2.2

/-! ## Logging -/

theorem logSigns_stopFrom {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) {A : QReg}
    (x : IFreeM (Cmds (taggedSpec n T)) X A) (rq rb : ℕ) (rs : Fin n → ℕ) (log : Log n) :
    logSigns leaf (stopFrom rq rb rs x) log = stopFrom rq rb rs (logSigns leaf x log) := by
  induction x using IFreeM.inductionOn generalizing rq rb rs log with
  | pure _ _ => rfl
  | liftBind _ c k ih =>
      change _ = stopFrom rq rb rs (.liftBind c fun b ↦ logSigns leaf (k b) (logAfter c b log))
      by_cases h : Fits rq rb rs c
      · rw [stopFrom_liftBind_of_fits h, stopFrom_liftBind_of_fits h]
        exact congrArg (IFreeM.liftBind c) (funext fun b ↦ ih b _ _ _ _)
      · rw [stopFrom_liftBind_of_not h, stopFrom_liftBind_of_not h]
        exact congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)

/-- The failing program logs nothing. -/
theorem logSigns_abort {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) {A : QReg}
    (log : Log n) :
    logSigns leaf (abort (spec := taggedSpec n T) (X := X) (A := A)) log = abort :=
  congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)

/-- Logging commutes with stopping. -/
theorem logged_stopFrom {A B : QReg} {α : Type} (x : QComp (taggedSpec n T) A B α) (rq rb : ℕ)
    (rs : Fin n → ℕ) : logged (stopFrom rq rb rs x) = stopFrom rq rb rs (logged x) :=
  logSigns_stopFrom _ x rq rb rs []

theorem logged_stop (q B s : ℕ) (a : TaggedAdversary n T) (pk : Fin n → PK) :
    logged (stop q B s a pk) = stopFrom q B (fun _ ↦ s) (logged (a pk)) :=
  logged_stopFrom (a pk) q B _

theorem length_logAfter {A : QReg} (c : (Cmds (taggedSpec n T)).A A)
    (b : (Cmds (taggedSpec n T)).B A c) (log : Log n) :
    (logAfter c b log).length = log.length + charge signing A c := by
  rcases c with _ | ⟨_ | _, _, _⟩
  · rfl
  · rfl
  · exact List.length_append

theorem logCount_logAfter (u : Fin n) {A : QReg} (c : (Cmds (taggedSpec n T)).A A)
    (b : (Cmds (taggedSpec n T)).B A c) (log : Log n) :
    logCount u (logAfter c b log) = logCount u log + charge (atUser u) A c := by
  rcases c with _ | ⟨_ | ⟨v, m⟩, _, _⟩
  · rfl
  · rfl
  · change (List.filter _ (log ++ [(v, m, b.down)])).length = _ + (if v = u then 1 else 0)
    rw [List.filter_append, List.length_append]
    by_cases hv : v = u <;> simp [hv, logCount]

/-- The length of a log is the sum of its per-user counts. -/
theorem length_eq_sum_logCount (log : Log n) : log.length = ∑ u, logCount u log := by
  induction log with
  | nil => simp [logCount]
  | cons e log ih =>
      have hu : ∀ u : Fin n, logCount u (e :: log) = logCount u log + if e.1 = u then 1 else 0 := by
        intro u
        by_cases h : e.1 = u <;> simp [logCount, h]
      rw [List.length_cons, ih, Finset.sum_congr rfl fun u _ ↦ hu u]
      simp [Finset.sum_add_distrib]

theorem length_eq_sum_userCount (z : GameResult n) : z.1.2.length = ∑ u, userCount u z :=
  length_eq_sum_logCount z.1.2

/-! ## Runs -/

section
variable (Rt : QuantumRuntime (taggedSpec n T)) {B : QReg} {α : Type}

/-- The leaf of a logged program. -/
abbrev logLeaf (u : QReg) (l : QuantumComp₂.Leaf B α u) (log : Log n) :
    QuantumComp₂.Leaf B (α × Log n) u :=
  ⟨l.1, (l.2, log)⟩

/-- The totals and the per-user log counts of `countFrom` start at the prefix: a leaf with a
coordinate below its prefix has no weight. -/
theorem branch_run_countFrom_logSigns_of_not_le {A : QReg}
    (x : IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf B α) A) (log : Log n) (d b : ℕ)
    (p : Σ u, QuantumComp₂.Leaf B ((α × Log n) × ℕ × ℕ) u)
    (hp : ¬ (d ≤ p.2.2.2.1 ∧ b ≤ p.2.2.2.2 ∧ ∀ u, logCount u log ≤ logCount u p.2.2.1.2)) :
    (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
      (logSigns logLeaf x log) (d, b))).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing log d b with
  | pure _ l =>
      refine DSubInstrument.branch_ret_of_ne _ fun h ↦ hp ?_
      subst h
      exact ⟨le_rfl, le_rfl, fun _ ↦ le_rfl⟩
  | liftBind _ c k ih =>
      refine branch_run_liftBind_eq_zero Rt c _ p fun r ↦ ih r _ _ _ fun h ↦ hp ?_
      refine ⟨by omega, by omega, fun u ↦ ?_⟩
      have h1 := h.2.2 u
      have h2 := logCount_logAfter u c r log
      omega

/-- The signing count grows with the log along every path. -/
theorem branch_run_countFrom_logSigns_length {A : QReg}
    (x : IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf B α) A) (log : Log n) (d b : ℕ)
    (p : Σ u, QuantumComp₂.Leaf B ((α × Log n) × ℕ × ℕ) u)
    (hp : p.2.2.2.2 + log.length ≠ p.2.2.1.2.length + b) :
    (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
      (logSigns logLeaf x log) (d, b))).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing log d b with
  | pure _ l =>
      refine DSubInstrument.branch_ret_of_ne _ fun e ↦ hp ?_
      subst e
      exact Nat.add_comm _ _
  | liftBind _ c k ih =>
      exact branch_run_liftBind_eq_zero Rt c _ p fun r ↦ ih r _ _ _ fun e ↦ hp (by
        have hl := length_logAfter c r log
        dsimp only at e
        omega)

/-- **Stopping restricts the counted logged run.** Logged from `log` and counted from `(d, b)`,
the branch of the stopped program at a leaf is that of the original program when the leaf has at
most `d + rq` direct rounds, `b + rb` signing requests and, for every user `u`, at most
`logCount u log + rs u` entries for `u`, and zero otherwise. -/
theorem branch_run_countFrom_stopFrom {A : QReg}
    (x : IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf B α) A) (log : Log n)
    (d b rq rb : ℕ) (rs : Fin n → ℕ) (p : Σ u, QuantumComp₂.Leaf B ((α × Log n) × ℕ × ℕ) u) :
    (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
      (logSigns logLeaf (stopFrom rq rb rs x) log) (d, b))).branch p =
      if p.2.2.2.1 ≤ d + rq ∧ p.2.2.2.2 ≤ b + rb ∧
          ∀ u, logCount u p.2.2.1.2 ≤ logCount u log + rs u then
        (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
          (logSigns logLeaf x log) (d, b))).branch p
      else 0 := by
  induction x using IFreeM.inductionOn generalizing log d b rq rb rs with
  | pure _ l =>
      split_ifs with hp
      · rfl
      · refine DSubInstrument.branch_ret_of_ne _ fun h ↦ hp ?_
        subst h
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, fun _ ↦ Nat.le_add_right _ _⟩
  | liftBind _ c k ih =>
      by_cases hc : Fits rq rb rs c
      · rw [stopFrom_liftBind_of_fits hc]
        have hiff : ∀ r, (p.2.2.2.1 ≤ d + charge direct _ c + (rq - charge direct _ c) ∧
            p.2.2.2.2 ≤ b + charge signing _ c + (rb - charge signing _ c) ∧
            ∀ u, logCount u p.2.2.1.2 ≤
              logCount u (logAfter c r log) + (rs u - charge (atUser u) _ c)) ↔
            (p.2.2.2.1 ≤ d + rq ∧ p.2.2.2.2 ≤ b + rb ∧
              ∀ u, logCount u p.2.2.1.2 ≤ logCount u log + rs u) := fun r ↦ by
          refine and_congr (by have := hc.1; omega) (and_congr (by have := hc.2.1; omega)
            (forall_congr' fun u ↦ ?_))
          have h1 := logCount_logAfter u c r log
          have h2 := hc.2.2 u
          omega
        split_ifs with hp
        · exact branch_run_liftBind_congr Rt c _ _ p fun r ↦
            (ih r _ _ _ _ _ _).trans (ite_eq_left ((hiff r).2 hp))
        · exact branch_run_liftBind_eq_zero Rt c _ p fun r ↦
            (ih r _ _ _ _ _ _).trans (ite_eq_right fun h ↦ hp ((hiff r).1 h))
      · rw [stopFrom_liftBind_of_not hc, logSigns_abort]
        refine (branch_run_countFrom_abort Rt countLeaf (d, b) p).trans ?_
        split_ifs with hp
        · refine (branch_run_liftBind_eq_zero Rt c _ p fun r ↦
            branch_run_countFrom_logSigns_of_not_le Rt _ _ _ _ p fun h ↦ hc ?_).symm
          refine ⟨by omega, by omega, fun u ↦ ?_⟩
          have h1 := h.2.2 u
          have h2 := hp.2.2 u
          have h3 := logCount_logAfter u c r log
          omega
        · rfl

end

/-- The number of signing requests is the length of the log, except on a null set. -/
theorem countLawOf_signCount_ne_length (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) :
    countLawOf O h a {z | signCount z ≠ z.1.2.length} = 0 := by
  let : MeasurableSpace (GameResult n) := ⊤
  change ((runtimeOf O (fun u => (h u).sign)).run₂ .instruments _).outcomeMeasure _ _ = 0
  rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_eq_zero_iff.2 fun z ↦ ?_
  by_cases hz : signCount z ≠ z.1.2.length
  · have h0 : ((runtimeOf O (fun u => (h u).sign)).run₂ .instruments
        (counted (logged (a (fun u => (h u).pk))))).branch z = 0 :=
      branch_run_countFrom_logSigns_length _ _ _ _ _ _ (by simpa [signCount] using hz)
    rw [h0]
    simp
  · rw [Set.indicator_of_notMem hz, mul_zero]

/-- The number of signing requests is the sum of the per-user counts, except on a null set. -/
theorem countLawOf_signCount_ne_sum (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) :
    countLawOf O h a {z | signCount z ≠ ∑ u, userCount u z} = 0 := by
  simp only [← length_eq_sum_userCount]
  exact countLawOf_signCount_ne_length O h a

end leanSphincs.QuantumGame.Multi

end
