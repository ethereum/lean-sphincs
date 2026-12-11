module

public import Proof.Rom.LoadLaw.Law

@[expose] public section

/-!
# What `lawOk` certifies

`lawOk` (`Proof/Rom/LoadLaw/Law.lean`) is a conjunction of `lawPrefixOk` and one check per chunk of the law pipeline.
This file has the lemmas that assemble it from separately checked parts (`chunksOk_cons_cons`,
`chunksOk_singleton`, `lawOk_eq_true`) and **`lawOk_spec`**, the content of a passing `lawOk` for the soundness proof
(`law_sound`): the coefficients pass their checks, the Chernoff walk succeeds and `Q_low` has mass `1`, every window
and `kmax` hint is the one of its stop rule, the exact `T₁` is dominated by the certificate's, and the whole pipeline
run from `(Q_low, [])` (`runOps`, composed from the chunks by `runOps_of_chunksOk`) ends at the certificate's atoms,
with total mass at least `1`.
-/

namespace leanSphincs.Rom.LoadLaw

theorem chunksOk_cons_cons (e : LawEnv) (ops : List LawOp) (a b : ℕ) (Sa Sb : LawState)
    (rest : List (ℕ × LawState)) :
    chunksOk e ops ((a, Sa) :: (b, Sb) :: rest) = (chunkOk e ops a b Sa Sb && chunksOk e ops ((b, Sb) :: rest)) :=
  rfl

theorem chunksOk_singleton (e : LawEnv) (ops : List LawOp) (a : ℕ) (Sa : LawState) :
    chunksOk e ops [(a, Sa)] = true :=
  rfl

/-- `lawOk` from its prefix and its chunks. -/
theorem lawOk_eq_true {s : Statement} {d : LawData} {atoms : List (ℕ × ℕ)} {T1 : ℕ}
    (hp : lawPrefixOk s d atoms T1 = true) (hc : chunksOk (lawEnv s) (lawOps s d.windows d.kmax) d.marks = true) :
    lawOk s d atoms T1 = true := by
  rw [lawOk, hp, hc]
  rfl

/-- **The content of `lawOk`**, for the soundness proof: the coefficients pass `coeffsOk`; the Chernoff walk succeeds
with a table `tab` whose `Q_low` has mass `1`; every window and `kmax` hint satisfies its stop rule; the exact `T₁`
(`t1Frac`) is at most the certificate's `T1 / 2^128`; and the whole pipeline, run from `(Q_low, [])`, ends at a law
whose atoms are the certificate's and whose mass is at least `1`. -/
theorem lawOk_spec {s : Statement} {d : LawData} {atoms : List (ℕ × ℕ)} {T1 : ℕ} (h : lawOk s d atoms T1 = true) :
    coeffsOk s (lawCoeffs s) = true ∧ ∃ tab, chernoffTable s (lawCoeffs s) d.thetas = some tab ∧
      ((qLow tab).map (·.2)).sum = Fx ∧
      (exactClasses s (lawCoeffs s)).length = d.windows.length ∧
      (∀ x ∈ (exactClasses s (lawCoeffs s)).zip d.windows,
        windowOk ((lawEnv s).tiny / 2 ^ 12) x.1.mu x.2.1 x.2.2 = true) ∧
      (highClasses s (lawCoeffs s)).length = d.kmax.length ∧
      (∀ x ∈ (highClasses s (lawCoeffs s)).zip d.kmax, poisOk ((lawEnv s).tiny / 2 ^ 12) x.1.mu x.2 = true) ∧
      0 < (t1Frac s (lawCoeffs s) tab d).2 ∧
      (t1Frac s (lawCoeffs s) tab d).1 * Fx ≤ T1 * (t1Frac s (lawCoeffs s) tab d).2 ∧
      atoms = atomsOf s.G (runOps (lawEnv s) (lawOps s d.windows d.kmax) ⟨qLow tab, []⟩).X ∧
      Fx ≤ ((runOps (lawEnv s) (lawOps s d.windows d.kmax) ⟨qLow tab, []⟩).X.map (·.2)).sum := by
  simp only [lawOk, lawPrefixOk, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hm⟩, hch⟩ := h
  refine ⟨hc, ?_⟩
  cases htab : chernoffTable s (lawCoeffs s) d.thetas with
  | none => simp [htab] at hm
  | some tab =>
    refine ⟨tab, rfl, ?_⟩
    simp only [htab] at hm
    cases hmk : d.marks with
    | nil => simp [hmk] at hm
    | cons m0 rest =>
      obtain ⟨a0, S0⟩ := m0
      rw [hmk] at hch hm
      obtain ⟨b, -, hlast⟩ := runOps_of_chunksOk (lawEnv s) (lawOps s d.windows d.kmax) rest a0 S0 hch
      simp only [List.head?_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hm
      obtain ⟨⟨⟨⟨⟨⟨⟨hmass, hlw⟩, hw⟩, hlk⟩, hk⟩, ht0⟩, ht1⟩, ⟨⟨⟨ha0, hS0⟩, hb⟩, hat⟩, hX⟩ := hm
      subst ha0 hS0 hb
      rw [Nat.sub_zero, List.drop_zero, List.take_length] at hat hX
      exact ⟨hmass, hlw, hw, hlk, hk, ht0, ht1, hat, hX⟩

end leanSphincs.Rom.LoadLaw
