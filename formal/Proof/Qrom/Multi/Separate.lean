module

public import Proof.Qrom.Multi.Tapes

@[expose] public section

/-!
# The separate forecast

The separate forecast appends to each user's disclosures `d u` an independent uniform stream of
`k u` kept views, for a residual budget vector `k` (initially `fun _ => s`). A request at `u` needs
`0 < k u` and consumes one view of `u`'s stream only. Tapes are dependent functions
`(u : Fin n) → Fin (k u) → V`; the requested stream is split off at `u` with `Equiv.piSplitAt`
and its head by `Fin.cons`. The spectator streams are averaged first (`spectate`), a monotone
function of the requested user's multiset that ignores the requested user's disclosures and depends
on the budget only off the requested user (`separate_expect_split`). Unused views only enlarge
monotone quantities; a future stream is never conditioned on its user being selected.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open StaticWave.Cut

variable {n : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- The completion average of independent per-user streams of lengths `k`. -/
noncomputable def sepAvg (k : Fin n → ℕ) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) : ℝ≥0∞ :=
  avg fun t : (u : Fin n) → Fin (k u) → V => Φ fun u => d u + (List.ofFn (t u) : Multiset V)

/-- The disclosures with `m` at `u` and the spectators' completed streams elsewhere. -/
def splitVec (d : Fin n → Multiset V) (u : Fin n) {κ : {w // w ≠ u} → ℕ} (m : Multiset V)
    (s : (w : {w // w ≠ u}) → Fin (κ w) → V) : Fin n → Multiset V :=
  fun w => if hw : w = u then m else d w + (List.ofFn (s ⟨w, hw⟩) : Multiset V)

/-- The spectator average at `u`, a function of `u`'s multiset. -/
noncomputable def spectate (d : Fin n → Multiset V) (u : Fin n) (κ : {w // w ≠ u} → ℕ)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (m : Multiset V) : ℝ≥0∞ :=
  avg fun s : (w : {w // w ≠ u}) → Fin (κ w) → V => Φ (splitVec d u m s)

theorem splitVec_update (d : Fin n → Multiset V) (u : Fin n) {κ : {w // w ≠ u} → ℕ}
    (x m : Multiset V) (s : (w : {w // w ≠ u}) → Fin (κ w) → V) :
    splitVec (Function.update d u x) u m s = splitVec d u m s := by
  funext w
  unfold splitVec
  split_ifs with hw
  · rfl
  · rw [Function.update_of_ne hw]

theorem spectate_update (d : Fin n → Multiset V) (u : Fin n) (κ : {w // w ≠ u} → ℕ)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (x : Multiset V) :
    spectate (Function.update d u x) u κ Φ = spectate d u κ Φ := by
  funext m
  simp only [spectate, splitVec_update]

theorem splitVec_mono (d : Fin n → Multiset V) (u : Fin n) {κ : {w // w ≠ u} → ℕ}
    {m m' : Multiset V} (h : m ≤ m') (s : (w : {w // w ≠ u}) → Fin (κ w) → V) :
    splitVec d u m s ≤ splitVec d u m' s := fun w => by
  unfold splitVec
  split_ifs
  · exact h
  · exact le_rfl

theorem spectate_mono (d : Fin n → Multiset V) (u : Fin n) (κ : {w // w ≠ u} → ℕ)
    {Φ : (Fin n → Multiset V) → ℝ≥0∞} (hΦ : Monotone Φ) :
    Base.Domination.Monotone' (spectate d u κ Φ) :=
  fun _ _ h => avg_mono fun s => hΦ (splitVec_mono d u h s)

/-- **Average the spectator streams first.** The completion average is the scalar forecast of
the requested user's stream against the spectator average. -/
theorem sepAvg_split (k : Fin n → ℕ) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (u : Fin n) :
    sepAvg k d Φ = forecast (spectate d u (fun w => k w.1) Φ) (d u) (k u) := by
  unfold sepAvg forecast spectate
  calc _ = avg fun t : (w : Fin n) → Fin (k w) → V =>
        (fun p : (Fin (k u) → V) × ((w : {w // w ≠ u}) → Fin (k w.1) → V) =>
          Φ (splitVec d u (d u + (List.ofFn p.1 : Multiset V)) p.2))
          (Equiv.piSplitAt u (fun w => Fin (k w) → V) t) := by
        refine avg_congr fun t => congrArg Φ (funext fun w => ?_)
        simp only [Equiv.piSplitAt, Equiv.coe_fn_mk, splitVec]
        split_ifs with hw
        · subst hw; rfl
        · rfl
    _ = _ := (avg_equiv (Equiv.piSplitAt u (fun w => Fin (k w) → V))
        (fun p : (Fin (k u) → V) × ((w : {w // w ≠ u}) → Fin (k w.1) → V) =>
          Φ (splitVec d u (d u + (List.ofFn p.1 : Multiset V)) p.2))).trans (avg_prod _)

/-- The head of `u`'s stream is one uniform view; spectators are unchanged. -/
theorem sepAvg_head (k : Fin n → ℕ) (u : Fin n) (hk : 0 < k u) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) :
    (avg fun v : V => sepAvg (Function.update k u (k u - 1)) (Function.update d u (d u + {v})) Φ) =
      sepAvg k d Φ := by
  have hκ : (fun w : {w // w ≠ u} => Function.update k u (k u - 1) w.1) = fun w => k w.1 :=
    funext fun w => Function.update_of_ne w.2 _ _
  simp only [sepAvg_split _ _ Φ u, hκ, spectate_update, Function.update_self]
  rw [← forecast_succ, Nat.sub_add_cancel hk]

/-- The separate forecast at residual budget vector `k`. -/
@[reducible] def Tapes.separate (n : ℕ) (V : Type) [Fintype V] [Nonempty V] : Tapes n V where
  Res := Fin n → ℕ
  Tape k := (u : Fin n) → Fin (k u) → V
  fintype _ := inferInstance
  nonempty _ := inferInstance
  complete _ t d := fun u => d u + (List.ofFn (t u) : Multiset V)
  le_complete _ _ _ _ := Multiset.le_add_right _ _
  complete_mono _ _ _ _ h u := add_le_add_left (h u) _
  Allows k u := 0 < k u
  step k u := Function.update k u (k u - 1)
  head _ u hk d Φ _ := (sepAvg_head _ u hk d Φ).le

/-- The separate completion average splits at any user. -/
theorem separate_expect (k : Fin n → ℕ) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) : (Tapes.separate n V).expect k d Φ = sepAvg k d Φ := rfl

theorem separate_allows {k : Fin n → ℕ} {u : Fin n} : (Tapes.separate n V).Allows k u ↔ 0 < k u :=
  Iff.rfl

theorem separate_step (k : Fin n → ℕ) (u : Fin n) :
    (Tapes.separate n V).step k u = Function.update k u (k u - 1) := rfl

end leanSphincs.QuantumGame.Multi
