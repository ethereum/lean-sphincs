module

public import Proof.Rom.Game
public import Proof.Reduction.ShortInputs
public import Proof.Quantum.Games.Average
public import Proof.Quantum.Games.Encoding

@[expose] public section

/-!
# The lazy random oracles as an average over tables on short inputs

In the game of `Proof/Rom/Game.lean` Keccak-256 and SHAKE256 are lazily sampled random oracles on all
byte strings. Every computation over them (`prEvent_lazy`) sees the same law of events as the average,
over two uniform tables `H : Address → DigestResponse` and `X : Address → ExpansionResponse`, of runs in
which a short input `x` (`Short.IsShort`, at most `842` bytes) is answered by `eH (H (address x))`, resp.
`eX (X (address x))`, and a long input by the lazy oracle (`splitImpl`). Both answer types are converted by
arbitrary equivalences `eH`, `eX`; `address` is injective on short inputs. The tables are averaged with
`QuantumGame.avg`, a finite sum; no sampler of a table is unfolded.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Quantum.RomAverage

open QuantumBridge Security.Short QuantumGame

variable [Params]

/-- The joint cache of the two lazy oracles. -/
abbrev Cache := QueryCache HashesSpec

/-- Keccak-256 answers of the short inputs, read from a table on addresses. -/
def keccakAt (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput)
    (H : Address → _root_.Quantum.Qrom.DigestResponse) (x : HashInput) : HashOutput :=
  eH (H (address x))

/-- SHAKE256 answers of the short inputs, read from a table on addresses. -/
def shakeAt (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (x : HashInput) : ShakeOutput :=
  eX (X (address x))

/-- The two oracles: short inputs answered by fixed functions, long ones by the lazy oracle. -/
noncomputable def hashSplit (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) :
    QueryImpl HashesSpec (StateT Cache ProbComp)
  | .inl x => if IsShort x then pure (f x) else randomOracle (spec := HashesSpec) (.inl x)
  | .inr x => if IsShort x then pure (g x) else randomOracle (spec := HashesSpec) (.inr x)

/-- The lazy oracles of the game, without its cost. -/
noncomputable def lazyImpl : QueryImpl HashWorld (StateT Cache ProbComp) :=
  unifFwdImpl HashesSpec + (randomOracle : QueryImpl HashesSpec (StateT Cache ProbComp))

/-- Private draws forwarded, short inputs read from `f` and `g`, long inputs lazily sampled. -/
noncomputable def splitImpl (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) :
    QueryImpl HashWorld (StateT Cache ProbComp) :=
  unifFwdImpl HashesSpec + hashSplit f g

/-- The splitting depends on the fixed functions only at short inputs. -/
theorem splitImpl_congr {f f' : HashInput → HashOutput} {g g' : HashInput → ShakeOutput}
    (hf : ∀ x, IsShort x → f x = f' x) (hg : ∀ x, IsShort x → g x = g' x) :
    splitImpl f g = splitImpl f' g' := by
  unfold splitImpl
  congr 1
  funext t
  rcases t with x | x
  · by_cases hx : IsShort x
    · simp only [hashSplit, hx, ↓reduceIte, hf x hx]
    · simp only [hashSplit, hx, ↓reduceIte]
  · by_cases hx : IsShort x
    · simp only [hashSplit, hx, ↓reduceIte, hg x hx]
    · simp only [hashSplit, hx, ↓reduceIte]

/-! ### Cache bookkeeping -/

/-- The input of a hash query. -/
def inputOf : HashesSpec.Domain → HashInput
  | .inl x => x
  | .inr x => x

/-- The cached answers at long inputs. -/
def longPart (c : Cache) : Cache :=
  QueryCache.ofFn fun t => if IsShort (inputOf t) then none else c t

theorem longPart_empty : longPart (∅ : Cache) = ∅ := by
  refine QueryCache.ext fun t => ?_
  simp [longPart, QueryCache.ofFn_apply, QueryCache.empty_apply]

theorem longPart_apply_long (c : Cache) {t : HashesSpec.Domain} (h : ¬IsShort (inputOf t)) :
    longPart c t = c t := by
  simp [longPart, QueryCache.ofFn_apply, h]

theorem longPart_cacheQuery_short (c : Cache) {t : HashesSpec.Domain} (h : IsShort (inputOf t))
    (u : HashesSpec.Range t) : longPart (c.cacheQuery t u) = longPart c := by
  refine QueryCache.ext fun t' => ?_
  simp only [longPart, QueryCache.ofFn_apply]
  split
  · rfl
  · rename_i h'
    have hne : t' ≠ t := fun he => h' (he ▸ h)
    rw [QueryCache.cacheQuery_of_ne _ _ hne]

theorem longPart_cacheQuery_long (c : Cache) {t : HashesSpec.Domain} (h : ¬IsShort (inputOf t))
    (u : HashesSpec.Range t) : longPart (c.cacheQuery t u) = (longPart c).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases he : t' = t
  · subst he
    simp only [longPart, QueryCache.ofFn_apply, h, ↓reduceIte, QueryCache.cacheQuery_self]
  · simp only [longPart, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ he]

/-- Cached Keccak-256 answers override the table. -/
def keccakOv (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput) (c : Cache)
    (H : Address → _root_.Quantum.Qrom.DigestResponse) (x : HashInput) : HashOutput :=
  ((c (.inl x) : Option HashOutput)).getD (keccakAt eH H x)

/-- Cached SHAKE256 answers override the table. -/
def shakeOv (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput) (c : Cache)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (x : HashInput) : ShakeOutput :=
  ((c (.inr x) : Option ShakeOutput)).getD (shakeAt eX X x)

theorem keccakOv_empty (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput)
    (H : Address → _root_.Quantum.Qrom.DigestResponse) : keccakOv eH ∅ H = keccakAt eH H := rfl

theorem shakeOv_empty (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) : shakeOv eX ∅ X = shakeAt eX X := rfl

/-! ### Averages -/

section Avg

variable {T S R A : Type} [Fintype T] [Fintype S] [Fintype R] [Fintype A] [Nonempty A]

theorem sum_mul_avg (w : R → ℝ≥0∞) (f : R → T → ℝ≥0∞) :
    ∑ a, w a * avg (f a) = avg fun t => ∑ a, w a * f a t := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Resampling one coordinate of a uniform table leaves the average unchanged. -/
theorem avg_avg_update {D : Type} [Fintype D] [DecidableEq D] (a : D) (Ψ : (D → A) → ℝ≥0∞) :
    avg (fun v : A => avg fun H : D → A => Ψ (Function.update H a v)) = avg Ψ := by
  let e := Equiv.funSplitAt a A
  have hupd : ∀ (H : D → A) (v : A), Function.update H a v = e.symm (v, (e H).2) := by
    intro H v
    funext j
    by_cases hj : j = a
    · subst hj
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have hin : ∀ v, avg (fun H : D → A => Ψ (Function.update H a v)) =
      avg fun r : {j // j ≠ a} → A => Ψ (e.symm (v, r)) := by
    intro v
    simp_rw [hupd]
    rw [← avg_equiv e.symm (fun H : D → A => Ψ (e.symm (v, (e H).2)))]
    simp only [Equiv.apply_symm_apply]
    rw [avg_prod (fun x : A × ({j // j ≠ a} → A) => Ψ (e.symm (v, x.2)))]
    exact avg_const (T := A) (avg fun r => Ψ (e.symm (v, r)))
  simp_rw [hin]
  rw [← avg_equiv e.symm Ψ, avg_prod (fun x => Ψ (e.symm x))]

/-- A uniform answer, written into a table through an equivalence, is a uniform table. -/
theorem avg_avg_update_equiv {D : Type} [Fintype D] [DecidableEq D] (a : D) (eq : A ≃ R)
    (Ψ : (D → A) → ℝ≥0∞) :
    avg (fun u : R => avg fun H : D → A => Ψ (Function.update H a (eq.symm u))) = avg Ψ := by
  rw [avg_equiv eq.symm (fun v => avg fun H : D → A => Ψ (Function.update H a v))]
  exact avg_avg_update a Ψ

end Avg

/-- An event after a uniform draw is the average over the drawn value. -/
theorem prEvent_uniform_bind {R β : Type} {_ : SampleableType R} [Fintype R] (g : R → ProbComp β)
    (p : β → Prop) : prEvent (p <$> (($ᵗ R) >>= g)) = avg fun u => prEvent (p <$> g u) := by
  rw [prEvent_bind_eq_sum_fintype, avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]

/-! ### The lazy oracles against the split tables -/

theorem run'_query_bind {α : Type} (impl : QueryImpl HashWorld (StateT Cache ProbComp))
    (t : HashWorld.Domain) (k : HashWorld.Range t → OracleComp HashWorld α) (s : Cache) :
    (simulateQ impl (liftM (HashWorld.query t) >>= k)).run' s =
      ((impl t).run s >>= fun r => (simulateQ impl (k r.1)).run' r.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem unifFwd_run (n : unifSpec.Domain) (s : Cache) :
    (unifFwdImpl HashesSpec n).run s =
      ((liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s)) := by
  rw [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM]
  rfl

theorem lazy_inl_run (n : ℕ) (s : Cache) :
    (lazyImpl (.inl n)).run s =
      ((liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s)) :=
  unifFwd_run n s

theorem split_inl_run (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) (n : ℕ)
    (s : Cache) :
    (splitImpl f g (.inl n)).run s =
      ((liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s)) :=
  unifFwd_run n s

theorem lazy_inr_run (t : HashesSpec.Domain) (s : Cache) :
    (lazyImpl (.inr t)).run s = (randomOracle (spec := HashesSpec) t).run s := rfl

theorem split_inr_run (f : HashInput → HashOutput) (g : HashInput → ShakeOutput)
    (t : HashesSpec.Domain) (s : Cache) :
    (splitImpl f g (.inr t)).run s = (hashSplit f g t).run s := rfl

section Main

variable (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput)
  (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput)

/-- The split run from the long part of a cache, with the short cached answers overriding the tables. -/
noncomputable def splitFrom {α : Type} (oa : OracleComp HashWorld α) (c : Cache)
    (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) : ProbComp α :=
  (simulateQ (splitImpl (keccakOv eH c H) (shakeOv eX c X)) oa).run' (longPart c)

theorem keccakOv_cacheQuery_short (hb : bound ≤ 842) (c : Cache) {x : HashInput}
    (hx : IsShort x) (hc : c (.inl x) = none) (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (u : HashOutput) (y : HashInput) (hy : IsShort y) :
    keccakOv eH (c.cacheQuery (.inl x) u) H y =
      keccakOv eH c (Function.update H (address x) (eH.symm u)) y := by
  by_cases he : y = x
  · subst he
    simp [keccakOv, keccakAt, QueryCache.cacheQuery_self, hc]
  · have hne : (Sum.inl y : HashesSpec.Domain) ≠ .inl x := fun h => he (Sum.inl.inj h)
    have ha : address y ≠ address x := fun h =>
      he (address_inj (le_trans hy hb) (le_trans hx hb) h)
    simp only [keccakOv, keccakAt, QueryCache.cacheQuery_of_ne _ _ hne,
      Function.update_of_ne ha]

theorem shakeOv_cacheQuery_short (hb : bound ≤ 842) (c : Cache) {x : HashInput}
    (hx : IsShort x) (hc : c (.inr x) = none) (X : Address → _root_.Quantum.Qrom.ExpansionResponse)
    (u : ShakeOutput) (y : HashInput) (hy : IsShort y) :
    shakeOv eX (c.cacheQuery (.inr x) u) X y =
      shakeOv eX c (Function.update X (address x) (eX.symm u)) y := by
  by_cases he : y = x
  · subst he
    simp [shakeOv, shakeAt, QueryCache.cacheQuery_self, hc]
  · have hne : (Sum.inr y : HashesSpec.Domain) ≠ .inr x := fun h => he (Sum.inr.inj h)
    have ha : address y ≠ address x := fun h =>
      he (address_inj (le_trans hy hb) (le_trans hx hb) h)
    simp only [shakeOv, shakeAt, QueryCache.cacheQuery_of_ne _ _ hne,
      Function.update_of_ne ha]

theorem keccakOv_cacheQuery_other (c : Cache) {t : HashesSpec.Domain}
    (h : ∀ y, IsShort y → (Sum.inl y : HashesSpec.Domain) ≠ t) (u : HashesSpec.Range t)
    (H : Address → _root_.Quantum.Qrom.DigestResponse) (y : HashInput) (hy : IsShort y) :
    keccakOv eH (c.cacheQuery t u) H y = keccakOv eH c H y := by
  simp only [keccakOv, QueryCache.cacheQuery_of_ne _ _ (h y hy)]

theorem shakeOv_cacheQuery_other (c : Cache) {t : HashesSpec.Domain}
    (h : ∀ y, IsShort y → (Sum.inr y : HashesSpec.Domain) ≠ t) (u : HashesSpec.Range t)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (y : HashInput) (hy : IsShort y) :
    shakeOv eX (c.cacheQuery t u) X y = shakeOv eX c X y := by
  simp only [shakeOv, QueryCache.cacheQuery_of_ne _ _ (h y hy)]

/-- Lazy sampling from any cache is the average over tables of the split run. -/
theorem prEvent_lazy_from (hb : bound ≤ 842) {α : Type} (oa : OracleComp HashWorld α)
    (p : α → Prop) (c : Cache) :
    prEvent (p <$> (simulateQ lazyImpl oa).run' c) =
      avg fun H => avg fun X => prEvent (p <$> splitFrom eH eX oa c H X) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [splitFrom, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      rw [avg_const, avg_const]
  | query_bind t k ih =>
      simp only [splitFrom] at ih ⊢
      rw [run'_query_bind]
      simp_rw [run'_query_bind]
      rcases t with n | (x | x)
      · -- a private draw
        simp only [lazy_inl_run, split_inl_run, bind_assoc, pure_bind]
        rw [prEvent_bind_eq_sum_fintype]
        simp_rw [prEvent_bind_eq_sum_fintype, ih _ c]
        simp_rw [sum_mul_avg]
      · -- Keccak-256
        simp only [lazy_inr_run, split_inr_run]
        by_cases hx : IsShort x
        · simp only [hashSplit, hx, ↓reduceIte, StateT.run_pure, pure_bind]
          rw [randomOracle.run_eq]
          rcases hc : c (.inl x) with _ | v
          · simp only [bind_assoc, pure_bind]
            rw [prEvent_uniform_bind]
            simp_rw [ih _ (c.cacheQuery (.inl x) _),
              longPart_cacheQuery_short c (t := .inl x) hx]
            have hrw : ∀ (u : HashOutput) (H : Address → _root_.Quantum.Qrom.DigestResponse)
                (X : Address → _root_.Quantum.Qrom.ExpansionResponse),
                prEvent (p <$> (simulateQ (splitImpl (keccakOv eH (c.cacheQuery (.inl x) u) H)
                    (shakeOv eX (c.cacheQuery (.inl x) u) X)) (k u)).run' (longPart c)) =
                  (fun H' => prEvent (p <$> (simulateQ (splitImpl (keccakOv eH c H')
                    (shakeOv eX c X)) (k (keccakOv eH c H' x))).run' (longPart c)))
                    (Function.update H (address x) (eH.symm u)) := by
              intro u H X
              have hk : keccakOv eH c (Function.update H (address x) (eH.symm u)) x = u := by
                simp [keccakOv, keccakAt, hc]
              simp only [hk]
              rw [splitImpl_congr (keccakOv_cacheQuery_short eH hb c hx hc H u)
                (shakeOv_cacheQuery_other eX c (t := .inl x) (fun _ _ => by simp) u X)]
            simp_rw [hrw]
            exact avg_avg_update_equiv (address x) eH (fun H' => avg fun X =>
              prEvent (p <$> (simulateQ (splitImpl (keccakOv eH c H') (shakeOv eX c X))
                (k (keccakOv eH c H' x))).run' (longPart c)))
          · simp only [pure_bind]
            rw [ih v c]
            have hk : ∀ H, keccakOv eH c H x = v := fun H => by simp [keccakOv, hc]
            simp only [hk]
        · simp only [hashSplit, hx, ↓reduceIte]
          simp only [randomOracle.run_eq, longPart_apply_long c (t := .inl x) hx]
          rcases hc : c (.inl x) with _ | v
          · simp only [bind_assoc, pure_bind]
            rw [prEvent_uniform_bind]
            simp_rw [prEvent_uniform_bind, ih _ (c.cacheQuery (.inl x) _),
              longPart_cacheQuery_long c (t := .inl x) hx]
            have hne : ∀ y, IsShort y → (Sum.inl y : HashesSpec.Domain) ≠ .inl x :=
              fun y hy he => hx (Sum.inl.inj he ▸ hy)
            have hne' : ∀ y, IsShort y → (Sum.inr y : HashesSpec.Domain) ≠ .inl x :=
              fun _ _ => Sum.inr_ne_inl
            have hrw : ∀ (u : HashOutput) (H : Address → _root_.Quantum.Qrom.DigestResponse)
                (X : Address → _root_.Quantum.Qrom.ExpansionResponse),
                splitImpl (keccakOv eH (c.cacheQuery (.inl x) u) H)
                    (shakeOv eX (c.cacheQuery (.inl x) u) X) =
                  splitImpl (keccakOv eH c H) (shakeOv eX c X) := fun u H X =>
              splitImpl_congr (keccakOv_cacheQuery_other eH c hne u H)
                (shakeOv_cacheQuery_other eX c hne' u X)
            simp_rw [hrw]
            rw [avg_comm]
            exact avg_congr fun H => avg_comm _
          · simp only [pure_bind]
            rw [ih v c]
      · -- SHAKE256
        simp only [lazy_inr_run, split_inr_run]
        by_cases hx : IsShort x
        · simp only [hashSplit, hx, ↓reduceIte, StateT.run_pure, pure_bind]
          rw [randomOracle.run_eq]
          rcases hc : c (.inr x) with _ | v
          · simp only [bind_assoc, pure_bind]
            rw [prEvent_uniform_bind]
            simp_rw [ih _ (c.cacheQuery (.inr x) _),
              longPart_cacheQuery_short c (t := .inr x) hx]
            have hrw : ∀ (u : ShakeOutput) (H : Address → _root_.Quantum.Qrom.DigestResponse)
                (X : Address → _root_.Quantum.Qrom.ExpansionResponse),
                prEvent (p <$> (simulateQ (splitImpl (keccakOv eH (c.cacheQuery (.inr x) u) H)
                    (shakeOv eX (c.cacheQuery (.inr x) u) X)) (k u)).run' (longPart c)) =
                  (fun X' => prEvent (p <$> (simulateQ (splitImpl (keccakOv eH c H)
                    (shakeOv eX c X')) (k (shakeOv eX c X' x))).run' (longPart c)))
                    (Function.update X (address x) (eX.symm u)) := by
              intro u H X
              have hk : shakeOv eX c (Function.update X (address x) (eX.symm u)) x = u := by
                simp [shakeOv, shakeAt, hc]
              simp only [hk]
              rw [splitImpl_congr (keccakOv_cacheQuery_other eH c (t := .inr x)
                (fun _ _ => Sum.inl_ne_inr) u H)
                (shakeOv_cacheQuery_short eX hb c hx hc X u)]
            simp_rw [hrw]
            rw [avg_comm]
            exact avg_congr fun H => avg_avg_update_equiv (address x) eX (fun X' =>
              prEvent (p <$> (simulateQ (splitImpl (keccakOv eH c H) (shakeOv eX c X'))
                (k (shakeOv eX c X' x))).run' (longPart c)))
          · simp only [pure_bind]
            rw [ih v c]
            have hk : ∀ X, shakeOv eX c X x = v := fun X => by simp [shakeOv, hc]
            simp only [hk]
        · simp only [hashSplit, hx, ↓reduceIte]
          simp only [randomOracle.run_eq, longPart_apply_long c (t := .inr x) hx]
          rcases hc : c (.inr x) with _ | v
          · simp only [bind_assoc, pure_bind]
            rw [prEvent_uniform_bind]
            simp_rw [prEvent_uniform_bind, ih _ (c.cacheQuery (.inr x) _),
              longPart_cacheQuery_long c (t := .inr x) hx]
            have hne : ∀ y, IsShort y → (Sum.inr y : HashesSpec.Domain) ≠ .inr x :=
              fun y hy he => hx (Sum.inr.inj he ▸ hy)
            have hne' : ∀ y, IsShort y → (Sum.inl y : HashesSpec.Domain) ≠ .inr x :=
              fun _ _ => Sum.inl_ne_inr
            have hrw : ∀ (u : ShakeOutput) (H : Address → _root_.Quantum.Qrom.DigestResponse)
                (X : Address → _root_.Quantum.Qrom.ExpansionResponse),
                splitImpl (keccakOv eH (c.cacheQuery (.inr x) u) H)
                    (shakeOv eX (c.cacheQuery (.inr x) u) X) =
                  splitImpl (keccakOv eH c H) (shakeOv eX c X) := fun u H X =>
              splitImpl_congr (keccakOv_cacheQuery_other eH c hne' u H)
                (shakeOv_cacheQuery_other eX c hne u X)
            simp_rw [hrw]
            rw [avg_comm]
            exact avg_congr fun H => avg_comm _
          · simp only [pure_bind]
            rw [ih v c]

/-- **Lazy sampling is the average over tables.** From empty caches, every event of a computation
over the lazy oracles has the probability of the average, over uniform tables `H` and `X` on addresses,
of the run answering short inputs from the tables and long inputs lazily. -/
theorem prEvent_lazy (hb : bound ≤ 842) {α : Type} (oa : OracleComp HashWorld α) (p : α → Prop) :
    prEvent (p <$> (simulateQ lazyImpl oa).run' ∅) =
      avg fun H => avg fun X =>
        prEvent (p <$> (simulateQ (splitImpl (keccakAt eH H) (shakeAt eX X)) oa).run' ∅) := by
  rw [prEvent_lazy_from eH eX hb oa p ∅]
  simp only [splitFrom, keccakOv_empty, shakeOv_empty, longPart_empty]

end Main

end leanSphincs.Quantum.RomAverage
