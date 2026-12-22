module

public import Proof.Qrpm.Wide.Mix
public import Proof.Qrpm.Parallel.Weights

@[expose] public section

/-!
# Paired executions over sublayers of every width

`WPairs` is `Pairs` with the grouped program over `wmixSpec`, the signature with sublayers of
every width. A grouped program of one width `w` is embedded (`emb w`, the port `b` read as
`⟨w, b⟩`); the embedding keeps the channels and the masses (`run₂_emb`, `totalWeight_emb`), so a
pair of width `w` is a wide pair (`Pairs.toW`).
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M'] {N : ℕ}

/-! ## The embedding of one width -/

section emb

variable {L : LocalSig.{u, v}}

/-- The sublayer port `b` of width `w ≤ N` as the port `⟨w, b⟩`; local operations are kept. -/
def widthLens (w : Fin (N + 1)) :
    Lens (QuantumComp.toIPFunctor L (mixSpec X Z S M' w))
      (QuantumComp.toIPFunctor L (wmixSpec X Z S M' N)) where
  toFunA _
    | .prim o => .prim o
    | .query (.inl i) E ℓ => .query (.inl i) E ℓ
    | .query (.inr b) E ℓ => .query (.inr ⟨w, b⟩) E ℓ
  toFunB _ c := by
    rcases c with o | ⟨i | b, E, ℓ⟩
    · exact id
    · exact id
    · exact id
  src_eq _ c _ := by
    rcases c with o | ⟨i | b, E, ℓ⟩
    · rfl
    · rfl
    · rfl

/-- A grouped program of width `w`, over the sublayers of every width up to `N`. -/
def emb (w : Fin (N + 1)) {Ω : QReg → Type w} {A : QReg}
    (z : QuantumComp L (mixSpec X Z S M' w) Ω A) : QuantumComp L (wmixSpec X Z S M' N) Ω A :=
  IFreeM.mapLens (widthLens w) z

private theorem cast_bind' {I : Type*} {P : IPFunctor.Endo I} {Ω Ω' : I → Type} {i j : I}
    (e : i = j) (t : IFreeM P Ω i) (g : ∀ s, Ω s → IFreeM P Ω' s) :
    (e ▸ t).bind g = e ▸ t.bind g := by
  cases e
  rfl

private theorem mapLens_bind' {I : Type*} {P Q : IPFunctor.Endo I} (l : IPFunctor.Lens P Q)
    {Ω Ω' : I → Type} {s : I} (x : IFreeM P Ω s) (g : ∀ s', Ω s' → IFreeM P Ω' s') :
    (x.bind g).mapLens l = (x.mapLens l).bind fun s' y ↦ (g s' y).mapLens l := by
  induction x with
  | pure x => rfl
  | liftBind a r ih =>
    rw [IFreeM.bind_liftBind, IFreeM.mapLens_liftBind, IFreeM.mapLens_liftBind,
      IFreeM.bind_liftBind]
    congr 1
    funext d
    rw [ih, cast_bind']

theorem emb_bind (w : Fin (N + 1)) {A B C : QReg} {α β : Type}
    (x : QComp (mixSpec X Z S M' w) A B α) (k : α → QComp (mixSpec X Z S M' w) B C β) :
    emb w (QuantumComp₂.bind x k) = QuantumComp₂.bind (emb w x) fun a ↦ emb w (k a) := by
  refine (mapLens_bind' (widthLens w) x _).trans ?_
  congr 1
  funext s p
  rcases p with ⟨rfl, a⟩
  rfl

/-- **Charges transfer** along the embedding. -/
theorem isChargeBound_emb (w : Fin (N + 1)) {κ : (mixSpec X Z S M' w).Port → ℕ}
    {κ' : (wmixSpec X Z S M' N).Port → ℕ} (hl : ∀ i, κ' (.inl i) = κ (.inl i))
    (hr : ∀ b, κ' (.inr ⟨w, b⟩) = κ (.inr b)) {Ω : QReg → Type w} {A : QReg}
    {z : QuantumComp L (mixSpec X Z S M' w) Ω A} {n : ℕ}
    (h : IFreeM.IsChargeBound z (portCharge κ) n) :
    IFreeM.IsChargeBound (emb w z) (portCharge κ') n := by
  refine IFreeM.IsChargeBound.mapLens (widthLens w) ?_
  have he : (fun B c ↦ portCharge κ' B ((widthLens (L := L) (X := X) (Z := Z) (S := S)
      (M' := M') w).toFunA B c)) = portCharge κ := by
    funext B c
    rcases c with o | ⟨i | b, E, ℓ⟩
    · rfl
    · exact hl i
    · exact hr b
  rw [he]
  exact h

theorem emb_primBind (w : Fin (N + 1)) {A B : QReg} {α : Type} (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (mixSpec X Z S M' w) (LocalSig.instruments.{0}.next o c) B α) :
    emb w (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ emb w (k c) :=
  rfl

theorem emb_queryBind_inl (w : Fin (N + 1)) {A B : QReg} {α : Type}
    (i : (recHwSpec X Z S M').Port) (E : QReg) (ℓ : A ≃ (recHwSpec X Z S M').In i × E)
    (k : (recHwSpec X Z S M').Result i →
      QComp (mixSpec X Z S M' w) (QReg.of ((recHwSpec X Z S M').Out i × E)) B α) :
    emb w (QuantumComp₂.queryBind (spec := mixSpec X Z S M' w) (.inl i) E ℓ k) =
      QuantumComp₂.queryBind (spec := wmixSpec X Z S M' N) (.inl i) E ℓ fun r ↦ emb w (k r) :=
  rfl

theorem emb_queryBind_inr (w : Fin (N + 1)) {A B : QReg} {α : Type}
    (b : Fin w → SpongePort) (E : QReg) (ℓ : A ≃ QReg.of (Lane X Z b) × E)
    (k : Unit → QComp (mixSpec X Z S M' w) (QReg.of (QReg.of (Lane X Z b) × E)) B α) :
    emb w (QuantumComp₂.queryBind (spec := mixSpec X Z S M' w) (.inr b) E ℓ k) =
      QuantumComp₂.queryBind (spec := wmixSpec X Z S M' N) (.inr ⟨w, b⟩) E ℓ
        fun r ↦ emb w (k r) :=
  rfl

end emb

variable [AddCommGroup X] [AddCommGroup Z]

section runs

variable {R : QuantumRuntime (recHwSpec X Z S M')}
  (st : ∀ (w : ℕ) (b : (layerSpec X Z w).Port),
    SubInstrument ((layerSpec X Z w).In b × R.D) ((layerSpec X Z w).Out b × R.D) Unit)

/-- **The embedding keeps the channel** of runtimes with the same sublayer operators. -/
theorem run₂_emb (w : Fin (N + 1)) {A B : QReg} {α : Type}
    (z : QComp (mixSpec X Z S M' w) A B α) :
    (R.extend (t := wlayerSpec X Z N) fun b ↦ st b.1 b.2).run₂ .instruments (emb w z) =
      (R.extend (t := layerSpec X Z w) (st w)).run₂ .instruments z := by
  induction z using QuantumComp₂.inductionOn with
  | pure A a => rfl
  | primBind A B o k ih =>
    refine ((R.extend (t := wlayerSpec X Z N) fun b ↦ st b.1 b.2).run₂_primBind .instruments o
      (fun c ↦ emb w (k c))).trans ?_
    rw [run₂_primBind]
    exact congrArg _ (funext ih)
  | queryBind A B i E ℓ k ih =>
    rcases i with i | b
    · refine ((R.extend (t := wlayerSpec X Z N) fun b ↦ st b.1 b.2).run₂_queryBind .instruments
        (.inl i) E ℓ (fun r ↦ emb w (k r))).trans ?_
      rw [run₂_queryBind]
      exact congrArg _ (funext ih)
    · refine ((R.extend (t := wlayerSpec X Z N) fun b ↦ st b.1 b.2).run₂_queryBind .instruments
        (.inr ⟨w, b⟩) E ℓ (fun r ↦ emb w (k r))).trans ?_
      rw [run₂_queryBind]
      exact congrArg _ (funext ih)

/-- **The embedding keeps the total weight** of weights that agree on the embedded ports. -/
theorem totalWeight_emb (w : Fin (N + 1))
    (ww : ∀ i, Matrix ((wmixSpec X Z S M' N).In i × R.D) ((wmixSpec X Z S M' N).In i × R.D) ℂ →
      ℝ≥0∞)
    (wm : ∀ i, Matrix ((mixSpec X Z S M' w).In i × R.D) ((mixSpec X Z S M' w).In i × R.D) ℂ →
      ℝ≥0∞)
    (hl : ∀ i σ, ww (.inl i) σ = wm (.inl i) σ) (hr : ∀ b σ, ww (.inr ⟨w, b⟩) σ = wm (.inr b) σ)
    {A B : QReg} {α : Type} (z : QComp (mixSpec X Z S M' w) A B α)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    (R.extend (t := wlayerSpec X Z N) fun b ↦ st b.1 b.2).totalWeight .instruments ww (emb w z) ρ =
      (R.extend (t := layerSpec X Z w) (st w)).totalWeight .instruments wm z ρ := by
  induction z using QuantumComp₂.inductionOn with
  | pure A a =>
    erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, totalWeight_pure]
  | primBind A B o k ih =>
    rw [emb_primBind]
    erw [totalWeight_primBind, totalWeight_primBind]
    exact tsum_congr fun c ↦ ih c _
  | queryBind A B i E ℓ k ih =>
    rcases i with i | b
    · erw [emb_queryBind_inl]
      erw [totalWeight_queryBind, totalWeight_queryBind]
      exact congrArg₂ (· + ·) (hl i _) (tsum_congr fun r ↦ ih r _)
    · erw [emb_queryBind_inr]
      erw [totalWeight_queryBind, totalWeight_queryBind]
      exact congrArg₂ (· + ·) (hr b _) (tsum_congr fun r ↦ ih r _)

end runs

/-! ## The masses as finite sums of diagonal masses -/

section diag

omit [AddCommGroup X] [AddCommGroup Z] in
variable {M : Type} in
/-- Lane `j` of a sublayer, empty past its width. -/
def laneSetN (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) (j : ℕ) :
    Set (Lane X Z b × HwReg X Z M) :=
  {p | ∃ h : j < P, hidAt Hh Hk Hk' (b ⟨j, h⟩) (p.1.1 ⟨j, h⟩) p.2.2.1}

omit [AddCommGroup X] [AddCommGroup Z] in
theorem laneSetN_of_lt {M : Type} (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ}
    (b : Fin P → SpongePort) {j : ℕ} (h : j < P) :
    laneSetN (M := M) Hh Hk Hk' b j = laneSet Hh Hk Hk' b ⟨j, h⟩ := by
  ext p
  simp [laneSetN, laneSet, h]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem laneSetN_of_le {M : Type} (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ}
    (b : Fin P → SpongePort) {j : ℕ} (h : P ≤ j) : laneSetN (M := M) Hh Hk Hk' b j = ∅ := by
  ext p
  simp only [laneSetN, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨h', _⟩ ↦ absurd h' (Nat.not_lt.2 h)

variable (S M') in
/-- The sets of the wide lane mass: the scalar sponge sets at `none`, lane `j` of a sublayer at
`some j` (empty past the width of the sublayer). -/
def wlaneC (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    Option (Fin N) → ∀ i : (wmixSpec X Z S M' N).Port,
      Set ((wmixSpec X Z S M' N).In i × QReg.of (HwReg X Z (Finset S × M')))
  | none, .inl i => if extCls X Z (Finset S × M') (recSpec S M') i = false then
      extHidSet Hh Hk Hk' i else ∅
  | none, .inr _ => ∅
  | some _, .inl _ => ∅
  | some j, .inr b => laneSetN Hh Hk Hk' b.2 j.1

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_fin_extend {w : ℕ} (hw : w ≤ N) (f : Fin w → ℝ≥0∞) :
    ∑ j : Fin N, (if h : j.1 < w then f ⟨j.1, h⟩ else 0) = ∑ j, f j := by
  let g : ℕ → ℝ≥0∞ := fun k ↦ if h : k < w then f ⟨k, h⟩ else 0
  have h1 : ∑ j : Fin N, (if h : j.1 < w then f ⟨j.1, h⟩ else 0) = ∑ j : Fin N, g j := rfl
  have h2 : ∑ j, f j = ∑ j : Fin w, g j := Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g N, Fin.sum_univ_eq_sum_range g w]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hw) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hk
  simp [g, Nat.not_lt.2 hk]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem wmixLaneMass_eq (Hh : Set Z) (Hk Hk' : Set X) :
    wmixLaneMass S M' N Hh Hk Hk' =
      fun i σ ↦ ∑ c, diagMass (wlaneC S M' N Hh Hk Hk' c i) σ := by
  funext i σ
  rw [Fintype.sum_option]
  rcases i with i | b
  · simp only [wlaneC, diagMass_empty, Finset.sum_const_zero, add_zero]
    exact congrFun (congrFun (portMass_eq_diagMass
      (fun i ↦ extCls X Z (Finset S × M') (recSpec S M') i = false) Hh Hk Hk') i) σ
  · simp only [wlaneC, diagMass_empty, zero_add]
    refine (sum_fin_extend (Nat.lt_succ_iff.1 b.1.2)
      fun j ↦ diagMass (laneSet Hh Hk Hk' b.2 j) σ).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j.1 < b.1.1
    · rw [dite_eq_left h, laneSetN_of_lt _ _ _ _ h]
      rfl
    · rw [dite_eq_right h, laneSetN_of_le _ _ _ _ (Nat.not_lt.1 h)]
      exact (diagMass_empty _).symm

variable (S M') in
/-- The sets of the wide read mass. -/
def wreadC (N : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    Unit → ∀ i : (wmixSpec X Z S M' N).Port,
      Set ((wmixSpec X Z S M' N).In i × QReg.of (HwReg X Z (Finset S × M')))
  | _, .inl i => if extCls X Z (Finset S × M') (recSpec S M') i = true then
      extHidSet Hh Hk Hk' i else ∅
  | _, .inr _ => ∅

omit [AddCommGroup X] [AddCommGroup Z] in
theorem wmixReadMass_eq (Hh : Set Z) (Hk Hk' : Set X) :
    wmixReadMass (S := S) (M' := M') N Hh Hk Hk' =
      fun i σ ↦ ∑ c, diagMass (wreadC S M' N Hh Hk Hk' c i) σ := by
  funext i σ
  rcases i with i | b
  · simp only [wreadC, Finset.univ_unique, Finset.sum_singleton]
    exact congrFun (congrFun (portMass_eq_diagMass
      (fun i ↦ extCls X Z (Finset S × M') (recSpec S M') i = true) Hh Hk Hk') i) σ
  · simp only [wreadC, diagMass_empty, Finset.sum_const_zero]
    rfl

end diag

/-! ## Wide pairs -/

variable [Nonempty X] [Nonempty Z]

/-- **Paired executions over sublayers of every width up to `N`**: `Pairs` with the grouped
program over `wmixSpec`. -/
structure WPairs (N : ℕ) (m₀ : Finset S × M') {A B : QReg} {α : Type}
    (z : QComp (wmixSpec X Z S M' N) A B α) (x : QComp (recHwSpec X Z S M') A B α) : Prop where
  run2 : (wmixR X Z N m₀).run₂ .instruments z = (runtimeR m₀).run₂ .instruments x
  run1 : ∀ L : Hw X Z,
    (wmix1R X Z N L m₀).run₂ .instruments z = (runtime1R X Z L m₀).run₂ .instruments x
  lane : ∀ (Hh : Set Z) (Hk Hk' : Set X) (ρ : St X Z S M' A), ρ.PosSemidef →
    (wmixR X Z N m₀).totalWeight .instruments (wmixLaneMass S M' N Hh Hk Hk') z ρ ≤
      (runtimeR m₀).totalWeight .instruments (spongeMass Hh Hk Hk') x ρ
  read : ∀ (Hh : Set Z) (Hk Hk' : Set X) (ρ : St X Z S M' A), ρ.PosSemidef →
    (wmixR X Z N m₀).totalWeight .instruments (wmixReadMass N Hh Hk Hk') z ρ ≤
      (runtimeR m₀).totalWeight .instruments (readMass Hh Hk Hk') x ρ

/-- **A pair of one width is a wide pair**, through the embedding. -/
theorem Pairs.toW {w : Fin (N + 1)} {m₀ : Finset S × M'} {A B : QReg} {α : Type}
    {z : QComp (mixSpec X Z S M' w) A B α} {x : QComp (recHwSpec X Z S M') A B α}
    (h : Pairs w m₀ z x) : WPairs N m₀ (emb w z) x where
  run2 := (run₂_emb (R := runtimeR m₀) (fun w ↦ layerStep2 X Z (Finset S × M') w) w z).trans
    h.run2
  run1 L := (run₂_emb (R := runtime1R X Z L m₀) (fun w ↦ layerStep1 X Z (Finset S × M') L w) w
    z).trans (h.run1 L)
  lane Hh Hk Hk' ρ hρ :=
    le_of_eq_of_le (totalWeight_emb (R := runtimeR m₀) (fun w ↦ layerStep2 X Z (Finset S × M') w)
      w (wmixLaneMass S M' N Hh Hk Hk') (mixLaneMass S M' w Hh Hk Hk')
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z ρ) (h.lane Hh Hk Hk' ρ hρ)
  read Hh Hk Hk' ρ hρ :=
    le_of_eq_of_le (totalWeight_emb (R := runtimeR m₀) (fun w ↦ layerStep2 X Z (Finset S × M') w)
      w (wmixReadMass N Hh Hk Hk') (mixReadMass w Hh Hk Hk')
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z ρ) (h.read Hh Hk Hk' ρ hρ)

namespace WPairs

variable {m₀ : Finset S × M'} {A B C : QReg} {α β : Type}

theorem pure (a : α) :
    WPairs N m₀ (QuantumComp₂.pure a : QComp (wmixSpec X Z S M' N) A A α)
      (QuantumComp₂.pure a : QComp (recHwSpec X Z S M') A A α) where
  run2 := by rw [run₂_pure, run₂_pure]; rfl
  run1 _ := by rw [run₂_pure, run₂_pure]; rfl
  lane _ _ _ ρ _ := by
    erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, totalWeight_pure]
  read _ _ _ ρ _ := by
    erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, totalWeight_pure]

/-- **Sequencing.** -/
theorem bind {z : QComp (wmixSpec X Z S M' N) A B α} {x : QComp (recHwSpec X Z S M') A B α}
    {kz : α → QComp (wmixSpec X Z S M' N) B C β} {kx : α → QComp (recHwSpec X Z S M') B C β}
    (h : WPairs N m₀ z x) (hk : ∀ a, WPairs N m₀ (kz a) (kx a)) :
    WPairs N m₀ (z.bind kz) (x.bind kx) where
  run2 := by
    rw [run₂_bind, run₂_bind, h.run2]
    exact congrArg _ (funext fun a ↦ (hk a).run2)
  run1 L := by
    rw [run₂_bind, run₂_bind, h.run1 L]
    exact congrArg _ (funext fun a ↦ (hk a).run1 L)
  lane Hh Hk Hk' ρ hρ := by
    have e1 := totalWeight_bind₂_of_eq (wmixR X Z N m₀) .instruments _
      (wmixLaneMass_eq Hh Hk Hk') z kz hρ
    have e2 := totalWeight_bind₂_of_eq (runtimeR (X := X) (Z := Z) m₀) .instruments _
      (portMass_eq_sumDiag _ Hh Hk Hk' : spongeMass (S := S) (M' := M') Hh Hk Hk' = _) x kx hρ
    refine (le_of_eq e1).trans (le_of_le_of_eq ?_ e2.symm)
    refine add_le_add (h.lane Hh Hk Hk' ρ hρ) (tsum_le_tsum fun a ↦ ?_)
    have ha := (hk a).lane Hh Hk Hk' _
      (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).posSemidef_branch_apply a hρ)
    rw [h.run2]
    exact ha
  read Hh Hk Hk' ρ hρ := by
    have e1 := totalWeight_bind₂_of_eq (wmixR X Z N m₀) .instruments _
      (wmixReadMass_eq Hh Hk Hk') z kz hρ
    have e2 := totalWeight_bind₂_of_eq (runtimeR (X := X) (Z := Z) m₀) .instruments _
      (portMass_eq_sumDiag _ Hh Hk Hk' : readMass (S := S) (M' := M') Hh Hk Hk' = _) x kx hρ
    refine (le_of_eq e1).trans (le_of_le_of_eq ?_ e2.symm)
    refine add_le_add (h.read Hh Hk Hk' ρ hρ) (tsum_le_tsum fun a ↦ ?_)
    have ha := (hk a).read Hh Hk Hk' _
      (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).posSemidef_branch_apply a hρ)
    rw [h.run2]
    exact ha

/-- **A local operation.** -/
theorem primBind (o : LocalSig.instruments.{0}.Op A)
    {kz : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (wmixSpec X Z S M' N) (LocalSig.instruments.{0}.next o c) B α}
    {kx : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (recHwSpec X Z S M') (LocalSig.instruments.{0}.next o c) B α}
    (hk : ∀ c, WPairs N m₀ (kz c) (kx c)) :
    WPairs N m₀ (QuantumComp₂.primBind o kz) (QuantumComp₂.primBind o kx) where
  run2 := by
    rw [run₂_primBind, run₂_primBind]
    exact congrArg _ (funext fun c ↦ (hk c).run2)
  run1 L := by
    rw [run₂_primBind, run₂_primBind]
    exact congrArg _ (funext fun c ↦ (hk c).run1 L)
  lane Hh Hk Hk' ρ hρ := by
    erw [totalWeight_primBind, totalWeight_primBind]
    exact tsum_le_tsum fun c ↦ (hk c).lane Hh Hk Hk' _
      (((LocalSig.Interp.instruments o).frame _).posSemidef_branch_apply c hρ)
  read Hh Hk Hk' ρ hρ := by
    erw [totalWeight_primBind, totalWeight_primBind]
    exact tsum_le_tsum fun c ↦ (hk c).read Hh Hk Hk' _
      (((LocalSig.Interp.instruments o).frame _).posSemidef_branch_apply c hρ)

/-- **A call at an old port.** -/
theorem queryBind_inl (i : (recHwSpec X Z S M').Port) (E : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M').In i × E)
    {kz : (recHwSpec X Z S M').Result i →
      QComp (wmixSpec X Z S M' N) (QReg.of ((recHwSpec X Z S M').Out i × E)) B α}
    {kx : (recHwSpec X Z S M').Result i →
      QComp (recHwSpec X Z S M') (QReg.of ((recHwSpec X Z S M').Out i × E)) B α}
    (hk : ∀ r, WPairs N m₀ (kz r) (kx r)) :
    WPairs N m₀ (QuantumComp₂.queryBind (spec := wmixSpec X Z S M' N) (.inl i) E ℓ kz)
      (QuantumComp₂.queryBind i E ℓ kx) where
  run2 := by
    refine ((wmixR X Z N m₀).run₂_queryBind .instruments (.inl i) E ℓ kz).trans ?_
    rw [run₂_queryBind]
    exact congrArg _ (funext fun r ↦ (hk r).run2)
  run1 L := by
    refine ((wmix1R X Z N L m₀).run₂_queryBind .instruments (.inl i) E ℓ kz).trans ?_
    rw [run₂_queryBind]
    exact congrArg _ (funext fun r ↦ (hk r).run1 L)
  lane Hh Hk Hk' ρ hρ := by
    erw [totalWeight_queryBind, totalWeight_queryBind]
    refine add_le_add le_rfl (tsum_le_tsum fun r ↦ (hk r).lane Hh Hk Hk' _ ?_)
    exact ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ).posSemidef_branch_apply r hρ
  read Hh Hk Hk' ρ hρ := by
    erw [totalWeight_queryBind, totalWeight_queryBind]
    refine add_le_add le_rfl (tsum_le_tsum fun r ↦ (hk r).read Hh Hk Hk' _ ?_)
    exact ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ).posSemidef_branch_apply r hρ

/-- **Old ports.** A scalar program, read over the grouped ports, is paired with itself. -/
theorem liftL (y : QComp (recHwSpec X Z S M') A B α) :
    WPairs N m₀ (Quantum.Parallel.liftL (t := wlayerSpec X Z N) y) y := by
  induction y using QuantumComp₂.inductionOn with
  | pure A a => exact WPairs.pure a
  | primBind A B o k ih => exact WPairs.primBind o ih
  | queryBind A B i E ℓ k ih => exact WPairs.queryBind_inl i E ℓ ih

end WPairs

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
