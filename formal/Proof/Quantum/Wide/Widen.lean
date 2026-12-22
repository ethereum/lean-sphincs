module

public import Proof.Quantum.Wide.Basic
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Chunk.Layer
public import Proof.Quantum.Sponge.Oracle.Hardwired.Mixed

@[expose] public section

/-!
# Coherent rounds of any width from direct rounds of twice the width

A coherent round of `w` slots (`Chunk.wideReg C w`, each slot split by `e : C ≃ R false ⊕ R true`)
is simulated by **one** direct round of width `2 w` at the paired port vector
(`Parallel.pairBlock`), read as the wide port `⟨2 w, pairPorts w⟩` (`relabelBlk`). The compiled
adversary (`wwiden`) has the same rounds and signing requests and at most twice the slots
(`bounded_wwiden`), and against the direct wide oracle it is the coherent wide adversary exactly
(`win_wwiden`), if every port fixes its dummy.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Wide

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor
open _root_.Quantum.Sponge (portCharge)

universe u v w

/-! ## Charges through framing and embedding -/

section charge

variable {s : QuantumOracleSpec.{0, 0}} {X : QReg → Type w}

theorem isChargeBound_mul_left {spec : QuantumOracleSpec.{0, 0}} {L : LocalSig.{u, v}}
    {c : (A : QReg) → Cmd L spec A → ℕ} (k : ℕ) {A : QReg} {x : QuantumComp L spec X A} {n : ℕ}
    (h : IFreeM.IsChargeBound x c n) :
    IFreeM.IsChargeBound x (fun A a ↦ k * c A a) (k * n) := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ _ => trivial
  | liftBind _ a f ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left k h.1, fun b ↦ ?_⟩
    rw [← Nat.mul_sub_left_distrib]
    exact ih b (h.2 b)

theorem isChargeBound_ofInterp_port {L : LocalSig.{u, v}} (κ : s.Port → ℕ) (Iₗ : L.Interp)
    {A : QReg} {x : QuantumComp L s X A} {n : ℕ} (h : IFreeM.IsChargeBound x (portCharge κ) n) :
    IFreeM.IsChargeBound (ofInterp Iₗ x) (portCharge κ) n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => trivial
  | primBind _ o k ih =>
    rw [ofInterp_primBind]
    erw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
    exact ⟨Nat.zero_le _, fun b ↦ ih b.down (h.2 b)⟩
  | queryBind _ i E ℓ k ih =>
    rw [ofInterp_queryBind]
    erw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
    exact ⟨h.1, fun r ↦ ih r.down (h.2 r)⟩

/-- Framing keeps the ports of the calls. -/
theorem isChargeBound_frameBlock_port (κ : s.Port → ℕ) {C A : QReg} {blk : QComp s C C Unit}
    {n : ℕ} (h : IFreeM.IsChargeBound blk (portCharge κ) n) (E : QReg) (ℓ : A ≃ C × E) :
    IFreeM.IsChargeBound (frameBlock blk E ℓ) (portCharge κ) n := by
  have hl : IFreeM.IsChargeBound (liftAux E blk A ℓ) (portCharge κ) n := by
    refine (IFreeM.isChargeBound_traverse_iff (liftTraversal E) _ ?_ ?_ ?_ ℓ blk n).2 h
    · intro A M e a; cases a <;> exact Function.surjective_id
    · intro A M e a; cases a <;> rfl
    · intro A M e y; trivial
  exact (IFreeM.isChargeBound_bind (isChargeBound_ofInterp_port κ _ hl) fun _ _ ↦
    (by exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩ :
      IFreeM.IsChargeBound (QComp.act (spec := s) _) (portCharge κ) 0)).mono (Nat.add_zero n).le

/-- An embedded program pays at each direct port what it paid at that port. -/
theorem isChargeBound_embed_port {J : Type} {R' : J → QReg} (κ : J → ℕ)
    (κ' : QuantumGame.Port J → ℕ) (hκ : ∀ j, κ' (.direct j) = κ j) {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (directSpec R') X A} {n : ℕ}
    (h : IFreeM.IsChargeBound x (portCharge κ) n) :
    IFreeM.IsChargeBound (embed x) (charge κ') n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    exact ⟨Nat.zero_le _, fun b ↦ ih b.down (h.2 b)⟩
  | queryBind _ i E ℓ k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    refine ⟨?_, fun r ↦ ?_⟩
    · show κ' (.direct i) ≤ n
      rw [hκ]
      exact h.1
    · show IFreeM.IsChargeBound (embed (k r.down)) (charge κ') (n - κ' (.direct i))
      rw [hκ]
      exact ih r.down (h.2 r)

end charge

/-! ## Reading a block of width `2 w` at the wide ports -/

section relabel

variable {R : Bool → QReg}

/-- The port `i` of width `2 w` as the wide port `⟨2 w, i⟩`. -/
def dblLens (w : ℕ) :
    Lens (toIPFunctor LocalSig.instruments.{0} (directSpec (Parallel.reg (2 * w) R)))
      (toIPFunctor LocalSig.instruments.{0} (directSpec (reg R))) where
  toFunA _
    | .prim o => .prim o
    | .query i E ℓ => .query ⟨2 * w, i⟩ E ℓ
  toFunB _ c := by
    rcases c with o | ⟨i, E, ℓ⟩
    · exact id
    · exact id
  src_eq _ c _ := by
    rcases c with o | ⟨i, E, ℓ⟩
    · rfl
    · rfl

/-- A program on the ports of width `2 w`, at the wide ports. -/
def relabelQ (w : ℕ) {A B : QReg} {α : Type}
    (b : QComp (directSpec (Parallel.reg (2 * w) R)) A B α) : QComp (directSpec (reg R)) A B α :=
  IFreeM.mapLens (dblLens w) b

/-- A block of width `2 w`, at the wide ports. -/
def relabelBlk (w : ℕ) {C : QReg} (b : Block (Parallel.reg (2 * w) R) C) : Block (reg R) C :=
  relabelQ w b

theorem run₂_relabelQ (Ac : QuantumGame.Action R) (w : ℕ) {A₀ B : QReg} {α : Type}
    (b : QComp (directSpec (Parallel.reg (2 * w) R)) A₀ B α) :
    (unitaryOracle (act Ac)).run₂ .instruments (relabelQ w b) =
      (unitaryOracle (Parallel.act (2 * w) Ac)).run₂ .instruments b := by
  induction b using QuantumComp₂.inductionOn with
  | pure A a => rfl
  | primBind A B o k ih =>
    refine ((unitaryOracle (act Ac)).run₂_primBind .instruments o
      (fun c ↦ relabelQ w (k c))).trans ?_
    rw [QuantumRuntime.run₂_primBind]
    exact congrArg _ (funext ih)
  | queryBind A B i E ℓ k ih =>
    refine ((unitaryOracle (act Ac)).run₂_queryBind .instruments ⟨2 * w, i⟩ E ℓ
      (fun r ↦ relabelQ w (k r))).trans ?_
    rw [QuantumRuntime.run₂_queryBind]
    exact congrArg _ (funext ih)

theorem run₂_relabelBlk (A : QuantumGame.Action R) (w : ℕ) {C : QReg}
    (b : Block (Parallel.reg (2 * w) R) C) :
    (unitaryOracle (act A)).run₂ .instruments (relabelBlk w b) =
      (unitaryOracle (Parallel.act (2 * w) A)).run₂ .instruments b :=
  run₂_relabelQ A w b

theorem isTotalQueryBound_relabelBlk (w : ℕ) {C : QReg} {b : Block (Parallel.reg (2 * w) R) C}
    {n : ℕ} (h : QuantumComp.IsTotalQueryBound b n) :
    QuantumComp.IsTotalQueryBound (relabelBlk w b) n := by
  refine IFreeM.IsChargeBound.mapLens (dblLens w) ?_
  have he : (fun B c ↦ (fun _ (c : Cmd LocalSig.instruments.{0} (directSpec (reg R)) _) ↦
      c.queryCharge) B ((dblLens (R := R) w).toFunA B c)) =
      fun _ (c : Cmd LocalSig.instruments.{0} (directSpec (Parallel.reg (2 * w) R)) _) ↦
        c.queryCharge := by
    funext B c
    rcases c with o | ⟨i, E, ℓ⟩ <;> rfl
  rw [he]
  exact h

/-- Each call of a block of width `2 w` pays `2 w` slots. -/
theorem isChargeBound_relabelBlk_slots (w : ℕ) {C : QReg} {b : Block (Parallel.reg (2 * w) R) C}
    {n : ℕ} (h : QuantumComp.IsTotalQueryBound b n) :
    IFreeM.IsChargeBound (relabelBlk w b) (portCharge fun x : Port Bool ↦ x.1) (2 * w * n) := by
  refine IFreeM.IsChargeBound.mapLens (dblLens w) ?_
  have he : (fun B c ↦ portCharge (L := LocalSig.instruments.{0}) (spec := directSpec (reg R))
      (fun x : Port Bool ↦ x.1) B ((dblLens (R := R) w).toFunA B c)) =
      fun _ (c : Cmd LocalSig.instruments.{0} (directSpec (Parallel.reg (2 * w) R)) _) ↦
        2 * w * c.queryCharge := by
    funext B c
    rcases c with o | ⟨i, E, ℓ⟩
    · rfl
    · exact (Nat.mul_one _).symm
  rw [he]
  exact isChargeBound_mul_left (2 * w) h

end relabel

/-! ## The widening compiler -/

section widen

variable {R : Bool → QReg} {C : QReg} (e : C ≃ R false ⊕ R true) (D : Choice.Dummies R)

/-- **The block of a coherent round of `w` slots**: one direct round of width `2 w`. -/
noncomputable def doubleBlk (w : ℕ) : Block (reg R) (Chunk.wideReg C w) :=
  relabelBlk w (Parallel.pairBlock e D (fun _ : Fin w ↦ ()))

/-- The compiler replacing each coherent round by one direct round of twice its width. -/
noncomputable def wdouble : Compiler (Chunk.wideReg C) (reg R) 1 where
  blk := doubleBlk e D
  cost w := isTotalQueryBound_relabelBlk w (Parallel.pairBlock_cost e D _)

/-- The widened adversary. -/
noncomputable def wwiden (a : QuantumGame.Adversary (Chunk.wideReg C)) : Adversary R :=
  (wdouble e D).compile a

theorem run₂_doubleBlk {A : QuantumGame.Action R} (hD : D.Fixed A) (w : ℕ) :
    (unitaryOracle (act A)).run₂ .instruments (doubleBlk e D w) =
      (unitaryOracle (Chunk.wideAct (Choice.perm e A))).step w :=
  (run₂_relabelBlk A w _).trans (Parallel.run₂_pairBlock e D hD _)

/-- **The coherent wide game, exactly.** -/
theorem win_wwiden {A : QuantumGame.Action R} (hD : D.Fixed A) (h : Honest)
    (a : QuantumGame.Adversary (Chunk.wideReg C)) :
    win (act A) h (wwiden e D a) = win (Chunk.wideAct (Choice.perm e A)) h a :=
  (wdouble e D).win_compile (run₂_doubleBlk e D hD) h a

/-- The slots of a coherent round. -/
def cslots : QuantumGame.Port ℕ → ℕ
  | .direct w => w
  | .sign _ => 0

theorem isChargeBound_doubleBlk_slots (w : ℕ) :
    IFreeM.IsChargeBound ((wdouble e D).blk w) (portCharge fun x : Port Bool ↦ x.1) (2 * w * 1) :=
  isChargeBound_relabelBlk_slots w (Parallel.pairBlock_cost e D (fun _ : Fin w ↦ ()))

theorem isChargeBound_translate_slots {Y : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (Chunk.wideReg C)) Y A} {W : ℕ}
    (h : IFreeM.IsChargeBound x (charge cslots) W) :
    IFreeM.IsChargeBound ((wdouble e D).translate x) (charge slots) (2 * W) :=
  IFreeM.IsChargeBound.substitute (wdouble e D).subst (fun A a ↦ by
      rcases a with o | ⟨w | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · have h1 : IFreeM.IsChargeBound (frameBlock ((wdouble e D).blk w) E ℓ)
            (portCharge fun x : Port Bool ↦ x.1) (2 * w * 1) :=
          isChargeBound_frameBlock_port _ (isChargeBound_doubleBlk_slots e D w) E ℓ
        have h2 := isChargeBound_embed_port (fun x : Port Bool ↦ x.1) slots (fun _ ↦ rfl) h1
        refine (IFreeM.isChargeBound_bind h2 fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono ?_
        show 2 * w * 1 + 0 ≤ 2 * w
        omega
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩)
    (isChargeBound_mul_left 2 h : IFreeM.IsChargeBound x (fun A a ↦ 2 * charge cslots A a) (2 * W))

/-- **Rounds, slots and signing requests of the widened adversary.** -/
theorem bounded_wwiden {a : QuantumGame.Adversary (Chunk.wideReg C)} {d W s : ℕ}
    (ha : QuantumGame.Bounded a d s) (hw : ∀ pk, IFreeM.IsChargeBound (a pk) (charge cslots) W) :
    Bounded (wwiden e D a) d (2 * W) s := fun pk ↦ by
  have hb := (wdouble e D).bounded ha pk
  rw [one_mul] at hb
  exact ⟨hb.1, isChargeBound_translate_slots e D (hw pk), hb.2⟩

end widen

end leanSphincs.QuantumGame.Wide

end
