module

public import Quantum.PathFlip
public import Quantum.PairedGameAgreement
public import Quantum.GameKeyFree

@[expose] public section

/-!
# The program flips of the ideal game, charged at the head calls

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). The program calls of the ideal game come in signing
paths, one per pool input of a batch, with no other call in between
(`Quantum/PathFlip.lean`). This file shows that the total weight of the program calls of the game
under weights `w` charging each program call by a set `X port` is at most its total weight under
weights `w'` charging the head call of each path by the path's sets pulled back to the head, when
the two weights agree on the sponge and read ports.

* **Programs calling no program port** (`totalWeight_bind_le_of_callsOnly`): a program calling
  only ports where `w` and `w'` agree, followed by continuations dominated from every positive
  state, is dominated.
* **The challenger** (`totalWeight_hardwiredChallenged_bind_le`): by induction over the
  adversary's program with the transcript, as for the agreement of the game
  (`agreeUntil_hardwiredChallenged_logRequests`): a permutation call is simulated by sponge
  calls, a signing request makes read calls, then the program calls of its batch, whose paths are
  charged at their heads (`totalWeight_programCalls_flatMap_bind_le`).
* **The outcome** (`totalWeight_hardwiredGameOutcome_le`): the verifier makes read calls only.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open IPFunctor OracleComp OracleSpec Matrix
open scoped ENNReal ComplexOrder

universe u v w₀ u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Programs calling no charged port -/

section callsOnly

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) (Allowed : spec.Port → Prop) [DecidablePred Allowed]

/-- **A program calling only ports where two weights agree keeps a domination of its
continuations.** -/
theorem totalWeight_bind_le_of_callsOnly
    (w w' : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hww : ∀ port, Allowed port → ∀ σ, w port σ = w' port σ)
    {X Y : QReg → Type w₀} {A : QReg} (x : QuantumComp L spec X A) (hx : CallsOnly Allowed x)
    (g : ∀ u, X u → QuantumComp L spec Y u)
    (hg : ∀ (B : QReg) (y : X B) (ρ : Matrix (B × R.D) (B × R.D) ℂ), ρ.PosSemidef →
      R.totalWeight I w (g B y) ρ ≤ R.totalWeight I w' (g B y) ρ)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w (x.bind g) ρ ≤ R.totalWeight I w' (x.bind g) ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    rw [QuantumComp.pure_bind]
    exact hg _ y ρ hρ
  | primBind _ o k ih =>
    rw [callsOnly_primBind_iff] at hx
    rw [QuantumComp.primBind_bind, totalWeight_primBind, totalWeight_primBind]
    exact tsum_le_tsum fun b ↦ ih b (hx b) (((I o).frame R.D).posSemidef_branch_apply b hρ)
  | queryBind _ port E ℓ k ih =>
    rw [callsOnly_queryBind_iff] at hx
    rw [QuantumComp.queryBind_bind, totalWeight_queryBind, totalWeight_queryBind,
      hww port hx.1]
    exact add_le_add le_rfl (tsum_le_tsum fun r ↦
      ih r (hx.2 r) ((R.queryStep port E ℓ).posSemidef_branch_apply r hρ))

/-- A program within the charge that is zero exactly on the allowed ports calls only them. -/
theorem callsOnly_of_isChargeBound {X : QReg → Type w₀} {A : QReg} {x : QuantumComp L spec X A}
    (h : IFreeM.IsChargeBound x (portCharge fun port ↦ if Allowed port then 0 else 1) 0) :
    CallsOnly Allowed x := by
  have heq : (portCharge (L := L) fun port ↦ if Allowed port then 0 else 1) =
      fun (B : QReg) (c : QuantumComp.Cmd L spec B) ↦ forbiddenCharge Allowed c := by
    funext B c
    cases c <;> rfl
  unfold CallsOnly
  exact heq ▸ h

/-- `totalWeight_bind_le_of_callsOnly` for fixed-register programs. -/
theorem totalWeight_bind₂_le_of_callsOnly
    (w w' : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hww : ∀ port, Allowed port → ∀ σ, w port σ = w' port σ)
    {A B C : QReg} {α β : Type w₀} (x : QuantumComp₂ L spec A B α) (hx : CallsOnly Allowed x)
    (k : α → QuantumComp₂ L spec B C β)
    (hk : ∀ a (ρ : Matrix (B × R.D) (B × R.D) ℂ), ρ.PosSemidef →
      R.totalWeight I w (k a) ρ ≤ R.totalWeight I w' (k a) ρ)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w (x.bind k) ρ ≤ R.totalWeight I w' (x.bind k) ρ := by
  show R.totalWeight I w (QuantumComp.bind x _) ρ ≤ R.totalWeight I w' (QuantumComp.bind x _) ρ
  refine totalWeight_bind_le_of_callsOnly R I Allowed w w' hww x hx _ (fun B' y τ hτ ↦ ?_) hρ
  obtain ⟨rfl, a⟩ := y
  exact hk a τ hτ

end callsOnly

/-! ## The challenger -/

section game

variable [Params]

open SufCma

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (hardwired₀ : HardwiredCells RateBits CapacityBits)
  (w w' : ∀ port : HardwiredSpec.Port, Matrix (HardwiredSpec.In port ×
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) (HardwiredSpec.In port ×
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ → ℝ≥0∞)
  (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))

open scoped Classical in
/-- **The challenger's program calls charged at the head calls**: by induction over the
adversary's program with the transcript, the total weight under `w` of the hardwired challenger
of the ideal data, followed by a dominated continuation, is at most its total weight under `w'`,
for weights agreeing on the sponge and read ports, `w` charging each program call at most the
weight of `X port`, and `w'` charging the head call of the path of every batch input at least
the weights of the path's pulled-back sets. -/
theorem totalWeight_hardwiredChallenged_bind_le
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    (hww : ∀ port : HardwiredSpec.Port, port.isLeft = true → ∀ σ, w port σ = w' port σ)
    (hhead : ∀ (D D' : Set ValuePosition) input,
      input ∈ (coinSeeded seed coins).batchInputs D D' → ∀ head rest,
        idealPorts π coins input = head :: rest →
        ∀ τ : Matrix (HardwiredSpec.In (.inr head) ×
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
          (HardwiredSpec.In (.inr head) ×
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
          ∑ i ∈ Finset.range (head :: rest).length,
              potential (hardwiredProjector (pathSet X (head :: rest) i)) τ ≤ w' (.inr head) τ)
    {α β : Type} :
    ∀ {A B : QReg} (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer)
      {C : QReg} (g : α → QComp HardwiredSpec B C β),
      (∀ a (τ : Matrix (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
          (B × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ),
        τ.PosSemidef →
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
              (g a) τ ≤
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments
              w' (g a) τ) →
      ∀ {ρ : Matrix (A × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
          (A × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ},
        ρ.PosSemidef →
          (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
              ((hardwiredChallenged (coinData π seed coins) (logRequests₂ x log)).bind g) ρ ≤
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments
              w' ((hardwiredChallenged (coinData π seed coins) (logRequests₂ x log)).bind g) ρ := by
  intro A B x
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    intro log C g hg ρ hρ
    rw [logRequests₂_pure, hardwiredChallenged_pure_data, QuantumComp₂.pure_bind]
    exact hg a ρ hρ
  | primBind A B o k ih =>
    intro log C g hg ρ hρ
    rw [logRequests₂_primBind, hardwiredChallenged_primBind_data, QuantumComp₂.primBind_bind]
    erw [totalWeight_primBind, totalWeight_primBind]
    exact tsum_le_tsum fun b ↦ ih b log g hg
      ((((LocalSig.Interp.instruments o).frame _).posSemidef_branch_apply b hρ))
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro log C g hg ρ hρ
      rw [logRequests₂_permutation]
      show QuantumRuntime.totalWeight _ _ w (QuantumComp.bind (QuantumComp.bind
          (hardwiredPermutationCall (coinData π seed coins).inner p E ℓ) _) _) ρ ≤
        QuantumRuntime.totalWeight _ _ w' (QuantumComp.bind (QuantumComp.bind
          (hardwiredPermutationCall (coinData π seed coins).inner p E ℓ) _) _) ρ
      erw [QuantumComp.bind_assoc]
      refine totalWeight_bind_le_of_callsOnly _ _
        (fun port : HardwiredSpec.Port ↦ port.isLeft = true)
        w w' hww _
        (callsOnly_of_isChargeBound _ (isChargeBound_hardwiredPermutationCall_zero _
          (fun _ ↦ rfl) _ p E ℓ)) _ (fun B' leaf τ hτ ↦ ?_) hρ
      obtain ⟨u, rfl⟩ := leaf
      exact ih () log g hg hτ
    | signing r =>
      intro log C g hg ρ hρ
      rw [logRequests₂_signing, hardwiredChallenged_signing_data, QuantumComp₂.bind_assoc]
      unfold hardwiredSigningAnswer
      simp only [QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind, coinData_batch]
      rw [QComp.act_bind]
      erw [totalWeight_primBind, totalWeight_primBind]
      refine tsum_le_tsum fun b ↦ ?_
      refine totalWeight_bind₂_le_of_callsOnly _ _
        (fun port : HardwiredSpec.Port ↦ port.isLeft = true) w w' hww _
        (callsOnly_of_isChargeBound _ (isChargeBound_map _ _
          (isChargeBound_readEval_zero _ _ (fun _ ↦ rfl) true _ _))) _
        (fun digest τ hτ ↦ ?_)
        (((LocalSig.Interp.instruments _).frame _).posSemidef_branch_apply b hρ)
      refine totalWeight_programCalls_flatMap_bind_le hardwired₀ w w' X hw _
        (fun τ' hτ' ↦ ih _ _ g hg hτ') (idealPorts π coins) _ (fun input hin ↦ ?_) hτ
      obtain ⟨rest, hrest⟩ := idealPorts_eq_cons π coins input
      exact ⟨_, rest, hrest, hhead _ _ input hin _ rest hrest⟩

open scoped Classical in
/-- **The program flips of the ideal game's outcome charged at the head calls**: the total
weight under `w` of the outcome of the ideal game is at most its total weight under `w'`, for
weights agreeing on the sponge and read ports, `w` charging each program call at most the weight
of `X port`, and `w'` charging the head call of the path of every batch input at least the
weights of the path's pulled-back sets (`totalWeight_hardwiredChallenged_bind_le`); the verifier
makes read calls only. -/
theorem totalWeight_hardwiredGameOutcome_le
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    (hww : ∀ port : HardwiredSpec.Port, port.isLeft = true → ∀ σ, w port σ = w' port σ)
    (hhead : ∀ (D D' : Set ValuePosition) input,
      input ∈ (coinSeeded seed coins).batchInputs D D' → ∀ head rest,
        idealPorts π coins input = head :: rest →
        ∀ τ : Matrix (HardwiredSpec.In (.inr head) ×
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
          (HardwiredSpec.In (.inr head) ×
            (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ, τ.PosSemidef →
          ∑ i ∈ Finset.range (head :: rest).length,
              potential (hardwiredProjector (pathSet X (head :: rest) i)) τ ≤ w' (.inr head) τ)
    (A : SchemeAdversary)
    {ρ : Matrix (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hρ : ρ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        (hardwiredGameOutcome (coinData π seed coins) A) ρ ≤
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w'
        (hardwiredGameOutcome (coinData π seed coins) A) ρ := by
  unfold hardwiredGameOutcome
  refine totalWeight_hardwiredChallenged_bind_le π seed coins hardwired₀ w w' X hw hww hhead
    (withSigningLog (A (coinData π seed coins).publicKey)) [] _ (fun run τ hτ ↦ ?_) hρ
  refine totalWeight_bind₂_le_of_callsOnly _ _
    (fun port : HardwiredSpec.Port ↦ port.isLeft = true) w w' hww _
    (callsOnly_of_isChargeBound _ (isChargeBound_readEval_zero _ _ (fun _ ↦ rfl) true _ _)) _
    (fun result τ' _ ↦ ?_) hτ
  show QuantumRuntime.totalWeight _ _ w (QuantumComp.pure _) τ' ≤
    QuantumRuntime.totalWeight _ _ w' (QuantumComp.pure _) τ'
  rw [totalWeight_pure]
  exact bot_le

end game

end leanSphincs.Quantum
