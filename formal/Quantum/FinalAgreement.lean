module

public import Quantum.GameAgreement
public import Quantum.FinalView

@[expose] public section

/-!
# The final states of runs agreeing until a leaving call

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e)): the lazy-sampling property of the final
states (`FinalLazilySampled`, `Quantum/FinalView.lean`) from the agreement of the runs, as
`Quantum/LazyAgreement.lean` and `Quantum/DomainLabel.lean` give it for the inputs of the calls.
Two programs agreeing until a leaving call (`AgreeUntil`) end, at every leaf, in final states
whose diagonal entries agree outside the states the leaving calls land in: before a leaving call
the two runs are the same, and after it the register stays in the kept set.

* **Sums of matrices** (`tsum_apply_apply_eq_zero`, `querySupportedOn_tsum`): an entry vanishing
  in every term vanishes in the sum, summable or not, so support passes to sums.
* **The final states keep a kept set** (`querySupportedOn_run_branch`): from a state supported
  on a set every allowed port keeps, every final state of a program calling only allowed ports
  is supported on it.
* **The final states of agreeing programs** (`run_branch_apply_self_eq_of_agreeUntil`): their
  diagonal entries agree at register states outside the sets the leaving calls land in.
* **The lazy-sampling property of the final states** (`finalLazilySampled_of_agreeUntil_base`),
  with the agreement required only at disclosed sets containing a base inside every label; for
  the programmed runtime with a domain label (`finalLazilySampled_programmedRuntime_domain`); for
  the ideal game (`finalLazilySampled_hardwiredGame_coinData`).
* **The outcome of the ideal game** (`hardwiredGameOutcome`): the game with the forgery, the
  signing log and the verifier's leaf (verdict, read log, determinedness) at its leaves, the
  verdict read off it (`hardwiredGame_eq_bind_outcome`); its leaf type does not depend on the
  coins, so it agrees under two coins as the game does (`agreeUntil_hardwiredGameOutcome`) and its
  final states are lazily sampled (`finalLazilySampled_hardwiredGameOutcome_coinData`). The event
  `H` is a set of its final states (`hiddenTraceSet`, `Quantum/HiddenTrace.lean`).

**Status.** The lazy-sampling property of the final states of the ideal game and of its outcome;
the event `H` and its bound are in `Quantum/HiddenTrace.lean`, and no security theorem is proved
here.
-/

open Matrix Finset
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Sums of matrices -/

/-- An entry vanishing in every term of a family of matrices vanishes in its sum. -/
theorem tsum_apply_apply_eq_zero {ι m n : Type*} {f : ι → Matrix m n ℂ} {i : m} {j : n}
    (h : ∀ k, f k i j = 0) : (∑' k, f k) i j = 0 := by
  by_cases hf : Summable f
  · rw [Matrix.tsum_apply_apply hf]
    simp [h]
  · rw [tsum_eq_zero_of_not_summable hf]
    rfl

/-- Support on a set of inputs passes to sums. -/
theorem querySupportedOn_tsum {ι M X : Type*} {q : M → X} {S : Set X} {f : ι → Matrix M M ℂ}
    (h : ∀ k, QuerySupportedOn q S (f k)) : QuerySupportedOn q S (∑' k, f k) := by
  intro m m' hne
  by_contra hS
  refine hne (tsum_apply_apply_eq_zero fun k ↦ ?_)
  by_contra hk
  exact hS (h k m m' hk)

/-- A diagonal entry of a supported matrix vanishes outside the support. -/
theorem apply_self_eq_zero_of_supportedOn {M X : Type*} {q : M → X} {S : Set X}
    {σ : Matrix M M ℂ} (hσ : QuerySupportedOn q S σ) {a : M} (ha : q a ∉ S) : σ a a = 0 := by
  by_contra h
  exact ha (hσ a a h).1

/-! ## The final states of agreeing programs -/

section run

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (R : QuantumRuntime spec)
  (I : L.Interp) {W : QReg → Type w}

/-- **The final states keep a kept set.** From a state supported on a set `Gone` that every
allowed port keeps, every final state of a program calling only allowed ports is supported on
`Gone`. -/
theorem querySupportedOn_run_branch (Allowed : spec.Port → Prop) [DecidablePred Allowed]
    (Gone : Set R.D)
    (hR : ∀ port, Allowed port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    {A : QReg} (x : QuantumComp L spec W A) (hx : CallsOnly Allowed x)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) Gone ρ)
    (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × R.D ↦ m.2) Gone ((R.run I x).branch p ρ) := by
  induction x using QuantumComp.inductionOn with
  | pure B y =>
    rw [run_pure]
    by_cases hp : p = ⟨B, y⟩
    · subst hp
      rw [DSubInstrument.branch_ret_self, LinearMap.id_apply]
      exact hρ
    · rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
      exact querySupportedOn_zero _ _
  | primBind B o k ih =>
    rw [callsOnly_primBind_iff] at hx
    rw [run_primBind, DSubInstrument.branch_bind_apply]
    exact querySupportedOn_tsum fun b ↦
      ih b (hx b) (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
  | queryBind B port E ℓ k ih =>
    rw [callsOnly_queryBind_iff] at hx
    rw [run_queryBind, DSubInstrument.branch_bind_apply]
    exact querySupportedOn_tsum fun r ↦ ih r (hx.2 r)
      (querySupportedOn_queryStep_of_step R Gone Gone port (hR port hx.1) E ℓ r hρ)

/-- **The final states of programs agreeing until a leaving call.** With invariants `Inv`,
`Inv'` kept by the allowed ports of the two programs and sets `Gone`, `Gone'` kept by them into
which the leaving calls land from the invariants, two programs agreeing until a leaving call end,
from a state supported on both invariants, in final states with the same diagonal entries at
every state whose register lies outside `Gone` and `Gone'`. -/
theorem run_branch_apply_self_eq_of_agreeUntil (Allowed Allowed' : spec.Port → Prop)
    [DecidablePred Allowed] [DecidablePred Allowed'] (Inv Inv' Gone Gone' : Set R.D)
    (hInv : ∀ port, Allowed port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Inv ((R.step port).branch r σ))
    (hInv' : ∀ port, Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Inv' ((R.step port).branch r σ))
    (hGone : ∀ port, Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hGone' : ∀ port, Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone' ((R.step port).branch r σ))
    (leaving : spec.Port → Prop)
    (hlands : ∀ port, leaving port → Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hlands' : ∀ port, leaving port → Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone' ((R.step port).branch r σ))
    {A : QReg} {x x' : QuantumComp L spec W A} (h : AgreeUntil leaving x x')
    (hx : CallsOnly Allowed x) (hx' : CallsOnly Allowed' x')
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv ρ)
    (hρ' : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv' ρ)
    (p : Σ u, W u) (a : p.1 × R.D) (ha : a.2 ∉ Gone) (ha' : a.2 ∉ Gone') :
    (R.run I x).branch p ρ a a = (R.run I x').branch p ρ a a := by
  induction h with
  | pure y => rfl
  | primBind o k k' _ ih =>
    rw [callsOnly_primBind_iff] at hx hx'
    have hs : Summable fun b ↦ (R.run I (k b)).branch p (((I o).frame R.D).branch b ρ) :=
      (((I o).frame R.D).isCPTNIFamily.comp_eval
        (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ
    have hs' : Summable fun b ↦ (R.run I (k' b)).branch p (((I o).frame R.D).branch b ρ) :=
      (((I o).frame R.D).isCPTNIFamily.comp_eval
        (fun b ↦ (R.run I (k' b)).isCPTNIFamily) p).summable_apply ρ
    rw [run_primBind, run_primBind, DSubInstrument.branch_bind_apply,
      DSubInstrument.branch_bind_apply, Matrix.tsum_apply_apply hs, Matrix.tsum_apply_apply hs']
    exact tsum_congr fun b ↦ ih b (hx b) (hx' b)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ' _)
  | queryBind port E ℓ k k' _ ih =>
    rw [callsOnly_queryBind_iff] at hx hx'
    have hs : Summable fun r ↦ (R.run I (k r)).branch p ((R.queryStep port E ℓ).branch r ρ) :=
      ((R.queryStep port E ℓ).isCPTNIFamily.comp_eval
        (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ
    have hs' : Summable fun r ↦ (R.run I (k' r)).branch p ((R.queryStep port E ℓ).branch r ρ) :=
      ((R.queryStep port E ℓ).isCPTNIFamily.comp_eval
        (fun r ↦ (R.run I (k' r)).isCPTNIFamily) p).summable_apply ρ
    rw [run_queryBind, run_queryBind, DSubInstrument.branch_bind_apply,
      DSubInstrument.branch_bind_apply, Matrix.tsum_apply_apply hs, Matrix.tsum_apply_apply hs']
    exact tsum_congr fun r ↦ ih r (hx.2 r) (hx'.2 r)
      (querySupportedOn_queryStep_of_step R Inv Inv port (hInv port hx.1) E ℓ r hρ)
      (querySupportedOn_queryStep_of_step R Inv' Inv' port (hInv' port hx'.1) E ℓ r hρ')
  | leave port port' E E' ℓ ℓ' k k' hport hport' =>
    rw [callsOnly_queryBind_iff] at hx hx'
    rw [run_queryBind, run_queryBind, DSubInstrument.branch_bind_apply,
      DSubInstrument.branch_bind_apply,
      tsum_apply_apply_eq_zero fun r ↦ apply_self_eq_zero_of_supportedOn
        (querySupportedOn_run_branch R I Allowed Gone hGone (k r) (hx.2 r)
          (querySupportedOn_queryStep_of_step R Inv Gone port (hlands port hport hx.1) E ℓ r hρ)
          p) ha,
      tsum_apply_apply_eq_zero fun r ↦ apply_self_eq_zero_of_supportedOn
        (querySupportedOn_run_branch R I Allowed' Gone' hGone' (k' r) (hx'.2 r)
          (querySupportedOn_queryStep_of_step R Inv' Gone' port' (hlands' port' hport' hx'.1) E'
            ℓ' r hρ') p) ha']

variable {A : QReg} {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)]

omit [Fintype Slot] [∀ slot, Fintype (Value slot)] [∀ slot, DecidableEq (Value slot)] in
/-- **The lazy-sampling property of the final states from agreement outside the base.** For a
label `disclosedOf` of the register states, invariants `Inv values` kept by the allowed ports of
the programs, which also keep the excursions `Inv values ∩ {label ⊄ disclosed}`, leaving ports
landing in the excursions from the invariants, a set `base` of coordinates inside the label of
every state of the invariants, programs calling only their allowed ports and an initial state
supported on every invariant, a family of programs agreeing until a leaving call at hidden
values agreeing on every disclosed set containing `base` has lazily sampled final states. -/
theorem finalLazilySampled_of_agreeUntil_base (disclosedOf : R.D → Finset Slot)
    (leaving : Finset Slot → spec.Port → Prop)
    (Inv : ((slot : Slot) → Value slot) → Set R.D)
    (Allowed : ((slot : Slot) → Value slot) → spec.Port → Prop)
    [∀ values, DecidablePred (Allowed values)]
    (hInv : ∀ values port, Allowed values port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) (Inv values) σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) (Inv values)
            ((R.step port).branch r σ))
    (hGone : ∀ (disclosed : Finset Slot) values port, Allowed values port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2)
          (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed}) σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2)
            (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed}) ((R.step port).branch r σ))
    (hlands : ∀ (disclosed : Finset Slot) values port, leaving disclosed port →
      Allowed values port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) (Inv values) σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2)
            (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed}) ((R.step port).branch r σ))
    (base : Finset Slot) (hbase : ∀ values s, s ∈ Inv values → base ⊆ disclosedOf s)
    (x : ((slot : Slot) → Value slot) → QuantumComp L spec W A)
    (hx : ∀ values, CallsOnly (Allowed values) (x values))
    (ρ₀ : Matrix (A × R.D) (A × R.D) ℂ)
    (hρ₀ : ∀ values, QuerySupportedOn (fun m : A × R.D ↦ m.2) (Inv values) ρ₀)
    (hagree : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ (values values' : (slot : Slot) → Value slot), AgreeOn disclosed values values' →
        AgreeUntil (leaving disclosed) (x values) (x values')) :
    FinalLazilySampled R I disclosedOf x (fun _ ↦ ρ₀) := by
  intro disclosed values values' hvalues p S hS
  simp only [diagonalMass]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S
  swap
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
  have hlabel : disclosedOf a.2 = disclosed := hS a ha
  have hentry : (R.run I (x values)).branch p ρ₀ a a =
      (R.run I (x values')).branch p ρ₀ a a := by
    by_cases hdisclosed : base ⊆ disclosed
    · refine run_branch_apply_self_eq_of_agreeUntil R I (Allowed values) (Allowed values')
        (Inv values) (Inv values') (Inv values ∩ {s | ¬ disclosedOf s ⊆ disclosed})
        (Inv values' ∩ {s | ¬ disclosedOf s ⊆ disclosed}) (hInv values) (hInv values')
        (hGone disclosed values) (hGone disclosed values') (leaving disclosed)
        (hlands disclosed values) (hlands disclosed values')
        (hagree disclosed hdisclosed values values' hvalues) (hx values) (hx values')
        (hρ₀ values) (hρ₀ values') p a ?_ ?_
      · exact fun h ↦ h.2 (hlabel ▸ subset_refl _)
      · exact fun h ↦ h.2 (hlabel ▸ subset_refl _)
    · have hout : ∀ values, a.2 ∉ Inv values := fun values h ↦
        hdisclosed (hlabel ▸ hbase values a.2 h)
      rw [apply_self_eq_zero_of_supportedOn (querySupportedOn_run_branch R I (Allowed values)
          (Inv values) (hInv values) (x values) (hx values) (hρ₀ values) p) (hout values),
        apply_self_eq_zero_of_supportedOn (querySupportedOn_run_branch R I (Allowed values')
          (Inv values') (hInv values') (x values') (hx values') (hρ₀ values') p) (hout values')]
  rw [hentry]

end run

/-! ## The programmed runtime and the ideal game -/

section hardwired

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- **The lazy-sampling property of the final states of the programmed runtime for a domain
label**: for a label monotone in the domain order of the hardwired cells and containing `base`
everywhere, any family of programs from any initial state, agreeing until a call of a port
leaving the label at hidden values agreeing on a disclosed set containing `base`, has lazily
sampled final states. -/
theorem finalLazilySampled_programmedRuntime_domain {Slot : Type} [Fintype Slot]
    [DecidableEq Slot] {Value : Slot → Type} [∀ slot, Fintype (Value slot)]
    [∀ slot, DecidableEq (Value slot)] {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w}
    {A : QReg} (disclosedOf : HardwiredCells Rate Capacity → Finset Slot)
    (hmono : ∀ W W' : HardwiredCells Rate Capacity,
      DomainWithin W W' → disclosedOf W ⊆ disclosedOf W')
    (base : Finset Slot) (hbase : ∀ W : HardwiredCells Rate Capacity, base ⊆ disclosedOf W)
    (memory₀ : Memory)
    (x : ((slot : Slot) → Value slot) → QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ₀ : Matrix (A × QReg.of (HardwiredRegister Rate Capacity Memory))
      (A × QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)
    (hagree : ∀ (disclosed : Finset Slot), base ⊆ disclosed →
      ∀ (values values' : (slot : Slot) → Value slot), AgreeOn disclosed values values' →
        AgreeUntil (LeavesLabel disclosedOf disclosed) (x values) (x values')) :
    FinalLazilySampled (programmedRuntime Rate Capacity memory₀) I
      (fun s : HardwiredRegister Rate Capacity Memory ↦ disclosedOf s.2.1) x (fun _ ↦ ρ₀) :=
  finalLazilySampled_of_agreeUntil_base (programmedRuntime Rate Capacity memory₀) I
    (fun s : HardwiredRegister Rate Capacity Memory ↦ disclosedOf s.2.1)
    (LeavesLabel disclosedOf) (fun _ ↦ Set.univ) (fun _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ querySupportedOn_univ _ _)
    (fun disclosed _ port _ r σ hσ ↦ by
      have h := querySupportedOn_programmedRuntime_step_domain {W | ¬ disclosedOf W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((hmono W W' hWW').trans hW')) memory₀ port r
        (hσ.mono fun s hs ↦ hs.2)
      exact h.mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    (fun disclosed _ port hleave _ r σ hσ ↦
      (querySupportedOn_programmedRuntime_step_of_leavesLabel_domain disclosedOf memory₀
        disclosed hleave r hσ).mono fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
    base (fun _ s _ ↦ hbase s.2.1) x (fun _ ↦ callsOnly_true _) ρ₀
    (fun _ ↦ querySupportedOn_univ _ _) hagree

end hardwired

section game

open SufCma

variable [Params]

/-- **The outcome of the ideal game**: the forgery with the signing log, and the verifier's leaf
(its verdict, the log of the cells it read, and whether every read was determined). The game's
verdict is read off it (`hardwiredGame_eq_bind_outcome`). -/
noncomputable def SufCma.hardwiredGameOutcome (Δ : HardwiredData) (A : SchemeAdversary) :
    QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit)
      (((Message × Signature) × SigningLog Message (Option Signature)) × (Bool × ReadLog × Bool)) :=
  (hardwiredChallenged Δ (logRequests (withSigningLog (A Δ.publicKey)) [])).bind fun run ↦
    (verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit) Δ.publicKey run.1.1 run.1.2).bind
      fun result ↦ QuantumComp₂.pure (run, result.1)

/-- The game is its outcome followed by the verdict. -/
theorem SufCma.hardwiredGame_eq_bind_outcome (Δ : HardwiredData) (A : SchemeAdversary) :
    hardwiredGame Δ A = (hardwiredGameOutcome Δ A).bind fun o ↦
      QuantumComp₂.pure (winning o.1.2 o.1.1 && o.2.1) := by
  simp only [hardwiredGame, hardwiredGameOutcome, QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]

/-- **The outcome of the ideal game agrees under two coins agreeing on a disclosed set containing
the base, until a program port leaves the set**, as the game does
(`agreeUntil_hardwiredGame`). -/
theorem agreeUntil_hardwiredGameOutcome {disclosed : Finset CoinName} (hbase : base ⊆ disclosed)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) {coins coins' : Coins}
    (hagree : AgreeOn disclosed coins coins') (A : SchemeAdversary) :
    AgreeUntil (LeavesLabel coinLabel disclosed) (hardwiredGameOutcome (coinData π seed coins) A)
      (hardwiredGameOutcome (coinData π seed coins') A) := by
  have hinit : InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGameOutcome
  rw [← coinData_publicKey_eq_of_agreeOn π seed (hagree.mono hbase)]
  simp only [coinData_inner]
  exact (agreeUntil_hardwiredChallenged_logRequests hbase π seed hagree
    (withSigningLog (A (coinData π seed coins).publicKey)) [] hinit).bind₂
    fun run ↦ agreeUntil_refl _ _

/-- **The final states of the ideal game's outcome are lazily sampled** by the label of the
hardwired cells (`coinLabel`). -/
theorem finalLazilySampled_hardwiredGameOutcome_coinData (I : LocalSig.instruments.Interp)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ) :
    FinalLazilySampled (programmedRuntime RateBits CapacityBits ()) I
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ coinLabel s.2.1)
      (fun coins : Coins ↦ hardwiredGameOutcome (coinData π seed coins) A) (fun _ ↦ ρ₀) :=
  finalLazilySampled_programmedRuntime_domain I coinLabel (fun _ _ ↦ coinLabel_mono) base
    base_subset_coinLabel () _ ρ₀
    (fun _ hbase _ _ hagree ↦ agreeUntil_hardwiredGameOutcome hbase π seed hagree A)

/-- **The final states of the ideal game are lazily sampled** by the label of the hardwired
cells (`coinLabel`). -/
theorem finalLazilySampled_hardwiredGame_coinData (I : LocalSig.instruments.Interp)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ) :
    FinalLazilySampled (programmedRuntime RateBits CapacityBits ()) I
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ coinLabel s.2.1)
      (fun coins : Coins ↦ hardwiredGame (coinData π seed coins) A) (fun _ ↦ ρ₀) :=
  finalLazilySampled_programmedRuntime_domain I coinLabel (fun _ _ ↦ coinLabel_mono) base
    base_subset_coinLabel () _ ρ₀
    (fun _ hbase _ _ hagree ↦ agreeUntil_hardwiredGame hbase π seed hagree A)

end game

end leanSphincs.Quantum
