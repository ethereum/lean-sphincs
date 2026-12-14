module

public import Quantum.LogHitSplit
public import Quantum.HardwiredReadError
public import Quantum.HardwiredEvent
public import Quantum.PurifiedHardwired
public import Quantum.SqueezeHybrid
public import Quantum.WinOutcome

@[expose] public section

/-!
# The read error of the ideal game, and a bad read log as an event of the hardwired register

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). The mass of a bad read log (`logBadSet`,
`Quantum/LogHitSplit.lean`) is a property of the outcome, so it is a law of the outcome. That law
is the same in the purified runtime and in the compressed runtime at the empty cells
(`Quantum/PurifiedHardwired.lean`, `Quantum/SqueezeHybrid.lean`). In the compressed runtime the
verifier's reads hold their log at the final hardwired union up to the read error
(`Quantum/HardwiredReadError.lean`), so a bad read log is the event `TargetBad` of the final
hardwired union, up to that error:

* `failProjector_eq_diagonal`: the failure projector of a log is the diagonal on the states whose
  union view does not hold the log.
* `ofReal_trace_re_le_potential_add`: a state's trace is at most its potential at an event plus
  its failure weight, when every state that holds the log is in the event.
* `tsum_potential_failProjector_hardwiredGameOutcome_le`: **the read error of the ideal game.**
  The failure weights of the read logs at the outcomes of the ideal game add up to at most
  `3 · verifyRoundBound · 2 / 2^512` times the trace. The adversary's part is any program; the
  verifier only reads, from the empty log.
* `logBadMass_le_eventWeight_of_supported`: the mass of a bad read log is at most the event
  weight of any event containing the states of a support set that hold a bad read log, in the
  compressed runtime at the empty cells, plus the read error, when the final states are supported
  on the support set (`ofReal_trace_re_le_potential_add_of_supported`). With the whole register
  as the support set and `TargetBad` of the final hardwired union as the event this is
  `logBadMass_le_eventWeight`.

**Status.** The read error is proved. The event weight of `TargetBad`, capped at the classical
calls, is bounded by the graded event bound in `Quantum/TargetBadGame.lean`. No security bound is
proved here.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder MatrixOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime
open SufCma

/-! ## The failure projector as a diagonal -/

section diagonal

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The failure projector of a log is the diagonal on the states whose union view does not hold
the log. -/
theorem failProjector_eq_diagonal (log : HardwiredCells Rate Capacity) :
    failProjector Rate Capacity Memory log =
      diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
        ((if HoldsLog log s.1 s.2.1 then 0 else 1 : ℝ) : ℂ) := by
  ext ⟨databases, b⟩ ⟨databases', b'⟩
  simp only [failProjector, failBlock, blockDiagonal_apply, diagonal_apply, Prod.mk.injEq]
  by_cases hb : b = b'
  · subst hb
    by_cases hd : databases = databases' <;> simp [hd]
  · simp [hb]

/-- The potential of the zero operator is zero. -/
theorem potential_zero_left {D Z : Type} [Fintype D] [Fintype Z] {A : Type} [Fintype A]
    [DecidableEq A] (ρ : Matrix (A × D) (A × D) ℂ) : potential (0 : Matrix Z D ℂ) ρ = 0 := by
  rw [potential_eq]
  simp

/-- **A state's trace is at most its potential at an event plus its failure weight**, when every
state that holds the log is in the event. -/
theorem ofReal_trace_re_le_potential_add (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] (log : HardwiredCells Rate Capacity)
    (hlog : ∀ s : HardwiredRegister Rate Capacity Memory, HoldsLog log s.1 s.2.1 → s ∈ event)
    {A : Type} [Fintype A] [DecidableEq A]
    {σ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    ENNReal.ofReal σ.trace.re ≤
      potential (hardwiredProjector event) σ +
        potential (failProjector Rate Capacity Memory log) σ := by
  have hPd : hardwiredProjector event = diagonal fun s : HardwiredRegister Rate Capacity Memory ↦
      ((if s ∈ event then 1 else 0 : ℝ) : ℂ) := by
    rw [hardwiredProjector, labelProjector]
    congr 1
    funext s
    by_cases hs : s ∈ event <;> simp [hs]
  have hP : (hardwiredProjector event)ᴴ * hardwiredProjector event = hardwiredProjector event := by
    rw [hPd, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext s
    by_cases hs : s ∈ event <;> simp [hs]
  have hle : (1 : Matrix (HardwiredRegister Rate Capacity Memory)
      (HardwiredRegister Rate Capacity Memory) ℂ) ≤
      hardwiredProjector event + failProjector Rate Capacity Memory log := by
    rw [hPd, failProjector_eq_diagonal, diagonal_add, ← diagonal_one]
    have h := diagonal_le_diagonal (d := fun _ : HardwiredRegister Rate Capacity Memory ↦ (1 : ℝ))
      (d' := fun s ↦ (if s ∈ event then 1 else 0 : ℝ) +
        (if HoldsLog log s.1 s.2.1 then 0 else 1 : ℝ)) fun s ↦ by
      by_cases hh : HoldsLog log s.1 s.2.1
      · simp only [hlog s hh, hh, ↓reduceIte]
        norm_num
      · simp only [hh, ↓reduceIte]
        split_ifs <;> norm_num
    simpa only [Complex.ofReal_one, Complex.ofReal_add] using h
  have h := trace_re_one_kronecker_mul_mono (A := A) hle hσ
  rw [one_kronecker_one, Matrix.one_mul, kronecker_add, add_mul, trace_add, Complex.add_re] at h
  rw [potential_projector_eq hP, potential_projector_eq (conjTranspose_failProjector_mul_self log)]
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

/-- The potential of the event projector is the diagonal mass of the event. -/
theorem potential_hardwiredProjector_eq (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] {A : Type} [Fintype A] [DecidableEq A]
    {σ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef) :
    potential (hardwiredProjector event) σ =
      diagonalMass {q : A × HardwiredRegister Rate Capacity Memory | q.2 ∈ event} σ := by
  have hP : (hardwiredProjector event)ᴴ * hardwiredProjector event = hardwiredProjector event := by
    rw [hardwiredProjector, labelProjector, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext s
    by_cases hs : s ∈ event <;> simp [hs]
  have h1 : (1 : Matrix A A ℂ) ⊗ₖ hardwiredProjector event =
      setProjector {q : A × HardwiredRegister Rate Capacity Memory | q.2 ∈ event} := by
    ext ⟨a, s⟩ ⟨b, t⟩
    by_cases hab : a = b <;> by_cases hst : s = t
    · subst hab hst
      by_cases hs : s ∈ event <;>
        simp [hardwiredProjector, labelProjector, setProjector, kroneckerMap_apply, hs]
    all_goals simp [hardwiredProjector, labelProjector, setProjector, kroneckerMap_apply, hab, hst]
  rw [potential_projector_eq hP, h1, ofReal_trace_setProjector_mul _ hσ]

/-- **A state's trace is at most its potential at an event plus its failure weight**, when every
state of a support set that holds the log is in the event and the state is supported on it. -/
theorem ofReal_trace_re_le_potential_add_of_supported
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (support : Set (HardwiredRegister Rate Capacity Memory)) (log : HardwiredCells Rate Capacity)
    (hlog : ∀ s ∈ support, HoldsLog log s.1 s.2.1 → s ∈ event)
    {A : Type} [Fintype A] [DecidableEq A]
    {σ : Matrix (A × HardwiredRegister Rate Capacity Memory)
      (A × HardwiredRegister Rate Capacity Memory) ℂ} (hσ : σ.PosSemidef)
    (hsupp : QuerySupportedOn (fun q : A × HardwiredRegister Rate Capacity Memory ↦ q.2) support
      σ) :
    ENNReal.ofReal σ.trace.re ≤
      potential (hardwiredProjector event) σ +
        potential (failProjector Rate Capacity Memory log) σ := by
  classical
  have h := ofReal_trace_re_le_potential_add (event ∪ supportᶜ) log
    (fun s hs ↦ by
      by_cases hsupp : s ∈ support
      · exact Or.inl (hlog s hsupp hs)
      · exact Or.inr hsupp) hσ
  refine h.trans (add_le_add ?_ le_rfl)
  rw [potential_hardwiredProjector_eq _ hσ, potential_hardwiredProjector_eq _ hσ]
  calc diagonalMass {q : A × HardwiredRegister Rate Capacity Memory | q.2 ∈ event ∪ supportᶜ} σ
      ≤ diagonalMass ({q : A × HardwiredRegister Rate Capacity Memory | q.2 ∈ event} ∪
          {q | q.2 ∉ support}) σ := diagonalMass_mono (fun q hq ↦ hq) σ
    _ ≤ _ + _ := diagonalMass_union_le _ _ σ
    _ = _ := by
        rw [diagonalMass_eq_zero_of_supportedOn
          (C := {q : A × HardwiredRegister Rate Capacity Memory | q.2 ∉ support}) (fun q hq ↦ hq)
          hsupp, add_zero]

end diagonal

/-! ## The read error of the ideal game -/

variable [Params]

section bind

variable {α β : Type} (hardwired₀ : HardwiredCells RateBits CapacityBits)
  (I : LocalSig.instruments.Interp)

/-- **The read error after any program.** A program `y` followed by continuations that only read,
from the empty log, making at most `n` read calls each, run on the compressed runtime from a
positive semidefinite state `ρ`: the failure weights of the leaf logs add up to at most
`n · 2 / 2^512` times the trace of `ρ`. -/
theorem tsum_potential_failProjector_bind_le
    (y : QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) α)
    (k : α → QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) β) (lg : β → ReadLog) {n : ℕ}
    (hk : ∀ a, LogsReads lg (emptyHardwiredCells RateBits CapacityBits) (k a))
    (hn : ∀ a, IFreeM.IsChargeBound (k a)
      (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0) n)
    {ρ : Matrix (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) β u,
      potential (failProjector RateBits CapacityBits Unit (lg p.2.2))
        (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).run I
          (y.bind k)).branch p ρ) ≤
      n * (ENNReal.ofReal (2 / 2 ^ 512) * ENNReal.ofReal ρ.trace.re) := by
  let _ : ShakeTable := shakeTableOfView (Equiv.refl _)
  let R := spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()
  refine le_of_eq_of_le ((QuantumComp₂.leafEquiv (QReg.of Unit) β).tsum_eq fun p ↦
    potential (failProjector RateBits CapacityBits Unit (lg p.2.2))
      ((R.run I (y.bind k)).branch p ρ)).symm ?_
  have hka : ∀ a (σ : Matrix (QReg.of Unit × R.D) (QReg.of Unit × R.D) ℂ), σ.PosSemidef →
      ∑' b, potential (failProjector RateBits CapacityBits Unit (lg b))
        ((R.run₂ I (k a)).branch b σ) ≤
        n * (ENNReal.ofReal (2 / 2 ^ 512) * ENNReal.ofReal σ.trace.re) := by
    intro a σ hσ
    have h := tsum_potential_failProjector_run_le I hardwired₀ () lg two_div_card_value_le (hk a)
      (hn a) hσ
    rw [failProjector_empty] at h
    refine le_of_eq_of_le ((QuantumComp₂.leafEquiv (QReg.of Unit) β).tsum_eq fun p ↦
      potential (failProjector RateBits CapacityBits Unit (lg p.2.2))
        ((R.run I (k a)).branch p σ)) (h.trans (le_of_eq ?_))
    exact (congrArg (· + _) (potential_zero_left σ)).trans (zero_add _)
  change ∑' b, potential (failProjector RateBits CapacityBits Unit (lg b))
    ((R.run₂ I (y.bind k)).branch b ρ) ≤ _
  rw [R.run₂_bind I y k]
  have hρy := fun a ↦ (R.run₂ I y).posSemidef_branch_apply a hρ
  have hsplit : ∀ b, potential (failProjector RateBits CapacityBits Unit (lg b))
        (((R.run₂ I y).bind fun a ↦ R.run₂ I (k a)).branch b ρ) =
      ∑' a, potential (failProjector RateBits CapacityBits Unit (lg b))
        ((R.run₂ I (k a)).branch b ((R.run₂ I y).branch a ρ)) := fun b ↦ by
    rw [DSubInstrument.branch_bind_apply]
    exact potential_tsum _ (((R.run₂ I y).isCPTNIFamily.comp_eval
      (fun a ↦ (R.run₂ I (k a)).isCPTNIFamily) b).summable_apply ρ)
      fun a ↦ (R.run₂ I (k a)).posSemidef_branch_apply b (hρy a)
  rw [tsum_congr hsplit, tsum_comm]
  calc ∑' a, ∑' b, potential (failProjector RateBits CapacityBits Unit (lg b))
        ((R.run₂ I (k a)).branch b ((R.run₂ I y).branch a ρ))
      ≤ ∑' a, n * (ENNReal.ofReal (2 / 2 ^ 512) *
          ENNReal.ofReal ((R.run₂ I y).branch a ρ).trace.re) :=
        tsum_le_tsum fun a ↦ hka a _ (hρy a)
    _ = n * (ENNReal.ofReal (2 / 2 ^ 512) *
          ∑' a, ENNReal.ofReal ((R.run₂ I y).branch a ρ).trace.re) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        gcongr
        exact (R.run₂ I y).isCPTNIFamily.tsum_ofReal_trace_re_le hρ

end bind

/-- **The read error of the ideal game.** Run on the compressed runtime at any hardwired cells
from a positive semidefinite state `ρ`, the failure weights of the read logs at the outcomes of
the ideal game add up to at most `3 · verifyRoundBound · 2 / 2^512` times the trace of `ρ`: the
adversary's part ends in some states, and from each the verifier only reads, from the empty
log. -/
theorem tsum_potential_failProjector_hardwiredGameOutcome_le (Δ : HardwiredData)
    (A : SchemeAdversary) (hardwired₀ : HardwiredCells RateBits CapacityBits)
    (I : LocalSig.instruments.Interp)
    {ρ : Matrix (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u,
      potential (failProjector RateBits CapacityBits Unit p.2.2.2.2.1)
        (((spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).run I
          (hardwiredGameOutcome Δ A)).branch p ρ) ≤
      (3 * verifyRoundBound : ℕ) * (ENNReal.ofReal (2 / 2 ^ 512) * ENNReal.ofReal ρ.trace.re) := by
  let _ : ShakeTable := shakeTableOfView Δ.inner
  have hx : hardwiredGameOutcome Δ A =
      (hardwiredChallenged Δ (logRequests (withSigningLog (A Δ.publicKey)) [])).bind
        fun run : (Message × Signature) × SigningLog Message (Option Signature) ↦
        (verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit) Δ.publicKey run.1.1
          run.1.2).map fun result ↦ (run, result.1) := by
    rw [hardwiredGameOutcome]
    simp only [QuantumComp₂.map_eq_bind_pure]
  have hk : ∀ run : (Message × Signature) × SigningLog Message (Option Signature),
      LogsReads (fun o : OutcomeValue ↦ o.2.2.1) (emptyHardwiredCells RateBits CapacityBits)
        ((verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit) Δ.publicKey run.1.1
          run.1.2).map fun result ↦ (run, result.1)) := fun run ↦
    (logsReads_verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit) Δ.publicKey
      run.1.1 run.1.2).map _ fun _ ↦ extendsAll_refl _
  have hn : ∀ run : (Message × Signature) × SigningLog Message (Option Signature),
      IFreeM.IsChargeBound ((verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit)
        Δ.publicKey run.1.1 run.1.2).map fun result ↦ (run, result.1))
        (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0)
        (3 * verifyRoundBound) := fun run ↦
    isChargeBound_map _ _ (isChargeBound_verifyReads_classicalCalls Δ.inner
      (B := QReg.of Unit) (Memory := Unit) Δ.publicKey run.1.1 run.1.2)
  have h := tsum_potential_failProjector_bind_le hardwired₀ I
    (hardwiredChallenged Δ (logRequests (withSigningLog (A Δ.publicKey)) [])) _ _ hk hn hρ
  rw [← hx] at h
  exact h

/-! ## A bad read log as an event of the hardwired register -/

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-- **The event of `TargetBad`** of the per-tail target on the hardwired register: the final
hardwired union is in `TargetBad`. -/
def targetBadEvent (coins : Coins) : Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | hardwiredUnion s.2.1 s.1 ∈ TargetBad π rateDigest (coinTailTarget π seed coins)}

/-- A state holding a bad read log is in the event of `TargetBad`. -/
theorem mem_targetBadEvent_of_holdsLog {coins : Coins} {o : OutcomeValue}
    (hbad : LogBad π seed coins o) {s : HardwiredRegister RateBits CapacityBits Unit}
    (hs : HoldsLog o.2.2.1 s.1 s.2.1) : s ∈ targetBadEvent π seed coins :=
  hbad _ ((holdsLog_iff_extendsAll _ _ _).1 hs)

variable (A : SchemeAdversary)

/-- **The mass of a bad read log is at most an event weight plus the read error.** Let every
final state of the ideal game in the compressed runtime at the empty cells be supported on
`support`, and let every state of `support` holding a bad read log be in `event`. Then the mass
of `logBadSet` in the purified runtime is at most the event weight of `event` in the compressed
runtime plus `3 · verifyRoundBound · 2 / 2^512`. -/
theorem logBadMass_le_eventWeight_of_supported [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogBad π seed coins o})
    (event : Set (HardwiredRegister RateBits CapacityBits Unit)) [DecidablePred (· ∈ event)]
    (support : Set (HardwiredRegister RateBits CapacityBits Unit))
    (hsupp : ∀ p, QuerySupportedOn
      (fun q : p.1 × HardwiredRegister RateBits CapacityBits Unit ↦ q.2) support
      (((spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
        ()).run .instruments (hardwiredGameOutcome (coinData π seed coins) A)).branch p
        ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix)))
    (hlog : ∀ o, LogBad π seed coins o → ∀ s ∈ support, HoldsLog o.2.2.1 s.1 s.2.1 → s ∈ event) :
    finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
          ()).eventWeight .instruments (hardwiredProjector event)
          (hardwiredGameOutcome (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) := by
  have hρ₀ : ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix).PosSemidef :=
    ((SubState.basis ()).prod (spongeHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init).posSemidef
  have htr : ENNReal.ofReal ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits
      CapacityBits (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix).trace.re ≤ 1 :=
    ENNReal.ofReal_le_one.2 ((SubState.basis ()).prod (spongeHardwiredRuntime RateBits
      CapacityBits (emptyHardwiredCells RateBits CapacityBits) ()).init).trace_re_le_one
  -- the mass of a bad read log is a law of the outcome, the same in the compressed runtime
  have hlaw : finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      finalMass (spongeHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix)
        (fun p ↦ {_a | p.2.2 ∈ {o | LogBad π seed coins o}}) := by
    have hpure := finalMass_leaf_eq_evalDistMap (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
      (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2) hmeas
    have hcomp := finalMass_leaf_eq_evalDistMap (spongeHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
      (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2) hmeas
    have hlaws := (evalDistMap_tableRuntime_eq_purifiedHardwired
      (emptyHardwiredCells RateBits CapacityBits) () .instruments
      (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ())
      (fun p ↦ p.2.2)).symm.trans
      (evalDistMap_tableRuntime_emptyHardwiredCells () .instruments _ _ _)
    calc _ ≤ finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
          (fun p ↦ {_a | p.2.2 ∈ {o | LogBad π seed coins o}}) :=
          tsum_le_tsum fun p ↦ diagonalMass_mono
            (fun a (ha : a ∈ logBadSet π seed coins p) ↦ ha.2) _
      _ = _ := hpure.trans ((congrArg (fun μ ↦ μ {o | LogBad π seed coins o}) hlaws).trans
          hcomp.symm)
  refine hlaw.trans ?_
  rw [eventWeight_eq_tsum_potential (spongeHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments (hardwiredProjector event)
    (hardwiredGameOutcome (coinData π seed coins) A)]
  have hread := tsum_potential_failProjector_hardwiredGameOutcome_le (coinData π seed coins) A
    (emptyHardwiredCells RateBits CapacityBits) .instruments hρ₀
  refine le_trans ?_ (add_le_add le_rfl (hread.trans (by
    rw [← mul_one ((3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512)), mul_assoc]
    gcongr)))
  rw [← tsum_add]
  unfold finalMass
  refine tsum_le_tsum fun p ↦ ?_
  have hσ := ((spongeHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).run .instruments
    (hardwiredGameOutcome (coinData π seed coins) A)).posSemidef_branch_apply p hρ₀
  dsimp only
  by_cases hp : LogBad π seed coins p.2.2
  · rw [show {_a | p.2.2 ∈ {o | LogBad π seed coins o}} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ hp, ← ofReal_trace_re_eq_diagonalMass_univ _ hσ]
    exact ofReal_trace_re_le_potential_add_of_supported _ support _ (hlog _ hp) hσ (hsupp p)
  · rw [show {_a | p.2.2 ∈ {o | LogBad π seed coins o}} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ha ↦ hp ha, diagonalMass_empty]
    exact zero_le

open scoped Classical in
/-- **The mass of a bad read log is at most the event weight of `TargetBad` plus the read
error.** The mass of `logBadSet` in the purified runtime is at most the event weight of the
final hardwired union being in `TargetBad` of the per-tail target, in the compressed runtime at
the empty cells, plus `3 · verifyRoundBound · 2 / 2^512`. -/
theorem logBadMass_le_eventWeight [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogBad π seed coins o}) :
    finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
          ()).eventWeight .instruments (hardwiredProjector (targetBadEvent π seed coins))
          (hardwiredGameOutcome (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) :=
  logBadMass_le_eventWeight_of_supported π seed A hmeas (targetBadEvent π seed coins) Set.univ
    (fun _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)
    fun _ hbad _ _ hs ↦ mem_targetBadEvent_of_holdsLog π seed hbad hs

end leanSphincs.Quantum

end
