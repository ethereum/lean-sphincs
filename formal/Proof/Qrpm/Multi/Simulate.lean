module

public import Proof.Quantum.Compat.MultiRpmSecurity
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security
public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Multi.Compile
public import Proof.Qrpm.Assembly.CoreSim
public import Proof.Qrpm.Assembly.PathsRounds
public import Proof.Quantum.Multi.Serial

@[expose] public section

/-!
# The six-call simulation of the multi-user permutation game

Each forward or inverse call of a tagged adversary on the registers `rpmReg (X × Z)` is compiled
into the six-call sponge simulation `simCompiler π` (`simulate`); every tagged signing request and
every local instrument is kept.

* **Fixed functions** (`lawOf_simulate_fn`, `winOf_simulate_fn`): against the oracles of fixed
  sponge functions `t = (h, k, k')`, the compiled tagged adversary has the law (forgery, selected
  user and chronological tagged log) of the source against `spongePerm t π` and its inverse.
* **Budgets** (`taggedBounded_simulate`): `q` direct calls become `6 q`; the total and every
  per-user signing count are kept.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler fnDirect oracle_simBlock)
open leanSphincs.QuantumGame.Qrpm.Paths (avg_perm)

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {n P : ℕ}

/-- **The tagged six-call simulation**: each forward or inverse call becomes `simCompiler π`'s
block of two calls each of `h`, `k`, `k'`; signing requests and local operations are kept. -/
noncomputable def simulate (π : Equiv.Perm (X × Z)) (a : TaggedAdversary n (rpmReg (X × Z))) :
    TaggedAdversary n (spongeIn X Z) :=
  compile (simCompiler π) a

theorem simulate_apply (π : Equiv.Perm (X × Z)) (a : TaggedAdversary n (rpmReg (X × Z)))
    (pk : Fin n → PK) : simulate π a pk = Compile.translate (simCompiler π) (a pk) :=
  rfl

/-- Against any runtime of the three sponge ports, the simulation has the law of the source
against the oracle that the blocks implement. -/
theorem lawOf_simulate (π : Equiv.Perm (X × Z)) (O : QuantumRuntime (directSpec (spongeIn X Z)))
    (h : Honest n) (a : TaggedAdversary n (rpmReg (X × Z))) :
    lawOf O h (simulate π a) = lawOf ((simCompiler π).oracle O) h a :=
  lawOf_compile _ O h a

/-- **Exact simulation at fixed sponge functions**: the law of the source against
`spongePerm t π` and its inverse. -/
theorem lawOf_simulate_fn (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest n)
    (a : TaggedAdversary n (rpmReg (X × Z))) :
    lawOf (fnDirect t) h (simulate π a) =
      lawOf (unitaryOracle (rpmAct (spongePerm t π))) h a := by
  rw [lawOf_simulate, oracle_simBlock]

theorem winOf_simulate_fn (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest n)
    (a : TaggedAdversary n (rpmReg (X × Z))) :
    winOf (fnDirect t) h (simulate π a) = winOf (unitaryOracle (rpmAct (spongePerm t π))) h a := by
  rw [winOf, winOf, lawOf_simulate_fn]

/-- Six sponge calls per call; the total and every per-user signing count are kept. -/
theorem taggedBounded_simulate (π : Equiv.Perm (X × Z)) {a : TaggedAdversary n (rpmReg (X × Z))}
    {q B s : ℕ} (ha : TaggedBounded a q B s) : TaggedBounded (simulate π a) (6 * q) B s :=
  taggedBounded_compile _ ha

end generic

/-! ## The Keccak permutation -/

section keccak

variable {n P : ℕ}

/-- The action of the Keccak permutation `sigmaOf φ` on the sponge coordinates is that of `φ`. -/
theorem rpmAction_permCongr_symm (φ : Equiv.Perm (X × Z)) :
    rpmAction (keccakStateEquiv.permCongr.symm φ) = rpmAct φ := by
  rw [rpmAction]
  exact congrArg rpmAct (Equiv.ext fun x ↦ by simp [Equiv.permCongr])

end keccak

end leanSphincs.QuantumGame.Multi.Qrpm

end
