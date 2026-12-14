module

public import Proof.Qrpm.Parallel.ShortOp
public import Proof.Qrpm.Parallel.ShortEvent
public import Proof.Qrpm.Parallel.CapacityOpCert
public import Proof.Qrpm.Parallel.ShortRate
public import Proof.Qrpm.Parallel.Reserve
public import Proof.Qrpm.Parallel.ShortFresh
public import Proof.Qrpm.Parallel.Fresh
public import Proof.Qrpm.Parallel.Vector

@[expose] public section

/-!
# The operator hypotheses of the mixed transition at the actual short shadow event

The mixed sublayer of §5.3 consumes, for one event `B` of the hardwired register,

* `h` locality: `B s ↔ ∃ z, badH z s` and `CellLocal (compressReg X Z M) hRead badH`;
* a positive witness of at most 24 keys for each capacity port:
  `PortWitness (compressReg X Z M) kRead B wit` (and `k'Read`), `(wit s).card ≤ 24`;
* per-port graded scalar fresh estimates `ScalarFreshAt` with the port's own rate;
* grade growth by at most one per scalar call.

This file supplies all of them for the actual short shadow event `shadow6 π F str cov d`: the
short structural or coverage event read on the union `union F D` of the frozen register `F` and the
live databases, ignoring the actual hardwired cells and the memory.

* `mem_shadow6_iff_badH6`, `cellLocal_badH6`: the event is the union of the cells
  `badH6 z = cell6 (structural) z ∨ cell6 (coverage) z` on the union, each local at its own `h`
  address; not short good counts at every cell.
* `witK6`, `witK'6`, `card_witK6_le`, `card_witK'6_le`, `portWitness_shadow6_k`,
  `portWitness_shadow6_k'`: the `k` (`k'`) keys of the fixed short witness of the member
  disjunct, at most 24.
* `scalarFreshAt_shadow6_h`, `…_k`, `…_k'`: from a port bound of every slice with rates
  `εh`, `εk`, `εk'`, the rates `6 εh`, `6 εk`, `6 εk'` (no maximum over the ports).
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel _root_.Quantum.Sponge.Short
open _root_.Quantum.Qrom (Bits)
open scoped ENNReal

section keccak

variable [leanSphincs.Params] {M : Type} [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {F : Hw KeccakRate KeccakCapacity}
  {str : List KeccakRate → Option (Bits 144)} {cov : List KeccakRate → Bool}
  {d : Multiset leanSphincs.Security.ForsPrice.View}

/-- The structural short target event. -/
abbrev strBad6 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : List KeccakRate → Option (Bits 144)) : Set (Dbs KeccakRate KeccakCapacity) :=
  TargetBad6 π truncate144 str

/-- The coverage short target event. -/
noncomputable abbrev covBad6 (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) : Set (Dbs KeccakRate KeccakCapacity) :=
  TargetBad6 π (leanSphincs.QuantumGame.Qrpm.Event.covOut d)
    (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov)

/-- Cell `z` of the short QRPM event of a triple. -/
def cellKey6 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : List KeccakRate → Option (Bits 144)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) (z : KeccakCapacity)
    (U : Dbs KeccakRate KeccakCapacity) : Prop :=
  cell6 π truncate144 str z U ∨
    cell6 π (leanSphincs.QuantumGame.Qrpm.Event.covOut d)
      (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov) z U

theorem keyBad6_eq : {U | KeyBad6 π str cov d U} = strBad6 π str ∪ covBad6 π cov d := rfl

/-- **`h` locality of the short QRPM event of a triple.** -/
theorem hCells_keyBad6 : HCells {U | KeyBad6 π str cov d U} (cellKey6 π str cov d) := by
  rw [keyBad6_eq]
  exact hCells_targetBad6.union hCells_targetBad6

/-- Cell `z` of the short shadow event. -/
def badH6 (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (F : Hw KeccakRate KeccakCapacity)
    (str : List KeccakRate → Option (Bits 144)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) (z : KeccakCapacity)
    (s : HwReg KeccakRate KeccakCapacity M) : Prop :=
  liveCell F (cellKey6 π str cov d) z s

/-- The short shadow event is the live event of `KeyBad6` on the union. -/
theorem mem_shadow6_iff_liveEv (s : HwReg KeccakRate KeccakCapacity M) :
    s ∈ shadow6 (M := M) π F str cov d ↔ liveEv F {U | KeyBad6 π str cov d U} s :=
  Iff.rfl

/-- **The short shadow event is the union of its `h` cells.** -/
theorem mem_shadow6_iff_badH6 (s : HwReg KeccakRate KeccakCapacity M) :
    s ∈ shadow6 (M := M) π F str cov d ↔ ∃ z, badH6 π F str cov d z s :=
  liveEv_iff_exists_liveCell hCells_keyBad6 F s

/-- **Cell locality of the `h` port for the short shadow event.** -/
theorem cellLocal_badH6 :
    CellLocal (compressReg KeccakRate KeccakCapacity M) hRead (badH6 (M := M) π F str cov d) :=
  cellLocal_liveCell hCells_keyBad6 F

/-! ## The capacity witnesses -/

/-- The `k` keys witnessing a short QRPM triple. -/
noncomputable def keyWitK6 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : List KeccakRate → Option (Bits 144)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) :
    Dbs KeccakRate KeccakCapacity → Finset KeccakRate :=
  witUnion (strBad6 π str) (kWit6 π truncate144 str)
    (kWit6 π (leanSphincs.QuantumGame.Qrpm.Event.covOut d)
      (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov))

/-- The `k'` keys witnessing a short QRPM triple. -/
noncomputable def keyWitK'6 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : List KeccakRate → Option (Bits 144)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) :
    Dbs KeccakRate KeccakCapacity → Finset KeccakRate :=
  witUnion (strBad6 π str) (k'Wit6 π truncate144 str)
    (k'Wit6 π (leanSphincs.QuantumGame.Qrpm.Event.covOut d)
      (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov))

theorem kWit_keyBad6 : KWit {U | KeyBad6 π str cov d U} (keyWitK6 π str cov d) := by
  rw [keyBad6_eq]
  exact kWit_targetBad6.union kWit_targetBad6

theorem k'Wit_keyBad6 : K'Wit {U | KeyBad6 π str cov d U} (keyWitK'6 π str cov d) := by
  rw [keyBad6_eq]
  exact k'Wit_targetBad6.union k'Wit_targetBad6

/-- The `k` witness of a state of the hardwired register: the keys of its union. -/
noncomputable def witK6 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 144))
    (cov : List KeccakRate → Bool) (d : Multiset leanSphincs.Security.ForsPrice.View)
    (s : HwReg KeccakRate KeccakCapacity M) : Finset KeccakRate :=
  keyWitK6 π str cov d (union F s.1)

/-- The `k'` witness of a state of the hardwired register. -/
noncomputable def witK'6 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 144))
    (cov : List KeccakRate → Bool) (d : Multiset leanSphincs.Security.ForsPrice.View)
    (s : HwReg KeccakRate KeccakCapacity M) : Finset KeccakRate :=
  keyWitK'6 π str cov d (union F s.1)

theorem card_witK6_le (s : HwReg KeccakRate KeccakCapacity M) :
    (witK6 π F str cov d s).card ≤ 24 :=
  card_witUnion_le (fun _ ↦ card_kWit6_le _) (fun _ ↦ card_kWit6_le _) _

theorem card_witK'6_le (s : HwReg KeccakRate KeccakCapacity M) :
    (witK'6 π F str cov d s).card ≤ 24 :=
  card_witUnion_le (fun _ ↦ card_k'Wit6_le _) (fun _ ↦ card_k'Wit6_le _) _

/-- **The `k` port against the short witness of the short shadow event.** -/
theorem portWitness_shadow6_k :
    PortWitness (compressReg KeccakRate KeccakCapacity M) kRead
      (· ∈ shadow6 (M := M) π F str cov d) (witK6 π F str cov d) :=
  fun q q' s s' h hs' ↦ portWitness_live_k kWit_keyBad6 F q q' s s' h hs'

/-- **The `k'` port against the short witness of the short shadow event.** -/
theorem portWitness_shadow6_k' :
    PortWitness (compressReg KeccakRate KeccakCapacity M) k'Read
      (· ∈ shadow6 (M := M) π F str cov d) (witK'6 π F str cov d) :=
  fun q q' s s' h hs' ↦ portWitness_live_k' k'Wit_keyBad6 F q q' s s' h hs'

/-! ## The scalar fresh estimates -/

section fresh

open scoped Classical

variable {n : ℕ} {εh εk εk' : ℝ≥0∞}
  (hε : ∀ W m, PortBound (slice (shadow6 (M := M) π F str cov d) W m) (n + 1) εh εk εk')

include hε

/-- **The `h` port of the short shadow event**, rate `6 εh`. -/
theorem scalarFreshAt_shadow6_h (hεtop : εh ≠ ⊤) :
    ScalarFreshAt (compressReg KeccakRate KeccakCapacity M) hRead
      (· ∈ shadow6 (M := M) π F str cov d) (fun s ↦ dbGrade s.1) n (6 * εh.toReal) :=
  scalarFreshAt_hRead _ upClosed_slice_shadow6 hε hεtop

/-- **The `k` port of the short shadow event**, rate `6 εk`. -/
theorem scalarFreshAt_shadow6_k (hεtop : εk ≠ ⊤) :
    ScalarFreshAt (compressReg KeccakRate KeccakCapacity M) kRead
      (· ∈ shadow6 (M := M) π F str cov d) (fun s ↦ dbGrade s.1) n (6 * εk.toReal) :=
  scalarFreshAt_kRead _ upClosed_slice_shadow6 hε hεtop

/-- **The `k'` port of the short shadow event**, rate `6 εk'`. -/
theorem scalarFreshAt_shadow6_k' (hεtop : εk' ≠ ⊤) :
    ScalarFreshAt (compressReg KeccakRate KeccakCapacity M) k'Read
      (· ∈ shadow6 (M := M) π F str cov d) (fun s ↦ dbGrade s.1) n (6 * εk'.toReal) :=
  scalarFreshAt_k'Read _ upClosed_slice_shadow6 hε hεtop

end fresh

/-! ## The rates of the three ports against `price6` -/

/-- **The combined rate of the three ports** fits `price6 d = 6 (2^-144 + price d + 2^-160)`: the
`h` rate `6 (u + price d)` plus `96` times each capacity rate `6 c(T)`, given
`192 c(T) ≤ 2^-160`. -/
theorem portRates_le_price6 {T : ℕ} (h192 : 192 * capFrac T ≤ (2 ^ 160 : ℝ≥0∞)⁻¹) :
    6 * (shortH d).toReal + 96 * (6 * (capFrac T).toReal) + 96 * (6 * (capFrac T).toReal) ≤
      (leanSphincs.QuantumGame.Qrpm.Book.price6 d).toReal := by
  have hH := shortH_ne_top d
  have hC := capFrac_ne_top T
  have hP : leanSphincs.QuantumGame.Qrpm.Book.price6 d ≠ ⊤ := by
    unfold leanSphincs.QuantumGame.Qrpm.Book.price6
    exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨by simp, leanSphincs.Security.ForsPrice.price_ne_top d⟩, by simp⟩)
  have hle : 6 * (shortH d + 192 * capFrac T) ≤ leanSphincs.QuantumGame.Qrpm.Book.price6 d := by
    unfold leanSphincs.QuantumGame.Qrpm.Book.price6
    exact mul_le_mul' le_rfl (add_le_add (le_of_eq rfl) h192)
  have e : (6 * (shortH d + 192 * capFrac T)).toReal =
      6 * (shortH d).toReal + 96 * (6 * (capFrac T).toReal) + 96 * (6 * (capFrac T).toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hH (ENNReal.mul_ne_top (by simp) hC),
      ENNReal.toReal_mul]
    norm_num
    ring
  rw [← e]
  exact ENNReal.toReal_mono hP hle

/-! ## The bare sublayer rule of the short shadow event -/

/-- The capacity responses form a group of exponent two. -/
theorem keccakCapacity_add_self (z : KeccakCapacity) : z + z = 0 :=
  funext fun i ↦ by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize z i = a
    revert a
    decide

section bare

open scoped Classical

variable {P : ℕ}

/-- **The mixed sublayer rule at the actual short shadow event (§5.3).** For the frozen register
`F` of at most `NF` rows per table, a width-`P` sublayer with any ports `b` of runtime 2, from any
input supported on live grades `≤ n` with `NF + n + P + 2 ≤ 2^142`: the output is supported on
grades `≤ n + P` (any input, no positivity), and for a positive semidefinite input

`√mass_B(σ) ≤ √mass_B(ρ) + √(P · price6 d · tr ρ)`,

`B = shadow6 π F str cov d`, `price6 d = 6 (2^-144 + price d + 2^-160)`. The `h` group is charged
`6 (2^-144 + price d)` through its cell locality; the `k`, `k'` groups `6 c(NF + n + P + 1)` each
through the 24-key witness and the rotation, absorbed in `2^-160` (`mul_capFrac_le_wide`). -/
theorem bareRule_shadow6_of (hπ : PermGood π 18) (hS : SparseLines π) {NF C : ℕ}
    (hF : dbGrade F ≤ NF) (hC : NF + C + 2 ≤ 2 ^ 142) :
    BareRule (M := M) P C (shadow6 (M := M) π F str cov d)
      (leanSphincs.QuantumGame.Qrpm.Book.price6 d) := by
  intro b n hn ρ hρg
  have hg : ∀ p, GrowsBy (fun x : (Round.Addr KeccakRate KeccakCapacity p ×
      Round.Resp KeccakRate KeccakCapacity p) × HwReg KeccakRate KeccakCapacity M ↦
        dbGrade x.2.1) 1 (hwPort (Round.read2 p)) := by
    intro p
    cases p
    · exact growsBy_hRead (X := KeccakRate) (Z := KeccakCapacity) (M := M)
    · exact growsBy_kRead (X := KeccakRate) (Z := KeccakCapacity) (M := M)
    · exact growsBy_k'Read (X := KeccakRate) (Z := KeccakCapacity) (M := M)
  refine ⟨querySupportedOn_hwPort_layerRead b Round.read2 (fun s ↦ dbGrade s.1) hg hρg,
    fun hρ ↦ ?_⟩
  have hT : NF + (n + P + 1) + 1 ≤ 2 ^ 142 := by omega
  have hε := fun W m ↦ portBound_slice_shadow6 (M := M) (π := π) (F := F) (str := str)
    (cov := cov) (d := d) hπ hS hF (n + P + 1) W m
  have h := rpow_potential_hwPort_layerRead_le b Round.read2 (shadow6 (M := M) π F str cov d)
    (fun s ↦ dbGrade s.1) n hg keccakCapacity_add_self (badH6 π F str cov d)
    mem_shadow6_iff_badH6 cellLocal_badH6 (by positivity) (by positivity) (by positivity)
    (portRates_le_price6 (mul_capFrac_le_wide hT))
    (scalarFreshAt_shadow6_h hε (shortH_ne_top d))
    (scalarFreshAt_shadow6_k hε (capFrac_ne_top _))
    (scalarFreshAt_shadow6_k' hε (capFrac_ne_top _))
    portWitness_shadow6_k card_witK6_le portWitness_shadow6_k' card_witK'6_le hρ hρg
  have hP : leanSphincs.QuantumGame.Qrpm.Book.price6 d ≠ ⊤ := by
    unfold leanSphincs.QuantumGame.Qrpm.Book.price6
    exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨by simp, leanSphincs.Security.ForsPrice.price_ne_top d⟩, by simp⟩)
  rwa [ENNReal.ofReal_toReal hP] at h

/-- **The bare sublayer rule at the account ceiling**: frozen register of at most `2^79` rows,
live grades up to `2^139`. -/
theorem bareRule_shadow6 (hπ : PermGood π 18) (hS : SparseLines π) (hF : dbGrade F ≤ 2 ^ 79) :
    BareRule (M := M) P (2 ^ 139) (shadow6 (M := M) π F str cov d)
      (leanSphincs.QuantumGame.Qrpm.Book.price6 d) :=
  bareRule_shadow6_of hπ hS hF (by norm_num)

end bare

end keccak

/-! ## The ledger instance -/

section book

variable {M : Type} [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)}
  {p : leanSphincs.Spec.Profile} {Pw : leanSphincs.QuantumGame.Private.Word}
  {T : leanSphincs.QuantumGame.Private.Table}
  {y : @leanSphincs.QuantumGame.Qrpm.Paths.Round p.params → leanSphincs.QuantumBridge.X}
  {f : leanSphincs.QuantumGame.Qrpm.Paths.JointKey}
  {t : SpongeKeys leanSphincs.QuantumBridge.X leanSphincs.QuantumBridge.Z}
  {j : @leanSphincs.QuantumGame.StaticWave.Journal p.params}
  {d : Multiset (@leanSphincs.Security.ForsPrice.View p.params)} {P : ℕ}

open scoped Classical in
/-- **The bare sublayer rule at the ledger event `B6`**: the frozen register is `startHw` (at most
`2^79` rows per table, `dbGrade_startHw_le`), live grades up to `2^139`. The register's memory carries no decidable equality of its own; it
is classical. -/
theorem bareRule_bad6 (hπ : PermGood π 18) (hS : SparseLines π) :
    letI := p.params
    BareRule (X := leanSphincs.QuantumBridge.X) (Z := leanSphincs.QuantumBridge.Z)
      (M := Finset (@leanSphincs.QuantumGame.Qrpm.Paths.Joint.Coord p.params) × M) P (2 ^ 139)
      (bad6 (M := M) π p Pw T y f t j d) (leanSphincs.QuantumGame.Qrpm.Book.price6 d) :=
  letI := p.params
  bareRule_shadow6 hπ hS dbGrade_startHw_le

end book

end leanSphincs.QuantumGame.Parallel.Qrpm

end
