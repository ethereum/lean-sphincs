module

public import leanSphincs.Quantum.SpongeOutputs
public import leanSphincs.Quantum.SpongeEvent

@[expose] public section

/-!
# The capacity events as fresh-cell-bounded database events

Slice T3 of `quantum-security/qrpm-design.md` (§3.5, the capacity events: "the sponge's inner
collisions and recorded jumps, which the decomposition's analysis bounds through the capacity").
The sets `CollisionBad π truncate` and `PreimageBad π truncate output₀` of
`Quantum/SpongeOutputs.lean` are upward closed and miss the empty databases, and their per-port
single-update counts give a `FreshCellBound`, so the event bounds of `Quantum/SpongeEvent.lean`
and `Quantum/HardwiredEvent.lean` apply: a program of `queries` calls to the three key tables
ends with its databases bad, or holding a collision (a path to `output₀`), with weight at most
`6 queries² ε`, for `π` good with bound `bound` and `ε` the largest per-port fraction
(`collisionRateBound`, `preimageRateBound`).

`TargetBad π truncate target` generalizes `PreimageBad` from one output for all tails to a
target `target blocks` per tail `blocks` (`none` for tails without a target): the databases that
are bad or in which some tail reaches its own target. This is the shape of the scheme's events
of §3.5: a hidden target per address. It is upward closed and misses the empty databases. A
fresh `rateKey` cell runs through at most one head-tail of a good database, which has at most
one target, so at most `fiberBound` answers (the fiber bound of `truncate`) flip a database into
the set; for `capacityKeyIn` and `capacityKeyOut`, outside the values of `card_bad_le_of_tails`
the paths are the old ones, which gives the counts of `preimageRateBound`
(`freshCellBound_targetBad`).

Status: a toolkit result. No security statement about leanSphincs is proved in this file; the
scheme's events of §3.5 (`HiddenTargetHit`, `CoverageHit`, `RevealedCodewordHit`) are slice S5.
-/

namespace leanSphincs.Quantum

open _root_.Quantum
open scoped ENNReal

variable {Rate Capacity Output : Type} {π : Equiv.Perm (Rate × Capacity)}
  {truncate : Rate → Output}

section Update

variable [AddCommGroup Capacity]

theorem extendsAll_setRateKey [DecidableEq Capacity] (databases : SpongeDatabases Rate Capacity)
    {capacity : Capacity} (hfresh : databases.rateKey capacity = none) (value : Rate) :
    ExtendsAll (databases.setRateKey capacity value) databases := by
  refine ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun capacity' keyRate h ↦ ?_⟩
  by_cases hcapacity' : capacity' = capacity
  · subst hcapacity'; simp [hfresh] at h
  · simp [Function.update_of_ne hcapacity', h]

theorem extendsAll_setCapacityKeyIn [DecidableEq Rate] (databases : SpongeDatabases Rate Capacity)
    {block : Rate} (hfresh : databases.capacityKeyIn block = none) (value : Capacity) :
    ExtendsAll (databases.setCapacityKeyIn block value) databases := by
  refine ⟨⟨fun block' keyIn h ↦ ?_, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩
  by_cases hblock' : block' = block
  · subst hblock'; simp [hfresh] at h
  · simp [Function.update_of_ne hblock', h]

theorem extendsAll_setCapacityKeyOut [DecidableEq Rate]
    (databases : SpongeDatabases Rate Capacity) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none) (value : Capacity) :
    ExtendsAll (databases.setCapacityKeyOut rateMid value) databases := by
  refine ⟨⟨fun _ _ h ↦ h, fun rateMid' keyOut h ↦ ?_⟩, fun _ _ h ↦ h⟩
  by_cases hrateMid' : rateMid' = rateMid
  · subst hrateMid'; simp [hfresh] at h
  · simp [Function.update_of_ne hrateMid', h]

/-- A set of databases closed under removing cells is upward closed: a database outside it
stays outside after removing cells, so one inside stays inside after adding them. -/
theorem upwardClosed_of_extendsAll [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
    [DecidableEq Capacity] {event : Set (SpongeDatabases Rate Capacity)}
    (hevent : ∀ databases databases', ExtendsAll databases databases' → databases' ∈ event →
      databases ∈ event) : UpwardClosed event where
  capacityKeyIn databases hD _ value hfresh :=
    hevent _ databases (extendsAll_setCapacityKeyIn databases hfresh value) hD
  capacityKeyOut databases hD _ value hfresh :=
    hevent _ databases (extendsAll_setCapacityKeyOut databases hfresh value) hD
  rateKey databases hD _ value hfresh :=
    hevent _ databases (extendsAll_setRateKey databases hfresh value) hD

variable [AddCommGroup Rate]

theorem upwardClosed_collisionBad [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
    [DecidableEq Capacity] : UpwardClosed (CollisionBad π truncate) :=
  upwardClosed_of_extendsAll fun _ _ hext hD ↦
    hD.imp (fun hbad hgood ↦ hbad (hgood.of_extendsAll hext)) (OutputCollision.mono hext)

theorem upwardClosed_preimageBad [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
    [DecidableEq Capacity] (output₀ : Output) :
    UpwardClosed (PreimageBad π truncate output₀) :=
  upwardClosed_of_extendsAll fun _ _ hext hD ↦
    hD.imp (fun hbad hgood ↦ hbad (hgood.of_extendsAll hext)) (ReachesOutput.mono hext)

end Update

/-! ## The empty databases -/

section Empty

variable [AddCommGroup Capacity]

theorem isTail_emptyDatabases {blocks : List Rate} {capacity : Capacity}
    (h : IsTail π (emptyDatabases Rate Capacity) blocks capacity) :
    blocks = [] ∧ capacity = 0 := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ hkeyIn => exact absurd hkeyIn (by simp [Database.empty])

theorem goodDatabases_emptyDatabases : GoodDatabases π (emptyDatabases Rate Capacity) := by
  refine ⟨fun capacity blocks blocks' h h' ↦
    (isTail_emptyDatabases h).1.trans (isTail_emptyDatabases h').1.symm, ?_⟩
  rintro state ⟨block, capacity, keyIn, -, hkeyIn, -⟩
  exact absurd hkeyIn (by simp [Database.empty])

variable [AddCommGroup Rate]

theorem not_mem_collisionBad_emptyDatabases :
    emptyDatabases Rate Capacity ∉ CollisionBad π truncate := by
  rintro (h | ⟨blocks, blocks', output, -, ⟨capacity, rateMid, keyRate, -, hkeyRate, -⟩, -⟩)
  · exact h goodDatabases_emptyDatabases
  · exact absurd hkeyRate (by simp [Database.empty])

theorem not_mem_preimageBad_emptyDatabases (output₀ : Output) :
    emptyDatabases Rate Capacity ∉ PreimageBad π truncate output₀ := by
  rintro (h | ⟨blocks, capacity, rateMid, keyRate, -, hkeyRate, -⟩)
  · exact h goodDatabases_emptyDatabases
  · exact absurd hkeyRate (by simp [Database.empty])

end Empty

/-! ## Fresh-cell bounds -/

section Fresh

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Rate] [DecidableEq Rate]
  [Fintype Capacity] [DecidableEq Capacity] [DecidableEq Output] {bound fiberBound : ℕ}

/-- The largest per-port fraction of fresh answers entering `CollisionBad`, for databases below
`size` entries: `size * fiberBound / |Rate|` for `rateKey`, and the `capacityKeyIn`,
`capacityKeyOut` counts over `|Capacity|`. -/
noncomputable def collisionRateBound (Rate Capacity : Type) [Fintype Rate] [Fintype Capacity]
    (size bound fiberBound : ℕ) : ℝ≥0∞ :=
  max ((size * fiberBound : ℕ) / Fintype.card Rate : ℝ≥0∞)
    (max (((size + 1) * ((size + 1) * size + 2 * size) * bound : ℕ) / Fintype.card Capacity :
        ℝ≥0∞)
      (((size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound + size :
        ℕ) / Fintype.card Capacity : ℝ≥0∞))

open scoped Classical in
/-- The fresh-cell bound of `CollisionBad`: the rates of `collisionRateBound`. -/
theorem freshCellBound_collisionBad (hπ : GoodPermutation π bound)
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (size : ℕ) :
    FreshCellBound (CollisionBad π truncate) size
      (collisionRateBound Rate Capacity size bound fiberBound) where
  capacityKeyIn databases hD hsizeIn hsizeOut _ block hfresh := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_collisionBad_setCapacityKeyIn_le hπ hD hsizeIn.le hsizeOut.le hfresh
  capacityKeyOut databases hD hsizeIn hsizeOut hsizeRate rateMid hfresh := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_collisionBad_setCapacityKeyOut_le hπ hD hsizeRate.le hsizeIn.le
      hsizeOut.le hfresh
  rateKey databases hD _ _ hsizeRate capacity hfresh := by
    refine le_trans ?_ (le_max_left _ _)
    gcongr
    exact_mod_cast card_collisionBad_setRateKey_le hfiber hD hsizeRate.le hfresh

/-- The largest per-port fraction of fresh answers entering `PreimageBad`: `fiberBound / |Rate|`
for `rateKey`, and the `capacityKeyIn`, `capacityKeyOut` counts over `|Capacity|`. -/
noncomputable def preimageRateBound (Rate Capacity : Type) [Fintype Rate] [Fintype Capacity]
    (size bound fiberBound : ℕ) : ℝ≥0∞ :=
  max ((fiberBound : ℕ) / Fintype.card Rate : ℝ≥0∞)
    (max (((size + 1) * ((size + 1) * size + 2 * size) * bound : ℕ) / Fintype.card Capacity :
        ℝ≥0∞)
      (((size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound + size :
        ℕ) / Fintype.card Capacity : ℝ≥0∞))

open scoped Classical in
/-- The fresh-cell bound of `PreimageBad`: the rates of `preimageRateBound`. -/
theorem freshCellBound_preimageBad (hπ : GoodPermutation π bound)
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (output₀ : Output) (size : ℕ) :
    FreshCellBound (PreimageBad π truncate output₀) size
      (preimageRateBound Rate Capacity size bound fiberBound) where
  capacityKeyIn databases hD hsizeIn hsizeOut _ block hfresh := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_preimageBad_setCapacityKeyIn_le hπ hD hsizeIn.le hsizeOut.le hfresh
  capacityKeyOut databases hD hsizeIn hsizeOut hsizeRate rateMid hfresh := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_preimageBad_setCapacityKeyOut_le hπ hD hsizeRate.le hsizeIn.le
      hsizeOut.le hfresh
  rateKey databases hD _ _ _ capacity hfresh := by
    refine le_trans ?_ (le_max_left _ _)
    gcongr
    exact_mod_cast card_preimageBad_setRateKey_le hfiber hD hfresh

end Fresh

/-! ## Target events: a target output per tail -/

section Target

variable [AddCommGroup Rate] [AddCommGroup Capacity] {target : List Rate → Option Output}
  {databases : SpongeDatabases Rate Capacity}

/-- The databases that are bad or in which some tail `blocks` reaches its target
`target blocks`. -/
def TargetBad (π : Equiv.Perm (Rate × Capacity)) (truncate : Rate → Output)
    (target : List Rate → Option Output) : Set (SpongeDatabases Rate Capacity) :=
  {databases | ¬ GoodDatabases π databases ∨
    ∃ blocks output, target blocks = some output ∧
      TailReaches π databases truncate blocks output}

theorem not_mem_targetBad_iff :
    databases ∉ TargetBad π truncate target ↔ GoodDatabases π databases ∧
      ∀ blocks output, target blocks = some output →
        ¬ TailReaches π databases truncate blocks output := by
  simp [TargetBad]

/-- Fewer targets, fewer members. -/
theorem targetBad_mono {target' : List Rate → Option Output}
    (h : ∀ blocks output, target' blocks = some output → target blocks = some output) :
    TargetBad π truncate target' ⊆ TargetBad π truncate target :=
  fun _ hD ↦ hD.imp_right fun ⟨blocks, output, hblocks, hreach⟩ ↦
    ⟨blocks, output, h blocks output hblocks, hreach⟩

theorem TargetBad.mono {databases' : SpongeDatabases Rate Capacity}
    (hext : ExtendsAll databases databases') (hD' : databases' ∈ TargetBad π truncate target) :
    databases ∈ TargetBad π truncate target :=
  hD'.imp (fun hbad hgood ↦ hbad (hgood.of_extendsAll hext))
    fun ⟨blocks, output, hblocks, hreach⟩ ↦ ⟨blocks, output, hblocks, hreach.mono hext⟩

theorem upwardClosed_targetBad [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
    [DecidableEq Capacity] : UpwardClosed (TargetBad π truncate target) :=
  upwardClosed_of_extendsAll fun _ _ hext hD ↦ TargetBad.mono hext hD

theorem not_mem_targetBad_emptyDatabases :
    emptyDatabases Rate Capacity ∉ TargetBad π truncate target := by
  rintro (h | ⟨blocks, output, -, capacity, rateMid, keyRate, -, hkeyRate, -⟩)
  · exact h goodDatabases_emptyDatabases
  · exact absurd hkeyRate (by simp [Database.empty])

/-! ### Per-port flip counts -/

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  {size bound fiberBound : ℕ}

omit [Fintype Capacity] [DecidableEq Rate] in
open scoped Classical in
/-- The `rateKey` port: at most `fiberBound` values of a fresh cell flip into `TargetBad`. The
new paths run through the fresh capacity, whose head-tail in the good database is unique and
has one target, so the values lie in one translate of a fiber of `truncate`. -/
theorem card_targetBad_setRateKey_le [DecidableEq Output]
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (hD : databases ∉ TargetBad π truncate target) {capacity : Capacity}
    (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      databases.setRateKey capacity value ∈ TargetBad π truncate target).card ≤ fiberBound := by
  obtain ⟨hgood, htarget⟩ := not_mem_targetBad_iff.1 hD
  /- A flipping value reaches the target of a head-tail of `capacity`. -/
  have key : ∀ value, databases.setRateKey capacity value ∈ TargetBad π truncate target →
      ∃ blocks rateMid output, IsHeadTail π databases blocks capacity rateMid ∧
        target blocks = some output ∧ output = truncate (rateMid + value) := by
    rintro value (h | ⟨blocks, output, hblocks, hreach⟩)
    · exact absurd ((goodDatabases_rateKey_iff _).2 hgood) h
    rcases (tailReaches_setRateKey_iff hfresh).1 hreach with hreach | ⟨rateMid, hhead, he⟩
    · exact absurd hreach (htarget blocks output hblocks)
    · exact ⟨blocks, rateMid, output, hhead, hblocks, he⟩
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun value : Rate ↦
      databases.setRateKey capacity value ∈ TargetBad π truncate target) with
    he | ⟨value₀, hvalue₀⟩
  · simp [he]
  obtain ⟨blocks₀, rateMid₀, output₀, hhead₀, hblocks₀, -⟩ :=
    key value₀ (Finset.mem_filter.1 hvalue₀).2
  refine card_le_of_truncate_translate hfiber rateMid₀ output₀ fun value hvalue ↦ ?_
  obtain ⟨blocks, rateMid, output, hhead, hblocks, he⟩ := key value (Finset.mem_filter.1 hvalue).2
  obtain ⟨rfl, rfl⟩ := hgood.isHeadTail_unique hhead hhead₀
  obtain rfl := Option.some_injective _ (hblocks.symm.trans hblocks₀)
  exact he.symm

open scoped Classical in
/-- The `capacityKeyIn` port: outside `badCapacityKeyInValues` the tails, hence the paths, are
the old ones. -/
theorem card_targetBad_setCapacityKeyIn_le (hπ : GoodPermutation π bound)
    (hD : databases ∉ TargetBad π truncate target) (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {block : Rate}
    (hfresh : databases.capacityKeyIn block = none) :
    (Finset.univ.filter fun value : Capacity ↦
      databases.setCapacityKeyIn block value ∈ TargetBad π truncate target).card ≤
        (size + 1) * ((size + 1) * size + 2 * size) * bound := by
  obtain ⟨hgood, htarget⟩ := not_mem_targetBad_iff.1 hD
  refine le_trans (Finset.card_le_card fun value hvalue ↦ ?_)
    ((card_bad_le_of_tails (P := fun databases ↦ ∃ blocks output, target blocks = some output ∧
        TailReaches π databases truncate blocks output)
      (fun _ hext hrateKey htails ⟨blocks, output, hblocks, hreach⟩ ↦
        ⟨blocks, output, hblocks, hreach.of_tails hext hrateKey htails⟩)
      (fun ⟨blocks, output, hblocks, hreach⟩ ↦ htarget blocks output hblocks hreach) _ _
      (fun _ ↦ extends_setCapacityKeyIn hfresh) (fun _ ↦ rfl)
      fun _ hvalue ↦ setCapacityKeyIn_tails hgood hfresh hvalue).trans
        (card_badCapacityKeyInValues_le hgood hπ hsizeIn hsizeOut))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvalue).2⟩

open scoped Classical in
/-- The `capacityKeyOut` port: outside `badCapacityKeyOutOutputValues` the only new tail ends at
a capacity outside the domain of `databases.rateKey`, so no new path reaches an output. -/
theorem card_targetBad_setCapacityKeyOut_le (hπ : GoodPermutation π bound)
    (hD : databases ∉ TargetBad π truncate target) (hsizeRate : databases.rateKey.size ≤ size)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none) :
    (Finset.univ.filter fun value : Capacity ↦
      databases.setCapacityKeyOut rateMid value ∈ TargetBad π truncate target).card ≤
        (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
          size := by
  obtain ⟨hgood, htarget⟩ := not_mem_targetBad_iff.1 hD
  refine le_trans (Finset.card_le_card fun value hvalue ↦ ?_)
    (((card_bad_le_of_tails (P := fun databases ↦ ∃ blocks output, target blocks = some output ∧
        TailReaches π databases truncate blocks output)
      (fun _ hext hrateKey htails ⟨blocks, output, hblocks, hreach⟩ ↦
        ⟨blocks, output, hblocks, hreach.of_tails hext hrateKey htails⟩)
      (fun ⟨blocks, output, hblocks, hreach⟩ ↦ htarget blocks output hblocks hreach) _ _
      (fun _ ↦ extends_setCapacityKeyOut hfresh) (fun _ ↦ rfl)
      fun _ hvalue ↦ setCapacityKeyOut_tails hgood hfresh hvalue).trans
        (card_badCapacityKeyOutOutputValues_le hgood hπ rateMid hsizeIn hsizeOut)).trans
          (Nat.add_le_add_left hsizeRate _))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvalue).2⟩

open scoped Classical in
/-- The fresh-cell bound of `TargetBad`: the rates of `preimageRateBound`. -/
theorem freshCellBound_targetBad [DecidableEq Output] (hπ : GoodPermutation π bound)
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (size : ℕ) :
    FreshCellBound (TargetBad π truncate target) size
      (preimageRateBound Rate Capacity size bound fiberBound) where
  capacityKeyIn databases hD hsizeIn hsizeOut _ block hfresh := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_targetBad_setCapacityKeyIn_le hπ hD hsizeIn.le hsizeOut.le hfresh
  capacityKeyOut databases hD hsizeIn hsizeOut hsizeRate rateMid hfresh := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_targetBad_setCapacityKeyOut_le hπ hD hsizeRate.le hsizeIn.le hsizeOut.le
      hfresh
  rateKey databases hD _ _ _ capacity hfresh := by
    refine le_trans ?_ (le_max_left _ _)
    gcongr
    exact_mod_cast card_targetBad_setRateKey_le hfiber hD hfresh

end Target

end leanSphincs.Quantum

end
