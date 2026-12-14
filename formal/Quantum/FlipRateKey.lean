module

public import Quantum.FlipSources

@[expose] public section

/-!
# The `rateKey` cells of a path flip nothing

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the count `κ` of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). Programming the `rateKey` cell of round `r` of a pool
input's path, after the earlier cells of the path, never flips the event of `TargetBad` of the
per-tail target unless the coins have an intermediate ideal hit (`IntermediateHit`): the cell's
capacity is reached by the honest tail of the first `r + 1` blocks, which in good databases is
the only head-tail there, so the new output is the honest one, whose target is none on a whole
ideal tail and the coins' target at the head otherwise.

* `isTail_idealTailFrom`: databases holding the capacity cells of an absorption's ideal ports
  have its ideal tail.
* `target_eq_of_setRateKey_mem_targetBad`: a fresh `rateKey` cell at a capacity with a head-tail
  flips `TargetBad` only at that tail's target.

**Status.** No security theorem is proved here.
-/

open Matrix Finset
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## A fresh `rateKey` cell -/

section rateKey

variable {Rate Capacity Output : Type} [AddCommGroup Rate] [AddCommGroup Capacity]
  [DecidableEq Rate] [DecidableEq Capacity] {π : Equiv.Perm (Rate × Capacity)}
  {truncate : Rate → Output} {target : List Rate → Option Output}
  {databases : SpongeDatabases Rate Capacity}

/-- **A fresh `rateKey` cell flips `TargetBad` only at the target of the head-tail of its
capacity**, which the new output then is. -/
theorem target_eq_of_setRateKey_mem_targetBad (hD : databases ∉ TargetBad π truncate target)
    {capacity : Capacity} (hfresh : databases.rateKey capacity = none) {blocks₀ : List Rate}
    {rateMid₀ : Rate} (hhead : IsHeadTail π databases blocks₀ capacity rateMid₀) {value : Rate}
    (hflip : databases.setRateKey capacity value ∈ TargetBad π truncate target) :
    target blocks₀ = some (truncate (rateMid₀ + value)) := by
  obtain ⟨hgood, htarget⟩ := not_mem_targetBad_iff.1 hD
  rcases hflip with h | ⟨blocks, output, hblocks, hreach⟩
  · exact absurd ((goodDatabases_rateKey_iff _).2 hgood) h
  rcases (tailReaches_setRateKey_iff hfresh).1 hreach with hreach | ⟨rateMid, hhead', he⟩
  · exact absurd hreach (htarget blocks output hblocks)
  obtain ⟨rfl, rfl⟩ := hgood.isHeadTail_unique hhead' hhead
  rw [hblocks, he]

end rateKey

/-! ## The ideal tails held by databases -/

section tails

variable (π : Equiv.Perm SpongeState) (coins : Coins) (y : HashInput)
  (databases : SpongeDatabases RateBits CapacityBits)

/-- The databases hold the cell of a `capacityKeyIn` or `capacityKeyOut` port at its value. -/
def HoldsCapacityPort : ProgramPort RateBits CapacityBits → Prop
  | .programCapacityKeyIn block value => databases.capacityKeyIn block = some value
  | .programCapacityKeyOut rateMid value => databases.capacityKeyOut rateMid = some value
  | .programRateKey _ _ => True

theorem idealState_snd_of_lt {round : ℕ} (h : round < maxRounds) :
    (idealState coins y round).2 = coins ⟨.capacityKeyOut, coinIndexOf y round h⟩ := by
  simp only [idealState, dite_eq_left h, idealStateAfter]

/-- The ideal tail of a concatenation. -/
theorem idealTailFrom_append :
    ∀ (pre post : List RateBits) (state : SpongeState) (round : ℕ),
      idealTailFrom coins y state round (pre ++ post) =
        idealTailFrom coins y state round pre ++
          idealTailFrom coins y (idealEnd coins y state round pre) (round + pre.length) post
  | [], post, state, round => by simp [idealTailFrom, idealEnd]
  | block :: pre, post, state, round => by
    simp only [List.cons_append, idealTailFrom, idealEnd, List.length_cons]
    rw [idealTailFrom_append pre post, show round + 1 + pre.length = round + (pre.length + 1) by
      omega]

/-- The ideal records of a concatenation, within the rounds. -/
theorem idealAbsorb_append :
    ∀ (pre post : List RateBits) (state : SpongeState) (round : ℕ),
      round + pre.length ≤ maxRounds →
      idealAbsorb π coins y state round (pre ++ post) =
        idealAbsorb π coins y state round pre ++
          idealAbsorb π coins y (idealEnd coins y state round pre) (round + pre.length) post
  | [], post, state, round, _ => by simp [idealAbsorb, idealEnd]
  | block :: pre, post, state, round, hle => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [List.cons_append, idealAbsorb, dite_eq_left hround, idealAbsorb, dite_eq_left hround,
      idealAbsorb_append pre post _ (round + 1) (by rw [List.length_cons] at hle; omega),
      List.append_assoc, idealEnd, ← idealState_eq_idealStateAfter coins y hround,
      List.length_cons, show round + 1 + pre.length = round + (pre.length + 1) by omega]

/-- The ideal records of an absorption within the rounds are three per round. -/
theorem length_idealAbsorb :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ),
      round + blocks.length ≤ maxRounds →
      (idealAbsorb π coins y state round blocks).length = 3 * blocks.length
  | [], _, _, _ => rfl
  | block :: rest, state, round, hle => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround, List.length_append,
      length_idealAbsorb rest _ (round + 1) (by rw [List.length_cons] at hle; omega)]
    simp only [idealRound, List.length_cons, List.length_nil]
    omega

/-- **Databases holding the capacity cells of an absorption's ideal ports have its ideal tail**,
from a tail of the starting capacity. -/
theorem isTail_idealTailFrom :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ) (blocks₀ : List RateBits),
      round + blocks.length ≤ maxRounds → IsTail π databases blocks₀ state.2 →
      (∀ port ∈ (idealAbsorb π coins y state round blocks).map recordPort,
        HoldsCapacityPort databases port) →
      IsTail π databases (blocks₀ ++ idealTailFrom coins y state round blocks)
        (idealEnd coins y state round blocks).2
  | [], state, round, blocks₀, _, htail, _ => by simpa [idealTailFrom, idealEnd] using htail
  | block :: rest, state, round, blocks₀, hle, htail, hholds => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround, List.map_append] at hholds
    have hin := hholds (.programCapacityKeyIn (state.1 + block)
      (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ + -state.2))
      (List.mem_append_left _ (by simp [idealRound, recordPort]))
    have hout := hholds (.programCapacityKeyOut
      (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ +
        -state.2))).1
      (coins ⟨.capacityKeyOut, coinIndexOf y round hround⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ +
          -state.2))).2))
      (List.mem_append_left _ (by simp [idealRound, recordPort]))
    have hstep := IsTail.snoc (rateMid := (π (state.1 + block, state.2 +
        (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ + -state.2))).1)
      (capacityMid := (π (state.1 + block, state.2 +
        (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ + -state.2))).2) htail hin rfl hout
    have hcap : (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ +
        -state.2))).2 + (coins ⟨.capacityKeyOut, coinIndexOf y round hround⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, coinIndexOf y round hround⟩ +
          -state.2))).2) = (idealState coins y round).2 := by
      rw [idealState_snd_of_lt coins y hround]
      abel
    rw [hcap] at hstep
    have h := isTail_idealTailFrom rest (idealState coins y round) (round + 1)
      (blocks₀ ++ [state.1 + block]) (by rw [List.length_cons] at hle; omega) hstep
      fun port hport ↦ hholds port (List.mem_append_right _ (by
        rwa [← idealState_eq_idealStateAfter coins y hround]))
    simpa [idealTailFrom, idealEnd, List.append_assoc] using h

end tails

/-! ## The moves of a path -/

section moves

theorem portMoves_cell_of_notMem :
    ∀ (ports : List (ProgramPort RateBits CapacityBits))
      (s : HardwiredRegister RateBits CapacityBits Unit) (cell : SpongeCell RateBits CapacityBits),
      cell ∉ ports.map ProgramPort.cell → (portMoves ports s).2.1.cell cell = s.2.1.cell cell
  | [], _, _, _ => rfl
  | port :: rest, s, cell, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [portMoves, portMoves_cell_of_notMem rest _ cell h.2]
    exact SpongeDatabaseRegister.cell_setCell_of_ne _ h.1 _

/-- **After the moves of ports with distinct cells, every port's cell holds its value.** -/
theorem portMoves_cell_of_mem :
    ∀ (ports : List (ProgramPort RateBits CapacityBits))
      (s : HardwiredRegister RateBits CapacityBits Unit),
      (ports.map ProgramPort.cell).Nodup →
      ∀ port ∈ ports, (portMoves ports s).2.1.cell port.cell = some port.value
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | q :: rest, s, hnd, port, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [portMoves]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [portMoves_cell_of_notMem rest _ _ hnd.1]
      exact SpongeDatabaseRegister.cell_setCell_self _ _ _
    · exact portMoves_cell_of_mem rest _ hnd.2 port hp

/-- The union view, a `rateKey` cell cleared, holds the capacity ports whose cells the hardwired
cells hold at their values. -/
theorem holdsCapacityPort_union (s : HardwiredRegister RateBits CapacityBits Unit)
    (capacity : CapacityBits) (port : ProgramPort RateBits CapacityBits)
    (h : s.2.1.cell port.cell = some port.value) :
    HoldsCapacityPort (((hardwiredView s.2.1 s.1).setCell (.rateKey capacity) none)
      |>.toSpongeDatabases) port := by
  cases port with
  | programCapacityKeyIn block value =>
    show ((hardwiredView s.2.1 s.1).setCell (.rateKey capacity) none).cell
      (.capacityKeyIn block) = some value
    rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (by simp), hardwiredView_cell]
    have h' : s.2.1.cell (.capacityKeyIn block) = some value := h
    rw [h', Option.some_or]
  | programCapacityKeyOut rateMid value =>
    show ((hardwiredView s.2.1 s.1).setCell (.rateKey capacity) none).cell
      (.capacityKeyOut rateMid) = some value
    rw [SpongeDatabaseRegister.cell_setCell_of_ne _ (by simp), hardwiredView_cell]
    have h' : s.2.1.cell (.capacityKeyOut rateMid) = some value := h
    rw [h', Option.some_or]
  | programRateKey _ _ => trivial

end moves

/-! ## No flip at the `rateKey` cells -/

theorem rateKey_setCell_none (register : SpongeDatabaseRegister RateBits CapacityBits)
    (capacity : CapacityBits) :
    (register.setCell (.rateKey capacity) none).toSpongeDatabases.rateKey capacity = none := by
  simp [SpongeDatabaseRegister.setCell, SpongeDatabaseRegister.toSpongeDatabases]

theorem toSpongeDatabases_setCell_rateKey (register : SpongeDatabaseRegister RateBits CapacityBits)
    (capacity : CapacityBits) (value : RateBits) :
    (register.setCell (.rateKey capacity) (some value)).toSpongeDatabases =
      register.toSpongeDatabases.setRateKey capacity value := by
  simp only [SpongeDatabaseRegister.setCell, SpongeDatabaseRegister.toSpongeDatabases,
    SpongeDatabases.setRateKey]

section noFlip

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (y : HashInput)

theorem length_idealAbsorb_le_three_mul :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ),
      (idealAbsorb π coins y state round blocks).length ≤ 3 * blocks.length
  | [], _, _ => by simp [idealAbsorb]
  | block :: rest, state, round => by
    unfold idealAbsorb
    split_ifs with h
    · have := length_idealAbsorb_le_three_mul rest
        (idealStateAfter coins (coinIndexOf y round h)) (round + 1)
      simp only [List.length_append, idealRound, List.length_cons, List.length_nil] at this ⊢
      omega
    · simp

/-- **The ports of a path up to the capacity cells of a round**: the ports of the rounds before,
then the `capacityKeyIn` and `capacityKeyOut` ports of the round; the next port is the round's
`rateKey` port. -/
theorem idealPorts_split {r : ℕ} (hr : r < maxRounds) (hlen : r < (blocks padFirst y).length) :
    let pre := (blocks padFirst y).take r
    let block := (blocks padFirst y)[r]
    let st := idealEnd coins y 0 0 pre
    let kin := coins ⟨.capacityKeyIn, coinIndexOf y r hr⟩ + -st.2
    let mid := π (st.1 + block, st.2 + kin)
    (idealPorts π coins y).take (3 * r + 2) =
        (idealAbsorb π coins y 0 0 pre).map recordPort ++
          [.programCapacityKeyIn (st.1 + block) kin,
            .programCapacityKeyOut mid.1 (coins ⟨.capacityKeyOut, coinIndexOf y r hr⟩ + -mid.2)] ∧
      (idealPorts π coins y)[3 * r + 2]? =
        some (.programRateKey (mid.2 + (coins ⟨.capacityKeyOut, coinIndexOf y r hr⟩ + -mid.2))
          (coins ⟨.rateKey, coinIndexOf y r hr⟩ + -mid.1)) := by
  intro pre block st kin mid
  have hsplit : blocks padFirst y = pre ++ block :: (blocks padFirst y).drop (r + 1) := by
    rw [← List.drop_eq_getElem_cons hlen]
    exact (List.take_append_drop r _).symm
  generalize (blocks padFirst y).drop (r + 1) = post at hsplit
  have hprelen : pre.length = r := List.length_take_of_le hlen.le
  have hA : (idealAbsorb π coins y 0 0 pre).length = 3 * r := by
    rw [length_idealAbsorb π coins y pre 0 0 (by omega), hprelen]
  have hports : idealPorts π coins y = (idealAbsorb π coins y 0 0 pre).map recordPort ++
      ((idealRound π coins (coinIndexOf y r hr) st block).map recordPort ++
        (idealAbsorb π coins y (idealStateAfter coins (coinIndexOf y r hr)) (r + 1)
          post).map recordPort) := by
    rw [idealPorts_eq_map_idealAbsorb, hsplit, idealAbsorb_append π coins y pre _ 0 0 (by omega),
      Nat.zero_add, hprelen, idealAbsorb, dite_eq_left hr, List.map_append, List.map_append]
  rw [hports]
  constructor
  · rw [List.take_append, List.take_of_length_le (by simp only [List.length_map]; omega),
      List.length_map, hA, show 3 * r + 2 - 3 * r = 2 by omega]
    simp [idealRound, recordPort, kin, mid, st]
  · rw [List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map, hA,
      show 3 * r + 2 - 3 * r = 2 by omega]
    simp [idealRound, recordPort, kin, mid, st]

/-- **The `rateKey` cells of a pool input's path flip nothing**, at coins without an intermediate
ideal hit and with an ideal history of distinct cells: a state reached along the path's earlier
cells is in no flip set of the round's `rateKey` port, for flip sets inside those of the event of
`TargetBad` of the coins' per-tail target. -/
theorem notMem_pathSet_rateKey (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    (hin : y ∈ honestPool (coinSeeded seed coins)) (hint : ¬ IntermediateHit π seed coins)
    (H : ℕ)
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (hX : ∀ port, X port ⊆
      programFlipSet (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) H) port)
    (r : ℕ) (s : HardwiredRegister RateBits CapacityBits Unit) :
    s ∉ pathSet X (idealPorts π coins y) (3 * r + 2) := by
  intro hs
  obtain ⟨port, hport, hmem⟩ := (mem_pathSet_iff X _ _ s).1 hs
  have hidx : 3 * r + 2 < (idealPorts π coins y).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hport
    exact absurd hport (by simp)
  have hr : r < maxRounds := by
    have := length_idealPorts_le π coins y
    omega
  have hlen : r < (blocks padFirst y).length := by
    have h1 := length_idealAbsorb_le_three_mul π coins y (blocks padFirst y) 0 0
    have h2 : (idealPorts π coins y).length =
        (idealAbsorb π coins y 0 0 (blocks padFirst y)).length := by
      rw [idealPorts_eq_map_idealAbsorb, List.length_map]
    omega
  obtain ⟨htake, hget⟩ := idealPorts_split π coins y hr hlen
  set pre := (blocks padFirst y).take r with hpre
  set block := (blocks padFirst y)[r] with hblock
  set st := idealEnd coins y 0 0 pre with hst
  set kin := coins ⟨.capacityKeyIn, coinIndexOf y r hr⟩ + -st.2 with hkin
  set mid := π (st.1 + block, st.2 + kin) with hmid
  set cap := mid.2 + (coins ⟨.capacityKeyOut, coinIndexOf y r hr⟩ + -mid.2) with hcap
  rw [hget, Option.some_inj] at hport
  subst hport
  set s' := portMoves ((idealPorts π coins y).take (3 * r + 2)) s with hs'
  obtain ⟨-, hV, hbad⟩ := mem_programFlipSet_unionTargetEvent (hs := hX _ hmem)
  set V := (hardwiredView s'.2.1 s'.1).setCell (.rateKey cap) none with hVdef
  -- the hardwired cells after the moves hold every earlier port of the path
  have hnd : (((idealPorts π coins y).take (3 * r + 2)).map ProgramPort.cell).Nodup := by
    rw [List.map_take]
    exact (nodup_cells_idealPorts π seed coins hnodup hin).sublist (List.take_sublist _ _)
  have hholds : ∀ q ∈ (idealPorts π coins y).take (3 * r + 2),
      HoldsCapacityPort V.toSpongeDatabases q := fun q hq ↦
    holdsCapacityPort_union s' cap q (portMoves_cell_of_mem _ s hnd q hq)
  rw [htake] at hholds
  -- the honest head-tail of the first `r + 1` blocks reaches the cell's capacity
  have htail := isTail_idealTailFrom π coins y V.toSpongeDatabases pre 0 0 [] (by
    rw [Nat.zero_add, hpre, List.length_take_of_le hlen.le]; exact hr.le) IsTail.nil
    fun q hq ↦ hholds q (List.mem_append_left _ hq)
  have hkeyIn := hholds (.programCapacityKeyIn (st.1 + block) kin) (by simp)
  have hkeyOut := hholds (.programCapacityKeyOut mid.1
    (coins ⟨.capacityKeyOut, coinIndexOf y r hr⟩ + -mid.2)) (by simp)
  have hhead : IsHeadTail π V.toSpongeDatabases (idealTailFrom coins y 0 0 (pre ++ [block])) cap
      mid.1 := by
    refine ⟨idealTailFrom coins y 0 0 pre, st.2, st.1 + block, kin, mid.2,
      coins ⟨.capacityKeyOut, coinIndexOf y r hr⟩ + -mid.2, ?_, by simpa using htail, hkeyIn, rfl,
      hkeyOut, rfl⟩
    rw [idealTailFrom_append]
    rfl
  have hfresh : V.toSpongeDatabases.rateKey cap = none := rateKey_setCell_none _ cap
  have hbad' : (V.setCell (.rateKey cap)
      (some (coins ⟨.rateKey, coinIndexOf y r hr⟩ + -mid.1))).toSpongeDatabases ∈
        TargetBad π rateDigest (coinTailTarget π seed coins) := hbad
  have hV' : V.toSpongeDatabases ∉ TargetBad π rateDigest (coinTailTarget π seed coins) := hV
  rw [toSpongeDatabases_setCell_rateKey] at hbad'
  have htarget := target_eq_of_setRateKey_mem_targetBad hV' hfresh hhead hbad'
  have hrate : mid.1 + (coins ⟨.rateKey, coinIndexOf y r hr⟩ + -mid.1) =
      (idealState coins y r).1 := by
    rw [idealState_fst_of_lt coins y hr]
    abel
  rw [hrate] at htarget
  -- the target of the honest prefix: none on a whole ideal tail, an intermediate hit otherwise
  have hin0 : y ∈ honestPool (coinSeeded 0 coins) := by
    rwa [honestPool_coinSeeded_seed coins 0 seed]
  unfold coinTailTarget addressTarget at htarget
  split_ifs at htarget with hexempt
  rcases Nat.lt_or_ge (r + 1) (blocks padFirst y).length with hlt | hge
  · obtain ⟨rest, hrest⟩ := blocks_eq_headBlock_cons y
    have h0 := getD_blocks_zero padFirst y
    rw [hrest, List.getD_cons_zero] at h0
    have hpb : pre ++ [block] = headBlock y :: (rest.take r) := by
      rw [hpre, hblock, List.take_append_getElem hlen]
      simp only [hrest, List.take_succ_cons]
    rw [hpb, idealTailFrom, List.head?_cons, Option.bind_some] at htarget
    have hzero : (0 : SpongeState).1 + headBlock y = blockBits (firstBlock padFirst y) := by
      rw [← h0]
      exact zero_add _
    rw [hzero] at htarget
    exact hint ⟨y, hin0, r, hlt, htarget⟩
  · have hpb : pre ++ [block] = blocks padFirst y := by
      rw [hpre, hblock, List.take_append_getElem hlen]
      exact List.take_of_length_le (by omega)
    rw [hpb] at hexempt
    exact hexempt ⟨y, hin0, rfl⟩

end noFlip

end leanSphincs.Quantum

end
