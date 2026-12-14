module

public import Quantum.FlipCount
public import Quantum.HeadSourceBound
public import Quantum.SqueezeCells
public import Quantum.CellCollisions

@[expose] public section

/-!
# The capacity coins of a path as the sources of its flips

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the count `κ` of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). The ideal ports of a pool input change with the
capacity coins of a round `r` only from that round on: changing the `capacityKeyIn` coin of the
round keeps the ports before its `capacityKeyIn` port and shifts that port's value by the change;
changing the `capacityKeyOut` coin keeps the ports before its `capacityKeyOut` port and shifts that
port's value.

* `idealAbsorb_setKeyIn_shape`, `idealAbsorb_setKeyOut_shape`.

**Status.** No security theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

section shape

variable (π : Equiv.Perm SpongeState) (coins : Coins) (y : HashInput)

theorem setKeyOut_capacityKeyIn (s : CoinSlot) (v : CapacityBits) (index : CoinSlot) :
    setKeyOut coins s v ⟨.capacityKeyIn, index⟩ = coins ⟨.capacityKeyIn, index⟩ :=
  Function.update_of_ne (by simp) _ _

/-- The coin slots of two rounds of an input differ. -/
theorem coinIndexOf_ne {a b : ℕ} (hab : a ≠ b) (ha : a < maxRounds) (hb : b < maxRounds) :
    coinIndexOf y a ha ≠ coinIndexOf y b hb := by
  intro h
  exact hab (congrArg (fun s : CoinSlot ↦ s.2.1.val) h)

/-- A round at another slot ignores a changed `capacityKeyOut` coin. -/
theorem idealRound_setKeyOut {s index : CoinSlot} (h : index ≠ s) (v : CapacityBits)
    (state : SpongeState) (block : RateBits) :
    idealRound π (setKeyOut coins s v) index state block = idealRound π coins index state block := by
  unfold idealRound
  rw [setKeyOut_capacityKeyIn, setKeyOut_capacityKeyOut_of_ne coins s v h, setKeyOut_rateKey]

theorem idealStateAfter_setKeyOut {s index : CoinSlot} (h : index ≠ s) (v : CapacityBits) :
    idealStateAfter (setKeyOut coins s v) index = idealStateAfter coins index := by
  simp only [idealStateAfter, setKeyOut_rateKey, setKeyOut_capacityKeyOut_of_ne coins s v h]

/-- **Changing the `capacityKeyIn` coin of a round** of an absorption keeps the ports before
that round's `capacityKeyIn` port and shifts that port's value by the coin. -/
theorem idealAbsorb_setKeyIn_shape (r : ℕ) (hr : r < maxRounds) :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ), round ≤ r →
      r < round + blocks.length →
      ∃ (cell : RateBits) (shift : CapacityBits), ∀ v : CapacityBits,
        ((idealAbsorb π (setKeyIn coins (coinIndexOf y r hr) v) y state round blocks).map
            recordPort).take (3 * (r - round)) =
          ((idealAbsorb π coins y state round blocks).map recordPort).take (3 * (r - round)) ∧
        ((idealAbsorb π (setKeyIn coins (coinIndexOf y r hr) v) y state round blocks).map
            recordPort)[3 * (r - round)]? = some (.programCapacityKeyIn cell (v + shift))
  | [], _, _, hle, hlt => absurd hlt (by simp only [List.length_nil, Nat.add_zero]; omega)
  | block :: rest, state, round, hle, hlt => by
    have hround : round < maxRounds := lt_of_le_of_lt hle hr
    by_cases hrr : round = r
    · subst hrr
      refine ⟨state.1 + block, -state.2, fun v ↦ ⟨by simp, ?_⟩⟩
      rw [idealAbsorb, dite_eq_left hround]
      simp [idealRound, recordPort, setKeyIn_capacityKeyIn_self]
    · have hne : coinIndexOf y round hround ≠ coinIndexOf y r hr :=
        coinIndexOf_ne y hrr hround hr
      obtain ⟨cell, shift, h⟩ := idealAbsorb_setKeyIn_shape r hr rest
        (idealStateAfter coins (coinIndexOf y round hround)) (round + 1) (by omega)
        (by rw [List.length_cons] at hlt; omega)
      refine ⟨cell, shift, fun v ↦ ?_⟩
      obtain ⟨h₁, h₂⟩ := h v
      have h3 : 3 * (r - round) = (idealRound π coins (coinIndexOf y round hround) state
          block).length + 3 * (r - (round + 1)) := by
        simp only [idealRound, List.length_cons, List.length_nil]
        omega
      rw [idealAbsorb, dite_eq_left hround, idealAbsorb, dite_eq_left hround,
        idealRound_setKeyIn π coins _ v hne, idealStateAfter_setKeyIn, List.map_append,
        List.map_append, h3, ← List.length_map (f := recordPort), List.take_length_add_append,
        List.take_length_add_append, h₁, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      exact ⟨rfl, h₂⟩

/-- **Changing the `capacityKeyOut` coin of a round** of an absorption keeps the ports before
that round's `capacityKeyOut` port and shifts that port's value by the coin. -/
theorem idealAbsorb_setKeyOut_shape (r : ℕ) (hr : r < maxRounds) :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ), round ≤ r →
      r < round + blocks.length →
      ∃ (cell : RateBits) (shift : CapacityBits), ∀ v : CapacityBits,
        ((idealAbsorb π (setKeyOut coins (coinIndexOf y r hr) v) y state round blocks).map
            recordPort).take (3 * (r - round) + 1) =
          ((idealAbsorb π coins y state round blocks).map recordPort).take
            (3 * (r - round) + 1) ∧
        ((idealAbsorb π (setKeyOut coins (coinIndexOf y r hr) v) y state round blocks).map
            recordPort)[3 * (r - round) + 1]? = some (.programCapacityKeyOut cell (v + shift))
  | [], _, _, hle, hlt => absurd hlt (by simp only [List.length_nil, Nat.add_zero]; omega)
  | block :: rest, state, round, hle, hlt => by
    have hround : round < maxRounds := lt_of_le_of_lt hle hr
    by_cases hrr : round = r
    · subst hrr
      refine ⟨(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, coinIndexOf y round hr⟩ +
          -state.2))).1, -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn,
          coinIndexOf y round hr⟩ + -state.2))).2, fun v ↦ ⟨?_, ?_⟩⟩
      · rw [idealAbsorb, dite_eq_left hround, idealAbsorb, dite_eq_left hround]
        simp [idealRound, setKeyOut_capacityKeyIn]
      · rw [idealAbsorb, dite_eq_left hround]
        simp [idealRound, recordPort, setKeyOut_capacityKeyIn, setKeyOut_capacityKeyOut_self]
    · have hne : coinIndexOf y round hround ≠ coinIndexOf y r hr :=
        coinIndexOf_ne y hrr hround hr
      obtain ⟨cell, shift, h⟩ := idealAbsorb_setKeyOut_shape r hr rest
        (idealStateAfter coins (coinIndexOf y round hround)) (round + 1) (by omega)
        (by rw [List.length_cons] at hlt; omega)
      refine ⟨cell, shift, fun v ↦ ?_⟩
      obtain ⟨h₁, h₂⟩ := h v
      have h3 : 3 * (r - round) + 1 = (idealRound π coins (coinIndexOf y round hround) state
          block).length + (3 * (r - (round + 1)) + 1) := by
        simp only [idealRound, List.length_cons, List.length_nil]
        omega
      rw [idealAbsorb, dite_eq_left hround, idealAbsorb, dite_eq_left hround,
        idealRound_setKeyOut π coins hne v, idealStateAfter_setKeyOut coins hne, List.map_append,
        List.map_append, h3, ← List.length_map (f := recordPort), List.take_length_add_append,
        List.take_length_add_append, h₁, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      exact ⟨rfl, h₂⟩

end shape

/-! ## The rate coins determine the targets -/

section rates

variable {coins coins' : Coins}

/-- Two coin assignments with the same rate coins. -/
def RateAgree (coins coins' : Coins) : Prop :=
  ∀ index, coins' ⟨.rateKey, index⟩ = coins ⟨.rateKey, index⟩

theorem rateAgree_setKeyIn (coins : Coins) (s : CoinSlot) (v : CapacityBits) :
    RateAgree coins (setKeyIn coins s v) :=
  fun index ↦ setKeyIn_rateKey coins s v index

theorem rateAgree_setKeyOut (coins : Coins) (s : CoinSlot) (v : CapacityBits) :
    RateAgree coins (setKeyOut coins s v) :=
  fun index ↦ setKeyOut_rateKey coins s v index

theorem idealState_fst_of_rateAgree (h : RateAgree coins coins') (input : HashInput)
    (round : ℕ) : (idealState coins' input round).1 = (idealState coins input round).1 := by
  by_cases hmax : round < maxRounds
  · rw [idealState_fst_of_lt coins' _ hmax, idealState_fst_of_lt coins _ hmax, h]
  · rw [idealState_fst_of_le coins' _ (Nat.not_lt.mp hmax),
      idealState_fst_of_le coins _ (Nat.not_lt.mp hmax)]

theorem coinHashes_of_rateAgree (h : RateAgree coins coins') :
    coinHashes coins' = coinHashes coins :=
  funext fun t ↦ coinHashes_eq_of_rateKey_agree coins coins' t fun _ _ _ ↦ h _

theorem coinSeeded_of_rateAgree (h : RateAgree coins coins') (seed : MasterSeed) :
    coinSeeded seed coins' = coinSeeded seed coins := by
  simp only [coinSeeded, coinHashes_of_rateAgree h]

theorem coinShakeTable_of_rateAgree (h : RateAgree coins coins') :
    coinShakeTable coins' = coinShakeTable coins := by
  unfold coinShakeTable
  congr 1
  funext input
  simp only [squeezeStates]
  congr 1
  funext bit
  split_ifs
  · rw [getD_idealStates, getD_idealStates]
    split_ifs
    · rw [idealState_fst_of_rateAgree h]
    · rfl
  · rfl

theorem idealTailFrom_of_rateAgree (h : RateAgree coins coins') (input : HashInput) :
    ∀ (blocks : List RateBits) (state state' : SpongeState) (round : ℕ), state'.1 = state.1 →
      idealTailFrom coins' input state' round blocks = idealTailFrom coins input state round blocks
  | [], _, _, _, _ => rfl
  | block :: rest, state, state', round, hs => by
    simp only [idealTailFrom, hs]
    exact congrArg _ (idealTailFrom_of_rateAgree h input rest _ _ (round + 1)
      (idealState_fst_of_rateAgree h input round))

theorem honestTails_of_rateAgree (h : RateAgree coins coins') :
    honestTails coins' = honestTails coins := by
  unfold honestTails idealTail
  simp only [coinSeeded_of_rateAgree h,
    idealTailFrom_of_rateAgree h _ _ 0 0 0 rfl]

/-- **The per-tail target of the coins depends on their rate coins only.** -/
theorem coinTailTarget_of_rateAgree (h : RateAgree coins coins') (π : Equiv.Perm SpongeState)
    (seed : MasterSeed) : coinTailTarget π seed coins' = coinTailTarget π seed coins := by
  unfold coinTailTarget coinPoolTable
  simp only [coinData_publicKey, coinSeeded_of_rateAgree h, honestTails_of_rateAgree h]
  rw [coinShakeTable_of_rateAgree h]

end rates

/-! ## The flip sets of a path at a changed coin -/

section path

/-- The state after the program moves of a list of ports. -/
def portMoves : List (ProgramPort RateBits CapacityBits) →
    HardwiredRegister RateBits CapacityBits Unit → HardwiredRegister RateBits CapacityBits Unit
  | [], s => s
  | port :: rest, s => portMoves rest (hardwiredProgramMove port.cell port.value s)

/-- **A pulled-back set of a path**: the states whose moves along the ports before the `i`-th
reach that port's set. -/
theorem mem_pathSet_iff (X : ProgramPort RateBits CapacityBits →
    Set (HardwiredRegister RateBits CapacityBits Unit)) :
    ∀ (path : List (ProgramPort RateBits CapacityBits)) (i : ℕ)
      (s : HardwiredRegister RateBits CapacityBits Unit),
      s ∈ pathSet X path i ↔ ∃ port, path[i]? = some port ∧ portMoves (path.take i) s ∈ X port
  | [], i, s => by simp [pathSet]
  | port :: rest, 0, s => by simp [pathSet, portMoves]
  | port :: rest, i + 1, s => by
    simp only [pathSet, Set.mem_ofPred_eq, List.getElem?_cons_succ, List.take_succ_cons,
      portMoves]
    exact mem_pathSet_iff X rest i _

variable (π : Equiv.Perm SpongeState) (coins : Coins) (y : HashInput)
  (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))

theorem idealPorts_eq_map_idealAbsorb (coins : Coins) :
    idealPorts π coins y = (idealAbsorb π coins y 0 0 (blocks padFirst y)).map recordPort :=
  rfl

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **The values of the `capacityKeyIn` coin of a round putting a state into the pulled-back flip
set of the round's `capacityKeyIn` port** are at most the values of a `capacityKeyIn` cell
putting some state into its flip set. -/
theorem card_pathSet_setKeyIn_le (K : ℕ)
    (hK : ∀ (cell : RateBits) (s' : HardwiredRegister RateBits CapacityBits Unit),
      (univ.filter fun w : CapacityBits ↦ s' ∈ X (.programCapacityKeyIn cell w)).card ≤ K)
    (r : ℕ) (hr : r < maxRounds) (hlen : r < (blocks padFirst y).length)
    (s : HardwiredRegister RateBits CapacityBits Unit) :
    (univ.filter fun v : CapacityBits ↦
      s ∈ pathSet X (idealPorts π (setKeyIn coins (coinIndexOf y r hr) v) y) (3 * r)).card ≤
      K := by
  obtain ⟨cell, shift, hshape⟩ := idealAbsorb_setKeyIn_shape π coins y r hr (blocks padFirst y)
    0 0 (Nat.zero_le _) (by omega)
  simp only [Nat.sub_zero] at hshape
  refine (Finset.card_le_card_of_injOn (fun v ↦ v + shift) (fun v hv ↦ ?_)
    (fun v _ v' _ h ↦ add_right_cancel h)).trans
      (hK cell (portMoves ((idealPorts π coins y).take (3 * r)) s))
  have htake := (hshape v).1
  have hget := (hshape v).2
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
  have hmem := (mem_pathSet_iff X (idealPorts π (setKeyIn coins (coinIndexOf y r hr) v) y)
    (3 * r) s).1 hv
  rw [idealPorts_eq_map_idealAbsorb, hget, htake] at hmem
  simp only [Option.some_inj, exists_eq_left'] at hmem
  rw [← idealPorts_eq_map_idealAbsorb] at hmem
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact hmem

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **The values of the `capacityKeyOut` coin of a round putting a state into the pulled-back
flip set of the round's `capacityKeyOut` port** are at most the values of a `capacityKeyOut` cell
putting some state into its flip set. -/
theorem card_pathSet_setKeyOut_le (K : ℕ)
    (hK : ∀ (cell : RateBits) (s' : HardwiredRegister RateBits CapacityBits Unit),
      (univ.filter fun w : CapacityBits ↦ s' ∈ X (.programCapacityKeyOut cell w)).card ≤ K)
    (r : ℕ) (hr : r < maxRounds) (hlen : r < (blocks padFirst y).length)
    (s : HardwiredRegister RateBits CapacityBits Unit) :
    (univ.filter fun v : CapacityBits ↦
      s ∈ pathSet X (idealPorts π (setKeyOut coins (coinIndexOf y r hr) v) y)
        (3 * r + 1)).card ≤ K := by
  obtain ⟨cell, shift, hshape⟩ := idealAbsorb_setKeyOut_shape π coins y r hr (blocks padFirst y)
    0 0 (Nat.zero_le _) (by omega)
  simp only [Nat.sub_zero] at hshape
  refine (Finset.card_le_card_of_injOn (fun v ↦ v + shift) (fun v hv ↦ ?_)
    (fun v _ v' _ h ↦ add_right_cancel h)).trans
      (hK cell (portMoves ((idealPorts π coins y).take (3 * r + 1)) s))
  have htake := (hshape v).1
  have hget := (hshape v).2
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
  have hmem := (mem_pathSet_iff X (idealPorts π (setKeyOut coins (coinIndexOf y r hr) v) y)
    (3 * r + 1) s).1 hv
  rw [idealPorts_eq_map_idealAbsorb, hget, htake] at hmem
  simp only [Option.some_inj, exists_eq_left'] at hmem
  rw [← idealPorts_eq_map_idealAbsorb] at hmem
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact hmem

end path

end leanSphincs.Quantum

end
