module

public import Quantum.IdealValues

@[expose] public section

/-!
# The union view answers the trace's pool inputs with the coin hash

Slice S4 of `quantum-security/qrpm-design.md` (§7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The classification of `win ∧ ¬H` is taken at `f`, the
coin table at the honest inputs and the final databases elsewhere; `f` agrees with what the
verifier saw at an honest input whose cells it read off the coin records. This file proves
that agreement at the final states of the ideal game:

* **the union view follows the ideal states** (`databaseAbsorbFrom_eq_idealStates`): if the
  databases determine an absorption and agree with the ports of its ideal records where they
  hold a value, every round reaches the ideal state, the rate coin and the capacity coin of its
  index;
* **the union view answers with the coin hash** (`unionKeccak_eq_coinHashes`): an input the
  databases determine, with at most `maxRounds` blocks, whose ideal ports the databases agree
  with, gets the coin hash;
* **at the final states of a win outside `H`** with ideal values and read states, under the
  non-head condition and with distinct cells in the ideal history, the union view of the
  verifier's read log answers every pool input of the verifier's trace with the coin hash
  (`unionKeccak_eq_coinHashes_of_mem_winValuedSet`).

**Status.** The classification of `win ∧ ¬H` at `f` and the bound on `winFreeMass` are later
parts. No security theorem is proved here.
-/

open Matrix Finset
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## The union view follows the ideal states -/

section absorb

variable (π : Equiv.Perm SpongeState) (coins : Coins) (log : HardwiredCells RateBits CapacityBits)
  (input : HashInput)

/-- The databases agree with the ports of some records where they hold a value. -/
def AgreesWithRecords (records : List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)) :
    Prop :=
  ∀ record ∈ records, ∀ value, log.cell (recordPort record).cell = some value →
    value = (recordPort record).value

/-- **A determined round at a log agreeing with its ideal records reaches the ideal state.** -/
theorem databaseStep_eq_idealStateAfter (index : CoinSlot) (state : SpongeState)
    (block : RateBits) (hagree : AgreesWithRecords log (idealRound π coins index state block))
    {state' : SpongeState} (h : databaseStep π log.toSpongeDatabases state block = some state') :
    state' = idealStateAfter coins index := by
  simp only [databaseStep, capacityKeyIn_toSpongeDatabases, capacityKeyOut_toSpongeDatabases,
    rateKey_toSpongeDatabases, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨keyIn, hIn, keyOut, hOut, keyRate, hRate, rfl⟩ := h
  have hkeyIn : keyIn = coins ⟨.capacityKeyIn, index⟩ + -state.2 :=
    hagree _ List.mem_cons_self keyIn hIn
  subst hkeyIn
  have hkeyOut : keyOut = coins ⟨.capacityKeyOut, index⟩ +
      -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 :=
    hagree _ (List.mem_cons_of_mem _ List.mem_cons_self) keyOut hOut
  subst hkeyOut
  have hkeyRate : keyRate = coins ⟨.rateKey, index⟩ +
      -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1 :=
    hagree _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) keyRate hRate
  subst hkeyRate
  simp only [idealStateAfter]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

/-- **A determined absorption at a log agreeing with its ideal records reaches the ideal
states**: the state reached is the last ideal state of its rounds. -/
theorem databaseAbsorbFrom_eq_idealStates :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ),
      round + blocks.length ≤ maxRounds →
      AgreesWithRecords log (idealAbsorb π coins input state round blocks) →
      ∀ {state' : SpongeState},
        databaseAbsorbFrom π log.toSpongeDatabases state blocks = some state' →
        state' = (idealStatesFrom coins input round blocks.length).getLastD state
  | [], state, round, _, _, state', h => by
    simp only [databaseAbsorbFrom, Option.some.injEq] at h
    rw [← h]
    rfl
  | block :: rest, state, round, hlen, hagree, state', h => by
    have hr : round < maxRounds := by
      rw [List.length_cons] at hlen
      omega
    rw [idealAbsorb] at hagree
    simp only [hr, ↓reduceDIte] at hagree
    rw [databaseAbsorbFrom, Option.bind_eq_some_iff] at h
    obtain ⟨state₁, hstep, hrest⟩ := h
    have hs₁ := databaseStep_eq_idealStateAfter π coins log _ state block
      (fun r hr' ↦ hagree r (List.mem_append_left _ hr')) hstep
    subst hs₁
    rw [List.length_cons, idealStatesFrom_succ, List.getLastD_cons]
    have hstate :
        idealState coins input round = idealStateAfter coins (coinIndexOf input round hr) := by
      simp only [idealState, hr, ↓reduceDIte]
    rw [hstate]
    exact databaseAbsorbFrom_eq_idealStates rest _ (round + 1)
      (by rw [List.length_cons] at hlen; omega)
      (fun r hr' ↦ hagree r (List.mem_append_right _ hr')) hrest

/-- **The union view answers with the coin hash** an input that the log determines, with at most
`maxRounds` blocks, whose ideal ports the log agrees with. -/
theorem unionKeccak_eq_coinHashes (hlen : (blocks padFirst input).length ≤ maxRounds)
    (hdet : Determines π log.toSpongeDatabases input)
    (hagree : ∀ port ∈ idealPorts π coins input, ∀ value, log.cell port.cell = some value →
      value = port.value) :
    (unionKeccak π log.toSpongeDatabases input).run =
      (coinHashes coins (.inl input) : Id HashOutput).run := by
  obtain ⟨rate, h⟩ := hdet
  rw [databaseOutput, Option.map_eq_some_iff] at h
  obtain ⟨state', habsorb, rfl⟩ := h
  have hstate := databaseAbsorbFrom_eq_idealStates π coins log input (blocks padFirst input) 0 0
    (by rw [Nat.zero_add]; exact hlen)
    (fun record hrecord ↦ hagree _ (List.mem_map_of_mem hrecord)) habsorb
  rw [databaseAbsorb] at habsorb
  rw [unionKeccak_apply, databaseOutput, databaseAbsorb, habsorb, hstate]
  rfl

end absorb

/-! ## The final states of the ideal game -/

section final

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- A pool input has at most `maxRounds` blocks. -/
theorem length_blocks_le_of_mem_honestPool {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) :
    (blocks padFirst input).length ≤ maxRounds :=
  idealRoundCount_le_maxRounds (Equiv.refl _) seed coins
    (mem_honestQueries.1 (mem_honestQueries_of_mem_honestPool seed coins hin))

/-- **At a final state of a win outside `H` with ideal values and read states, the union view of
the verifier's read log answers every pool input of the verifier's trace with the coin hash**,
under the non-head condition and with distinct cells in the ideal history. -/
theorem unionKeccak_eq_coinHashes_of_mem_winValuedSet (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p)
    {t : HashInput} (ht : t ∈ verifierTrace π (coinData π seed coins).publicKey p.2.2)
    (hin : t ∈ honestPool (coinSeeded 0 coins)) :
    (unionKeccak π p.2.2.2.2.1.toSpongeDatabases t).run =
      (coinHashes coins (.inl t) : Id HashOutput).run := by
  have hdet : Determines π p.2.2.2.2.1.toSpongeDatabases t := ha.2.1.2.2.2.1 t ht
  have hin' : t ∈ honestPool (coinSeeded seed coins) := by
    rwa [honestPool_coinSeeded_seed coins seed 0]
  exact unionKeccak_eq_coinHashes π coins _ t (length_blocks_le_of_mem_honestPool seed coins hin')
    hdet fun port hport value hlog ↦
      (cell_eq_value_of_mem_winValuedSet π seed coins hgood hnodup ha ht hin hport).2 value hlog

end final

end leanSphincs.Quantum

end
