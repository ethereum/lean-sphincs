module

public import Quantum.HeadBadFraction

@[expose] public section

/-!
# The coins read fresh by the honest calls

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): a counting tool for the
events at the rate coins the honest calls read. `Quantum/HeadBadFraction.lean` counts events at
the coins no answer reads by resetting them, which moves no honest query. A rate coin an answer
reads cannot be reset without moving the later queries; but the queries up to and including
the one reading it do not move, since **the first `i + 1` queries of a computation depend on
the implementation at the first `i` queries alone** (`queries_take_eq_of_agree`). So a slot
**fresh at its query** (`FreshAt`: a slot of the `i`-th honest query whose address fields and
occurrence no earlier query has) stays fresh at the same query when its rate coin is reset
(`freshAt_setRateKey_iff`), and an event at that coin that the earlier queries and the base
coins determine is counted by the one-coordinate count: **the coins at which some fresh rate
coin outside the base carries the parameter are at most a `honestRoundBound / 2^(8 ·
hashBytes)` fraction** (`card_filter_freshCarries_mul_le`), the shape the squeeze cells of
`Quantum/SqueezeSeparation.lean` need.

Status: no security theorem is proved here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum

/-! ## The prefix of the queries -/

section generic

variable {ι : Type} {spec : OracleSpec ι}

/-- **The first `i + 1` queries of a computation depend on the implementation at the first `i`
queries alone.** -/
theorem queries_take_eq_of_agree (impl impl' : QueryImpl spec Id) {α : Type}
    (computation : OracleComp spec α) :
    ∀ i : ℕ, (∀ t ∈ (queries impl computation).take i, impl' t = impl t) →
      (queries impl' computation).take (i + 1) = (queries impl computation).take (i + 1) := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro i _; rfl
  | query_bind t next ih =>
    intro i h
    rw [queries_query_bind] at h
    rw [queries_query_bind, queries_query_bind]
    cases i with
    | zero => rfl
    | succ j =>
      rw [List.take_succ_cons] at h
      have ht : impl' t = impl t := h t (List.mem_cons_self ..)
      rw [List.take_succ_cons, List.take_succ_cons, ht,
        ih _ j fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]

end generic

open SufCma

variable [Params]

/-! ## Slots fresh at their query -/

/-- **A slot fresh at its query**: a slot of the `i`-th honest query whose address fields and
occurrence no earlier query has. -/
def FreshAt (seed : MasterSeed) (coins : Coins) (a : CoinSlot) : Prop :=
  ∃ i, ∃ h : i < (queries (coinHashes coins) (honestCallsOf seed)).length,
    a ∈ querySlots (queries (coinHashes coins) (honestCallsOf seed))[i] ∧
      ∀ t ∈ (queries (coinHashes coins) (honestCallsOf seed)).take i,
        slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2

/-- A slot fresh at its query is an honest slot. -/
theorem mem_honestSlots_of_freshAt {seed : MasterSeed} {coins : Coins} {a : CoinSlot}
    (h : FreshAt seed coins a) : a ∈ honestSlots seed coins := by
  obtain ⟨i, hi, hmem, _⟩ := h
  obtain ⟨r, hr, hmax, rfl⟩ := (mem_querySlots_iff _ _).1 hmem
  exact (mem_honestSlots_iff seed coins _).2 ⟨_, List.getElem_mem hi, r, hr, hmax, rfl⟩

/-- The queries up to and including the `i`-th do not move when the rate coin of a slot the
earlier queries' fields and occurrences avoid is reset. -/
theorem queries_take_setRateKey (seed : MasterSeed) (coins : Coins) (a : CoinSlot) (v : RateBits)
    (i : ℕ) (h : ∀ t ∈ (queries (coinHashes coins) (honestCallsOf seed)).take i,
      slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2) :
    (queries (coinHashes (setRateKey coins a v)) (honestCallsOf seed)).take (i + 1) =
      (queries (coinHashes coins) (honestCallsOf seed)).take (i + 1) := by
  refine queries_take_eq_of_agree _ _ _ i fun t ht ↦ ?_
  refine coinHashes_eq_of_rateKey_agree coins _ t fun r _ hmax ↦ ?_
  refine setRateKey_rateKey_of_ne coins a v fun heq ↦ ?_
  rcases h t ht with hfields | hocc
  · exact hfields (congrArg Prod.fst heq)
  · exact hocc (congrArg (fun q ↦ q.2.2) heq)

/-- Resetting the rate coin of a slot fresh at its query keeps it fresh at that query, and
conversely. -/
theorem freshAt_setRateKey_iff (seed : MasterSeed) (coins : Coins) (a : CoinSlot)
    (v : RateBits) : FreshAt seed (setRateKey coins a v) a ↔ FreshAt seed coins a := by
  have key : ∀ (coins' : Coins) (v' : RateBits), FreshAt seed coins' a →
      FreshAt seed (setRateKey coins' a v') a := by
    intro coins' v' ⟨i, hi, hmem, hprefix⟩
    have htake := queries_take_setRateKey seed coins' a v' i hprefix
    have hlen :
        i < (queries (coinHashes (setRateKey coins' a v')) (honestCallsOf seed)).length := by
      have := congrArg List.length htake
      rw [List.length_take, List.length_take] at this
      omega
    refine ⟨i, hlen, ?_, ?_⟩
    · have := congrArg (fun l ↦ l[i]?) htake
      simp only [List.getElem?_take, hi, hlen, Nat.lt_succ_self, ↓reduceIte,
        List.getElem?_eq_getElem] at this
      rw [Option.some.injEq] at this
      rw [this]
      exact hmem
    · intro t ht
      refine hprefix t ?_
      have := congrArg (List.take i) htake
      rw [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
      rw [← this]
      exact ht
  constructor
  · intro h
    have := key _ (coins ⟨.rateKey, a⟩) h
    rwa [setRateKey, setRateKey, Function.update_idem, Function.update_eq_self] at this
  · exact key coins v

/-! ## The count -/

/-- The parameter does not change with a rate coin outside the base, at any seed. -/
theorem parameter_coinSeeded_setRateKey_seed (seed : MasterSeed) (coins : Coins) {s : CoinSlot}
    (hbase : (⟨.rateKey, s⟩ : CoinName) ∉ base) (v : RateBits) :
    (coinSeeded seed (setRateKey coins s v)).parameter = (coinSeeded seed coins).parameter := by
  refine (parameter_coinSeeded_eq_of_agreeOn seed fun name hname ↦ ?_).symm
  exact (Function.update_of_ne (fun h ↦ hbase (by rw [← h]; exact hname)) _ _).symm

open scoped Classical in
/-- **The coins at which some rate coin fresh at its query and outside the base carries the
parameter**: at most a `honestRoundBound / 2^(8 · hashBytes)` fraction. -/
theorem card_filter_freshCarries_mul_le (seed : MasterSeed) :
    #(univ.filter fun coins : Coins ↦ ∃ a, FreshAt seed coins a ∧
        (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
        CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) *
      2 ^ (8 * hashBytes) ≤ Fintype.card Coins * honestRoundBound := by
  have hslot : ∀ a : CoinSlot,
      #(univ.filter fun coins : Coins ↦ (FreshAt seed coins a ∧
        (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
        CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) *
        2 ^ (8 * hashBytes) ≤
      #(univ.filter fun coins : Coins ↦ FreshAt seed coins a ∧
        (⟨.rateKey, a⟩ : CoinName) ∉ base) := by
    intro a
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, a⟩
      (fun coins ↦ FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base)
      (fun coins ↦ CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩))
      (fun coins v ↦ and_congr_left fun _ ↦ freshAt_setRateKey_iff seed coins a v)
      (2 ^ (rateBits - 8 * hashBytes)) (fun coins hU ↦ ?_)
    · have hpow : 2 ^ rateBits = 2 ^ (rateBits - 8 * hashBytes) * 2 ^ (8 * hashBytes) := by
        rw [← pow_add, Nat.sub_add_cancel eight_mul_hashBytes_le_rateBits]
      rw [card_val_rateKey, hpow, ← mul_assoc, mul_right_comm] at h
      exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos _)
    · refine card_filter_le_of_le_carriesParameter (coinSeeded seed coins).parameter 0 _
        fun v hv ↦ ?_
      rw [add_zero]
      have hv' : CarriesParameter (coinSeeded seed (setRateKey coins a v)).parameter
          (setRateKey coins a v ⟨.rateKey, a⟩) := hv
      rwa [parameter_coinSeeded_setRateKey_seed seed coins hU.2, setRateKey_self] at hv'
  calc #(univ.filter fun coins : Coins ↦ ∃ a, FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
          CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) *
        2 ^ (8 * hashBytes)
      ≤ (∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ (FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
          CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩))) *
          2 ^ (8 * hashBytes) :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun a coins ↦ (FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
            CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩))
          inferInstance
          (fun coins ↦ ∃ a, FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
            CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩))
          inferInstance fun coins hcoins ↦ by
            obtain ⟨a, hfresh, hbase, hcarries⟩ := hcoins
            exact ⟨a, by simp, ⟨hfresh, hbase⟩, hcarries⟩)
    _ = ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ (FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
          CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) *
          2 ^ (8 * hashBytes) := Finset.sum_mul _ _ _
    _ ≤ ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) := Finset.sum_le_sum fun a _ ↦ hslot a
    _ = ∑ coins : Coins, #(univ.filter fun a : CoinSlot ↦ FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _coins : Coins, honestRoundBound := Finset.sum_le_sum fun coins _ ↦ by
        refine (Finset.card_le_card (filter_subset_filter_of_imp univ _
          (fun a ↦ a ∈ honestSlots seed coins) fun a ha ↦ mem_honestSlots_of_freshAt ha.1)).trans ?_
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le seed coins
    _ = Fintype.card Coins * honestRoundBound := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end leanSphincs.Quantum

end
