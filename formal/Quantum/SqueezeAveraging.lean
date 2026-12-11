module

public import Quantum.HonestLogCells

@[expose] public section

/-!
# Averaging the squeeze keys over the coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the free-key route at the
coins. The squeeze keys of separated coins are free coordinates: the ideal data of the hardwired
game, the squeeze cells and the separation do not look at the `capacityKeyIn` coins of the
squeeze slots. So summed over the coins, a quantity of the squeeze table (a law or a sector
weight of the purified hardwired runtime at it) is the same quantity at the empty table with
the sector sets of all the squeeze cells (`sum_squeezeTable_eq_sum_sectorOn`): slot by slot, the
`capacityKeyIn` coin of the slot is summed out (`card_nsmul_sum_coins_eq_sum_sum_setKeyIn`),
reindexed to the squeeze key, and the averaging of one cell
(`Quantum/SectorAveraging.lean`) applies at the cell (`sum_squeezeTableOn_eq`).

The instances: the laws of the hardwired game of the ideal data at the purified hardwired
runtime (`sum_evalDistMap_squeezeTable_eq`) and its query weights of sector sets
(`sum_queryWeight_squeezeTable_eq`), where the sector sets of the squeeze cells are the sets at
the coins reconstructed from the keys the basis state carries at the squeeze cells (`sectorOn`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset Matrix
open scoped Kronecker ENNReal
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-- The families of sets of inputs of the purified hardwired runtime, port by port. -/
abbrev KeyInSets : Type :=
  ∀ i, Set (HardwiredSpec.In i × PurifiedRegister RateBits CapacityBits Unit)

/-! ## Setting the `capacityKeyIn` coins of a set of slots -/

/-- The coins with the `capacityKeyIn` coins of the slots of `Q` set to `f`. -/
def setKeysOn (Q : Finset CoinSlot) (coins : Coins) (f : CoinSlot → CapacityBits) : Coins
  | ⟨.capacityKeyIn, slot⟩ => if slot ∈ Q then f slot else coins ⟨.capacityKeyIn, slot⟩
  | ⟨.capacityKeyOut, slot⟩ => coins ⟨.capacityKeyOut, slot⟩
  | ⟨.rateKey, slot⟩ => coins ⟨.rateKey, slot⟩

theorem setKeysOn_empty (coins : Coins) (f : CoinSlot → CapacityBits) :
    setKeysOn ∅ coins f = coins := by
  funext index
  obtain ⟨kind, slot⟩ := index
  cases kind <;> simp [setKeysOn]

theorem setKeysOn_insert {Q : Finset CoinSlot} {s : CoinSlot} (hs : s ∉ Q) (coins : Coins)
    (f : CoinSlot → CapacityBits) :
    setKeysOn (insert s Q) coins f = setKeyIn (setKeysOn Q coins f) s (f s) := by
  funext index
  obtain ⟨kind, slot⟩ := index
  cases kind with
  | capacityKeyIn =>
    by_cases hslot : slot = s
    · subst hslot
      rw [setKeyIn_capacityKeyIn_self]
      simp [setKeysOn]
    · rw [setKeyIn_capacityKeyIn_of_ne _ _ _ hslot]
      simp [setKeysOn, hslot]
  | capacityKeyOut => rw [setKeyIn_capacityKeyOut]; rfl
  | rateKey => rw [setKeyIn_rateKey]; rfl

theorem setKeysOn_rateKey (Q : Finset CoinSlot) (coins : Coins) (f : CoinSlot → CapacityBits)
    (slot : CoinSlot) : setKeysOn Q coins f ⟨.rateKey, slot⟩ = coins ⟨.rateKey, slot⟩ :=
  rfl

theorem setKeysOn_capacityKeyOut (Q : Finset CoinSlot) (coins : Coins)
    (f : CoinSlot → CapacityBits) (slot : CoinSlot) :
    setKeysOn Q coins f ⟨.capacityKeyOut, slot⟩ = coins ⟨.capacityKeyOut, slot⟩ :=
  rfl

theorem squeezeCell_setKeysOn (Q : Finset CoinSlot) (coins : Coins) (f : CoinSlot → CapacityBits)
    (slot : CoinSlot) : squeezeCell (setKeysOn Q coins f) slot = squeezeCell coins slot :=
  rfl

/-- **The sector sets of the squeeze cells of `Q`**: a basis state is measured with the sets at
the coins whose `capacityKeyIn` coins at the slots of `Q` are reconstructed from the keys it
carries at the squeeze cells. -/
def sectorOn (Q : Finset CoinSlot) (S : Coins → KeyInSets) (coins : Coins) : KeyInSets :=
  fun i ↦ {p | p ∈ S (setKeysOn Q coins fun s ↦
    p.2.1.1 (squeezeCell coins s) + coins ⟨.capacityKeyOut, prevSlot s⟩) i}

theorem sectorOn_empty (S : Coins → KeyInSets) (coins : Coins) : sectorOn ∅ S coins = S coins := by
  funext i
  ext p
  simp [sectorOn, setKeysOn_empty]

/-! ## The squeeze table of a set of slots -/

open Classical in
/-- The squeeze key at a cell among the squeeze cells of the slots of `Q`. -/
noncomputable def squeezeKeyOn (Q : Finset CoinSlot) (coins : Coins) (cell : RateBits) :
    CapacityBits :=
  if h : ∃ slot ∈ Q, squeezeCell coins slot = cell then squeezeKey coins h.choose else 0

/-- The squeeze table of the slots of `Q`. -/
noncomputable def squeezeTableOn (Q : Finset CoinSlot) (coins : Coins) :
    HardwiredCells RateBits CapacityBits :=
  setCells (emptyHardwiredCells RateBits CapacityBits) (Q.image (squeezeCell coins))
    (squeezeKeyOn Q coins)

theorem squeezeTableOn_squeezeSlots (seed : MasterSeed) (coins : Coins) :
    squeezeTableOn (squeezeSlots seed coins) coins = squeezeTable seed coins :=
  rfl

theorem squeezeTableOn_empty (coins : Coins) :
    squeezeTableOn ∅ coins = emptyHardwiredCells RateBits CapacityBits := by
  rw [squeezeTableOn, Finset.image_empty, setCells_empty]

/-- Injectivity of the squeeze cells on a set of slots. -/
def InjOnSlots (Q : Finset CoinSlot) (coins : Coins) : Prop :=
  ∀ slot ∈ Q, ∀ slot' ∈ Q, squeezeCell coins slot = squeezeCell coins slot' → slot = slot'

theorem InjOnSlots.mono {Q Q' : Finset CoinSlot} {coins : Coins} (h : InjOnSlots Q' coins)
    (hsub : Q ⊆ Q') : InjOnSlots Q coins :=
  fun slot hslot slot' hslot' heq ↦ h slot (hsub hslot) slot' (hsub hslot') heq

theorem squeezeKeyOn_squeezeCell {Q : Finset CoinSlot} {coins : Coins} (hinj : InjOnSlots Q coins)
    {slot : CoinSlot} (hslot : slot ∈ Q) :
    squeezeKeyOn Q coins (squeezeCell coins slot) = squeezeKey coins slot := by
  unfold squeezeKeyOn
  have h : ∃ slot' ∈ Q, squeezeCell coins slot' = squeezeCell coins slot := ⟨slot, hslot, rfl⟩
  rw [dite_eq_left h, hinj _ h.choose_spec.1 _ hslot h.choose_spec.2]

theorem setCells_congr (table : HardwiredCells RateBits CapacityBits) (B : Finset RateBits)
    {f g : RateBits → CapacityBits} (h : ∀ b ∈ B, f b = g b) :
    setCells table B f = setCells table B g := by
  simp only [setCells]
  refine Prod.ext (funext fun b ↦ ?_) rfl
  by_cases hb : b ∈ B
  · simp [hb, h b hb]
  · simp [hb]

/-- The squeeze table of a slot inserted sets its cell on the squeeze table of the others. -/
theorem squeezeTableOn_insert {Q : Finset CoinSlot} {s : CoinSlot} (hs : s ∉ Q) {coins : Coins}
    (hinj : InjOnSlots (insert s Q) coins) :
    squeezeTableOn (insert s Q) coins =
      (squeezeTableOn Q coins).setCell (.capacityKeyIn (squeezeCell coins s))
        (some (squeezeKey coins s)) := by
  have hnotMem : squeezeCell coins s ∉ Q.image (squeezeCell coins) := by
    intro h
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.1 h
    exact hs ((hinj t (Finset.mem_insert_of_mem ht) s (Finset.mem_insert_self s Q) heq) ▸ ht)
  rw [squeezeTableOn, Finset.image_insert, setCells_insert _ hnotMem,
    squeezeKeyOn_squeezeCell hinj (Finset.mem_insert_self s Q), squeezeTableOn]
  congr 1
  refine setCells_congr _ _ fun b hb ↦ ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
  rw [squeezeKeyOn_squeezeCell hinj (Finset.mem_insert_of_mem ht),
    squeezeKeyOn_squeezeCell (hinj.mono (Finset.subset_insert s Q)) ht]

/-- The squeeze table of slots other than `s` does not look at the `capacityKeyIn` coin of `s`. -/
theorem squeezeTableOn_setKeyIn {Q : Finset CoinSlot} {s : CoinSlot} (hs : s ∉ Q) (coins : Coins)
    (v : CapacityBits) : squeezeTableOn Q (setKeyIn coins s v) = squeezeTableOn Q coins := by
  have himage : Q.image (squeezeCell (setKeyIn coins s v)) = Q.image (squeezeCell coins) :=
    Finset.image_congr fun slot _ ↦ squeezeCell_setKeyIn coins s v slot
  have hkey : squeezeKeyOn Q (setKeyIn coins s v) = squeezeKeyOn Q coins := by
    funext cell
    unfold squeezeKeyOn
    simp only [squeezeCell_setKeyIn]
    split_ifs with h
    · exact squeezeKey_setKeyIn_of_ne coins s v fun heq ↦ hs (heq ▸ h.choose_spec.1)
    · rfl
  rw [squeezeTableOn, squeezeTableOn, himage, hkey]

theorem squeezeTableOn_fst_of_notMem {Q : Finset CoinSlot} {coins : Coins} {s : CoinSlot}
    (hs : s ∉ Q)
    (hQ : ∀ t ∈ Q, squeezeCell coins t = squeezeCell coins s → t = s) :
    (squeezeTableOn Q coins).1 (squeezeCell coins s) = none := by
  have hnotMem : squeezeCell coins s ∉ Q.image (squeezeCell coins) := by
    intro h
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.1 h
    exact hs (hQ t ht heq ▸ ht)
  rw [squeezeTableOn, setCells_fst_of_notMem _ hnotMem]
  exact cell_emptyHardwiredCells (.capacityKeyIn _)

/-! ## Summing out one coin -/

/-- `|Capacity|` times the sum over the coins is the sum over the coins and a value of the
`capacityKeyIn` coin of a slot set to that value. -/
theorem card_nsmul_sum_coins_eq_sum_sum_setKeyIn {M : Type*} [AddCommMonoid M] (s : CoinSlot)
    (Φ : Coins → M) :
    Fintype.card CapacityBits • ∑ coins : Coins, Φ coins =
      ∑ coins : Coins, ∑ v, Φ (setKeyIn coins s v) := by
  let e := Equiv.piSplitAt (⟨.capacityKeyIn, s⟩ : Σ k, CoinIndex k) fun index ↦ index.1.Val
  have hsplit : ∀ (g : Coins → M), ∑ coins, g coins =
      ∑ a : CapacityBits, ∑ r, g (e.symm (a, r)) := by
    intro g
    rw [← e.symm.sum_comp g, Fintype.sum_prod_type]
  have hupdate : ∀ (a v : CapacityBits) r, setKeyIn (e.symm (a, r)) s v = e.symm (v, r) := by
    intro a v r
    funext index
    by_cases hj : index = ⟨.capacityKeyIn, s⟩
    · subst hj
      rw [setKeyIn_capacityKeyIn_self]
      simp [e, Equiv.piSplitAt_symm_apply]
    · unfold setKeyIn
      rw [Function.update_of_ne hj]
      simp [e, Equiv.piSplitAt_symm_apply, hj]
  rw [hsplit, hsplit (fun coins ↦ ∑ v, Φ (setKeyIn coins s v))]
  simp only [hupdate]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ]

/-- Reindexing a sum over the `capacityKeyIn` coin of a slot by the squeeze key. -/
theorem sum_squeezeKey_reindex {M : Type*} [AddCommMonoid M] (coins : Coins) (s : CoinSlot)
    (F : CapacityBits → CapacityBits → M) :
    ∑ v, F (squeezeKey (setKeyIn coins s v) s) v =
      ∑ κ, F κ (κ + coins ⟨.capacityKeyOut, prevSlot s⟩) := by
  simp only [squeezeKey_setKeyIn_self]
  refine (Equiv.sum_comp (Equiv.addRight (coins ⟨.capacityKeyOut, prevSlot s⟩))
    (fun v ↦ F (v + -coins ⟨.capacityKeyOut, prevSlot s⟩) v)).symm.trans ?_
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right]

/-! ## The averaging over the slots of a set -/

section generic

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)
variable {M : Type*} [AddCommMonoid M]
  (Ψ : Coins → HardwiredCells RateBits CapacityBits → KeyInSets → M)

/-- **The averaging of the squeeze keys of the slots of a set**, for a quantity `Ψ` of the coins,
a table and a family of sets which: does not look at the `capacityKeyIn` coins of the slots;
summed over the values of a free squeeze cell is `|Capacity|` times the quantity at the sector
set; on a predicate `P` of the coins invariant under those coins, implying separation and holding
the slots. -/
theorem sum_squeezeTableOn_eq
    (hcancel : ∀ x y : M, Fintype.card CapacityBits • x = Fintype.card CapacityBits • y → x = y)
    (P : Coins → Prop) [DecidablePred P] (hsep : ∀ coins, P coins → Separated π seed coins)
    (hone : ∀ coins, P coins → ∀ s ∈ squeezeSlots seed coins,
      ∀ T : HardwiredCells RateBits CapacityBits, T.1 (squeezeCell coins s) = none →
      ∀ S : CapacityBits → KeyInSets, (∀ v, KeyBlindAt (squeezeCell coins s) (S v)) →
        ∑ v, Ψ coins (T.setCell (.capacityKeyIn (squeezeCell coins s)) (some v)) (S v) =
          Fintype.card CapacityBits • Ψ coins T (sectorSet (squeezeCell coins s) S))
    (Q : Finset CoinSlot) :
    (∀ coins, P coins → Q ⊆ squeezeSlots seed coins) →
    (∀ coins, ∀ s ∈ Q, ∀ v, P (setKeyIn coins s v) ↔ P coins) →
    (∀ coins, P coins → ∀ s ∈ Q, ∀ v T S, Ψ (setKeyIn coins s v) T S = Ψ coins T S) →
    ∀ S : Coins → KeyInSets,
      (∀ coins, P coins → ∀ s ∈ Q, KeyBlindAt (squeezeCell coins s) (S coins)) →
      ∑ coins, (if P coins then Ψ coins (squeezeTableOn Q coins) (S coins) else 0) =
        ∑ coins, (if P coins then
          Ψ coins (emptyHardwiredCells RateBits CapacityBits) (sectorOn Q S coins) else 0) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro _ _ _ S _
    simp only [squeezeTableOn_empty, sectorOn_empty]
  | insert s Q hs ih =>
    intro hQ hPinv hΨinv S hS
    refine hcancel _ _ ?_
    rw [card_nsmul_sum_coins_eq_sum_sum_setKeyIn s]
    have hterm : ∀ coins, ∑ v, (if P (setKeyIn coins s v) then
        Ψ (setKeyIn coins s v) (squeezeTableOn (insert s Q) (setKeyIn coins s v))
          (S (setKeyIn coins s v)) else 0) =
        Fintype.card CapacityBits • (if P coins then Ψ coins (squeezeTableOn Q coins)
          (sectorSet (squeezeCell coins s) fun κ ↦
            S (setKeyIn coins s (κ + coins ⟨.capacityKeyOut, prevSlot s⟩))) else 0) := by
      intro coins
      by_cases hP : P coins
      · have hsub := hQ coins hP
        have hsmem : s ∈ squeezeSlots seed coins := hsub (Finset.mem_insert_self s Q)
        have hinj : InjOnSlots (insert s Q) coins :=
          fun t ht t' ht' heq ↦ (hsep coins hP).injOn t (hsub ht) t' (hsub ht') heq
        rw [ite_eq_left hP]
        have hv : ∀ v, (if P (setKeyIn coins s v) then
            Ψ (setKeyIn coins s v) (squeezeTableOn (insert s Q) (setKeyIn coins s v))
              (S (setKeyIn coins s v)) else 0) =
            Ψ coins ((squeezeTableOn Q coins).setCell (.capacityKeyIn (squeezeCell coins s))
              (some (squeezeKey (setKeyIn coins s v) s))) (S (setKeyIn coins s v)) := by
          intro v
          have hP' : P (setKeyIn coins s v) := (hPinv coins s (Finset.mem_insert_self s Q) v).2 hP
          have hinj' : InjOnSlots (insert s Q) (setKeyIn coins s v) := by
            intro t ht t' ht' heq
            rw [squeezeCell_setKeyIn, squeezeCell_setKeyIn] at heq
            exact hinj t ht t' ht' heq
          rw [ite_eq_left hP', squeezeTableOn_insert hs hinj', squeezeTableOn_setKeyIn hs,
            squeezeCell_setKeyIn, hΨinv coins hP s (Finset.mem_insert_self s Q)]
        simp only [hv]
        rw [sum_squeezeKey_reindex coins s fun κ v ↦ Ψ coins
          ((squeezeTableOn Q coins).setCell (.capacityKeyIn (squeezeCell coins s)) (some κ))
          (S (setKeyIn coins s v))]
        refine hone coins hP s hsmem _ ?_ _ fun κ ↦ ?_
        · exact squeezeTableOn_fst_of_notMem hs
            fun t ht heq ↦ hinj t (Finset.mem_insert_of_mem ht) s (Finset.mem_insert_self s Q) heq
        · have hP' := (hPinv coins s (Finset.mem_insert_self s Q)
            (κ + coins ⟨.capacityKeyOut, prevSlot s⟩)).2 hP
          have h := hS _ hP' s (Finset.mem_insert_self s Q)
          rwa [squeezeCell_setKeyIn] at h
      · rw [ite_eq_right hP, smul_zero]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [ite_eq_right fun h ↦ hP ((hPinv coins s (Finset.mem_insert_self s Q) v).1 h)]
    simp only [hterm]
    rw [← Finset.smul_sum, ih (fun coins hP ↦ (hQ coins hP).trans' (Finset.subset_insert s Q))
      (fun coins t ht v ↦ hPinv coins t (Finset.mem_insert_of_mem ht) v)
      (fun coins hP t ht v T S' ↦ hΨinv coins hP t (Finset.mem_insert_of_mem ht) v T S')
      (fun coins ↦ sectorSet (squeezeCell coins s) fun κ ↦
        S (setKeyIn coins s (κ + coins ⟨.capacityKeyOut, prevSlot s⟩)))
      (fun coins hP t ht ↦ ?_)]
    · refine congrArg (Fintype.card CapacityBits • ·) (Finset.sum_congr rfl fun coins _ ↦ ?_)
      by_cases hP : P coins
      · rw [ite_eq_left hP, ite_eq_left hP]
        refine congrArg _ (funext fun i ↦ Set.ext fun p ↦ ?_)
        show p ∈ S (setKeyIn (setKeysOn Q coins _) s _) i ↔
          p ∈ S (setKeysOn (insert s Q) coins _) i
        rw [setKeysOn_insert hs]
        exact Iff.rfl
      · rw [ite_eq_right hP, ite_eq_right hP]
    · have hsub := hQ coins hP
      refine keyBlindAt_sectorSet ?_ _ fun κ ↦ ?_
      · intro heq
        exact hs ((hsep coins hP).injOn s (hsub (Finset.mem_insert_self s Q)) t
          (hsub (Finset.mem_insert_of_mem ht)) heq ▸ ht)
      · have hP' := (hPinv coins s (Finset.mem_insert_self s Q)
          (κ + coins ⟨.capacityKeyOut, prevSlot s⟩)).2 hP
        have h := hS _ hP' t (Finset.mem_insert_of_mem ht)
        rwa [squeezeCell_setKeyIn] at h

end generic

/-! ## The averaging over all the squeeze slots -/

theorem setKeyIn_setKeyIn_self (coins : Coins) (s : CoinSlot) (v : CapacityBits) :
    setKeyIn (setKeyIn coins s v) s (coins ⟨.capacityKeyIn, s⟩) = coins := by
  unfold setKeyIn
  rw [Function.update_idem, Function.update_eq_self]

/-- Separation with the squeeze slots fixed is invariant under a change of the `capacityKeyIn`
coin of one of them. -/
theorem separated_and_squeezeSlots_setKeyIn_iff (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) {Q : Finset CoinSlot} {s : CoinSlot} (hs : s ∈ Q) (v : CapacityBits) :
    (Separated π seed (setKeyIn coins s v) ∧ squeezeSlots seed (setKeyIn coins s v) = Q) ↔
      (Separated π seed coins ∧ squeezeSlots seed coins = Q) := by
  rw [squeezeSlots_setKeyIn]
  constructor
  · rintro ⟨hsep, hQ⟩
    refine ⟨?_, hQ⟩
    have h := separated_setKeyIn π seed _ hsep (s := s)
      (by rw [squeezeSlots_setKeyIn, hQ]; exact hs) (coins ⟨.capacityKeyIn, s⟩)
    rwa [setKeyIn_setKeyIn_self] at h
  · rintro ⟨hsep, hQ⟩
    exact ⟨separated_setKeyIn π seed coins hsep (by rw [hQ]; exact hs) v, hQ⟩

section fibers

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)
variable {M : Type*} [AddCommMonoid M]
  (Ψ : Coins → HardwiredCells RateBits CapacityBits → KeyInSets → M)

open scoped Classical in
/-- **The averaging of all the squeeze keys over the coins**: summed over the separated coins,
a quantity of the squeeze table is the quantity at the empty table with the sector sets of the
squeeze cells, for a quantity that does not look at the `capacityKeyIn` coins of the squeeze
slots and averages over one free squeeze cell. -/
theorem sum_squeezeTable_eq_sum_sectorOn
    (hcancel : ∀ x y : M, Fintype.card CapacityBits • x = Fintype.card CapacityBits • y → x = y)
    (hΨinv : ∀ coins, Separated π seed coins → ∀ s ∈ squeezeSlots seed coins, ∀ v T S,
      Ψ (setKeyIn coins s v) T S = Ψ coins T S)
    (hone : ∀ coins, Separated π seed coins → ∀ s ∈ squeezeSlots seed coins,
      ∀ T : HardwiredCells RateBits CapacityBits, T.1 (squeezeCell coins s) = none →
      ∀ S : CapacityBits → KeyInSets, (∀ v, KeyBlindAt (squeezeCell coins s) (S v)) →
        ∑ v, Ψ coins (T.setCell (.capacityKeyIn (squeezeCell coins s)) (some v)) (S v) =
          Fintype.card CapacityBits • Ψ coins T (sectorSet (squeezeCell coins s) S))
    (S : Coins → KeyInSets)
    (hS : ∀ coins, Separated π seed coins → ∀ s ∈ squeezeSlots seed coins,
      KeyBlindAt (squeezeCell coins s) (S coins)) :
    ∑ coins, (if Separated π seed coins then Ψ coins (squeezeTable seed coins) (S coins) else 0) =
      ∑ coins, (if Separated π seed coins then
        Ψ coins (emptyHardwiredCells RateBits CapacityBits)
          (sectorOn (squeezeSlots seed coins) S coins) else 0) := by
  rw [← Finset.sum_fiberwise univ (fun coins ↦ squeezeSlots seed coins),
    ← Finset.sum_fiberwise univ (fun coins ↦ squeezeSlots seed coins)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  have hL : ∀ coins, (if squeezeSlots seed coins = Q then
      (if Separated π seed coins then Ψ coins (squeezeTable seed coins) (S coins) else 0)
      else 0) =
      if Separated π seed coins ∧ squeezeSlots seed coins = Q then
        Ψ coins (squeezeTableOn Q coins) (S coins) else 0 := by
    intro coins
    by_cases hQ : squeezeSlots seed coins = Q
    · subst hQ
      simp only [ite_true, and_true, squeezeTableOn_squeezeSlots]
    · simp [hQ]
  have hR : ∀ coins, (if squeezeSlots seed coins = Q then
      (if Separated π seed coins then Ψ coins (emptyHardwiredCells RateBits CapacityBits)
        (sectorOn (squeezeSlots seed coins) S coins) else 0) else 0) =
      if Separated π seed coins ∧ squeezeSlots seed coins = Q then
        Ψ coins (emptyHardwiredCells RateBits CapacityBits) (sectorOn Q S coins) else 0 := by
    intro coins
    by_cases hQ : squeezeSlots seed coins = Q
    · subst hQ
      simp only [ite_true, and_true]
    · simp [hQ]
  simp only [hL, hR]
  exact sum_squeezeTableOn_eq π seed Ψ hcancel
    (fun coins ↦ Separated π seed coins ∧ squeezeSlots seed coins = Q) (fun _ h ↦ h.1)
    (fun coins h s hs T hT S' hS' ↦ hone coins h.1 s hs T hT S' hS') Q
    (fun coins h ↦ h.2 ▸ subset_rfl)
    (fun coins s hs v ↦ separated_and_squeezeSlots_setKeyIn_iff π seed coins hs v)
    (fun coins h s hs v T S' ↦ hΨinv coins h.1 s (h.2 ▸ hs) v T S') S
    (fun coins h s hs ↦ hS coins h.1 s (h.2 ▸ hs))

end fibers

/-! ## The laws and the sector weights of the hardwired game -/

section instances

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
  {num_signatures : ℕ} (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures)
include hsign

open scoped Classical in
/-- **The squeeze keys averaged, in law**: summed over the separated coins, the law of the
hardwired game of the ideal data at the purified hardwired runtime of the squeeze table is its
law at the empty table. -/
theorem sum_evalDistMap_squeezeTable_eq :
    ∑ coins, (if Separated π seed coins then
        (purifiedHardwiredRuntime RateBits CapacityBits (squeezeTable seed coins) ()).evalDistMap
          .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ())
          (fun p ↦ p.2.2) else 0) =
      ∑ coins, (if Separated π seed coins then
        (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).evalDistMap
          .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ())
          (fun p ↦ p.2.2) else 0) :=
  sum_squeezeTable_eq_sum_sectorOn π seed
    (fun coins T _ ↦ (purifiedHardwiredRuntime RateBits CapacityBits T ()).evalDistMap
      .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ()) fun p ↦ p.2.2)
    measure_nsmul_card_cancel
    (fun coins hsep s hs v T _ ↦ by rw [coinData_setKeyIn π seed coins s v (hsep.slots s hs)])
    (fun coins hsep s hs T hT S' _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
      exact sum_evalDistMap_purifiedHardwired_setCell T () hT _ _
        (callsOnly_keyFree_hardwiredGame_coinData π seed coins A (hsep.cells s hs) hsign) _ _)
    (fun _ _ ↦ ∅) (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)

open scoped Classical in
/-- **The squeeze keys averaged, in the sector weights**: summed over the separated coins, the
query weights of sets blind to the squeeze keys of the hardwired game of the ideal data at the
purified hardwired runtime of the squeeze table are the weights of the sector sets of the squeeze
cells at the empty table. -/
theorem sum_queryWeight_squeezeTable_eq (S : Coins → KeyInSets)
    (hS : ∀ coins, Separated π seed coins → ∀ s ∈ squeezeSlots seed coins,
      KeyBlindAt (squeezeCell coins s) (S coins)) (j : ℕ) :
    ∑ coins, (if Separated π seed coins then
        (purifiedHardwiredRuntime RateBits CapacityBits (squeezeTable seed coins) ()).queryWeight
          .instruments (fun i ↦ diagonalMass (S coins i)) (hardwiredGame (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
            (squeezeTable seed coins) ()).init.matrix) j else 0) =
      ∑ coins, (if Separated π seed coins then
        (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
          (fun i ↦ diagonalMass (sectorOn (squeezeSlots seed coins) S coins i))
          (hardwiredGame (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j else 0) :=
  sum_squeezeTable_eq_sum_sectorOn π seed
    (fun coins T S' ↦ (purifiedHardwiredRuntime RateBits CapacityBits T ()).queryWeight
      .instruments (fun i ↦ diagonalMass (S' i)) (hardwiredGame (coinData π seed coins) A)
      ((SubState.basis ()).matrix ⊗ₖ
        (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) j)
    ennreal_nsmul_card_cancel
    (fun coins hsep s hs v T _ ↦ by rw [coinData_setKeyIn π seed coins s v (hsep.slots s hs)])
    (fun coins hsep s hs T hT S' hS' ↦ by
      rw [nsmul_eq_mul]
      exact sum_queryWeight_purifiedHardwired_setCell_sector T () hT S' hS' _ _
        (callsOnly_keyFree_hardwiredGame_coinData π seed coins A (hsep.cells s hs) hsign) _ j)
    S hS

end instances

end leanSphincs.Quantum
