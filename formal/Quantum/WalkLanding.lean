module

public import Quantum.DigestLanding
public import Quantum.HonestQueries

@[expose] public section

/-!
# The landing of a randomizer walk

Slice S5 of `quantum-security/qrpm-design.md` (§3.1, §3.5, §3.8), part 4: a walk of uniform
attempts lands uniformly, and `signatureLimit` walks disclose the certificate's mean price.

The signer's landing for a message is read off the digest cells of its randomizer walk: from
`R_0`, the attempts `R_0, R_0 + 1, …` are hashed until one lands in the kept subtree, up to
`digestAttemptLimit` of them (`SeededHashes.walkSearch`, `Quantum/HonestValues.lean`). The
coverage charge of §3.8 is one expectation over the whole honest table (decided 2026-12-10),
so what it needs is the mean, over uniform attempt values, of the price of what the walks
disclose. This file computes that mean on streams of attempts; that the table's digest cells
are such a stream is a later part.

* **The walk on a stream.** `walkLanding landingOf attempts`: the first attempt of the finite
  stream `attempts : Fin limit → Attempt` at which `landingOf` lands, with its landing;
  `walkValue`, the landing alone (`walkValue_cons`). `attemptLanding`: the kept landing a hash
  output selects, when its index is kept (`attemptLanding_eq_some_iff`); `walkSearch_eq`,
  `landing_eq`: the signer's walk is the walk on the stream of its digest outputs, and
  `index_eq_of_attemptLanding` reads the signature's index and leaves off the landing.
* **The walk lands uniformly.** `card_filter_walkValue_eq_some`: when every landing is the
  image of `hit` attempt values, the streams whose walk lands at a given landing number
  `walkFiber hit miss total limit`, whatever the landing (`hit · total^(limit - 1)` of them land
  at the first attempt, `miss` times the count for the shorter stream land later);
  `card_filter_walkValue_eq`, the count does not depend on the landing.
* **Padding the failed walks.** `disclosedSome landings`: the disclosures of a stream of
  optional landings, a failed walk disclosing nothing; it is below the disclosures of the
  stream padded with any landings (`disclosedSome_subset_disclosed_pad`,
  `price_disclosedSome_le`), and a uniform padding of a map uniform on `some` is uniform
  (`exists_equalFibers_getD`), so the mean price of the disclosures of `n` walks is at most
  the mean price of `n` uniform landings, `expectedPrice` of `Quantum/CoverageCount.lean`
  (`mean_price_disclosed_pad`, `mean_price_disclosedSome_le`).
* **The signer's walks.** `mean_price_signerWalks_le`: over uniform streams of
  `digestAttemptLimit` hash outputs for each of `signatureLimit` messages, the mean price of
  the disclosures of the walks' landings, embedded in all indices, is at most the coverage
  probability of `Quantum/CoverageCertificate.lean`.

**Status.** This file counts streams of attempts: no security bound is stated. No theorem
concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open leanSphincs.Concrete (blockIndex digestValue_mod)

namespace leanSphincs.Quantum

/-! ## Equal fibers, continued -/

section fibers

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A map with equal fibers covers its codomain `c` times. -/
theorem EqualFibers.card_mul {f : A → B} {c : ℕ} (hf : EqualFibers f c) :
    c * Fintype.card B = Fintype.card A := by
  rw [← card_univ (α := A),
    card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ ↦ mem_univ _,
    sum_congr rfl fun b _ ↦ hf b, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- A sum through a map with equal fibers. -/
theorem EqualFibers.sum_comp {M : Type*} [AddCommMonoid M] {f : A → B} {c : ℕ}
    (hf : EqualFibers f c) (φ : B → M) : ∑ a, φ (f a) = c • ∑ b, φ b := by
  rw [← sum_fiberwise univ f fun a ↦ φ (f a), smul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2], sum_const, hf b]

/-- Equal fibers, coordinate by coordinate over `Fin n`. -/
theorem EqualFibers.pi {f : A → B} {c : ℕ} (hf : EqualFibers f c) (n : ℕ) :
    EqualFibers (fun q : Fin n → A ↦ f ∘ q) (c ^ n) := by
  intro b
  have h : (univ.filter fun q : Fin n → A ↦ f ∘ q = b) =
      Fintype.piFinset fun j ↦ univ.filter fun a ↦ f a = b j := by
    ext q
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
      Function.comp_apply]
  rw [h, Fintype.card_piFinset, prod_congr rfl fun j _ ↦ hf (b j), prod_const, card_univ,
    Fintype.card_fin]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A uniform padding of a map uniform on `some` is uniform**: when the fibers of `f` at the
`some` values are equal, the fibers of `(a, v) ↦ (f a).getD v` are equal. -/
theorem exists_equalFibers_getD (f : A → Option V)
    (hunif : ∀ v v', #(univ.filter fun a ↦ f a = some v) =
      #(univ.filter fun a ↦ f a = some v')) :
    ∃ c, EqualFibers (fun q : A × V ↦ (f q.1).getD q.2) c := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun v ↦ hV.elim v⟩
  obtain ⟨v₀⟩ := hV
  refine ⟨#(univ.filter fun a ↦ f a = some v₀) * Fintype.card V +
    #(univ.filter fun a ↦ f a = none), fun v ↦ ?_⟩
  have hsplit : (univ.filter fun q : A × V ↦ (f q.1).getD q.2 = v) =
      (univ.filter fun a ↦ f a = some v) ×ˢ univ ∪
        (univ.filter fun a ↦ f a = none) ×ˢ {v} := by
    ext ⟨a, u⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, mem_singleton]
    cases f a <;> simp
  have hdisj : Disjoint ((univ.filter fun a ↦ f a = some v) ×ˢ univ)
      ((univ.filter fun a ↦ f a = none) ×ˢ {v}) := by
    rw [disjoint_left]
    rintro ⟨a, u⟩ ha hb
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true, mem_singleton] at ha hb
    rw [ha] at hb
    exact Option.some_ne_none v hb.1
  rw [hsplit, card_union_of_disjoint hdisj, card_product, card_product, card_univ,
    card_singleton, mul_one, hunif v v₀]

end fibers

/-! ## Padding the failed walks -/

section padding

variable {I K F : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype F]
  [DecidableEq F]

/-- A stream of optional landings, padded with a stream of landings where it has none. -/
def pad {n : ℕ} (landings : Fin n → Option (Landing I K F)) (padding : Fin n → Landing I K F) :
    Fin n → Landing I K F :=
  fun j ↦ (landings j).getD (padding j)

/-- The disclosures of a stream of optional landings: a failed walk discloses nothing. -/
def disclosedSome {n : ℕ} (landings : Fin n → Option (Landing I K F)) : Disclosures I K F :=
  fun idx κ ↦ univ.biUnion fun j ↦
    (landings j).elim ∅ fun v ↦ if v.1 = idx then {v.2 κ} else ∅

theorem mem_disclosedSome {n : ℕ} (landings : Fin n → Option (Landing I K F)) (idx : I) (κ : K)
    (leaf : F) :
    leaf ∈ disclosedSome landings idx κ ↔
      ∃ j v, landings j = some v ∧ v.1 = idx ∧ v.2 κ = leaf := by
  simp only [disclosedSome, mem_biUnion, mem_univ, true_and]
  refine exists_congr fun j ↦ ?_
  cases landings j with
  | none => simp
  | some v =>
    simp only [Option.elim_some, Option.some.injEq, exists_eq_left']
    by_cases hv : v.1 = idx
    · rw [ite_eq_left hv, mem_singleton]
      exact ⟨fun h ↦ ⟨hv, h.symm⟩, fun h ↦ h.2.symm⟩
    · rw [ite_eq_right hv]
      simp [hv]

/-- The disclosures of a stream of optional landings are below those of any padding of it. -/
theorem disclosedSome_subset_disclosed_pad {n : ℕ} (landings : Fin n → Option (Landing I K F))
    (padding : Fin n → Landing I K F) (idx : I) (κ : K) :
    disclosedSome landings idx κ ⊆ disclosed (pad landings padding) idx κ := by
  intro leaf hleaf
  obtain ⟨j, v, hj, hidx, hleaf⟩ := (mem_disclosedSome landings idx κ leaf).1 hleaf
  simp only [disclosed, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨j, by simp [pad, hj, hidx], by simp [pad, hj, hleaf]⟩

theorem price_disclosedSome_le {n : ℕ} (landings : Fin n → Option (Landing I K F))
    (padding : Fin n → Landing I K F) :
    price (disclosedSome landings) ≤ price (disclosed (pad landings padding)) := by
  unfold price
  gcongr
  exact_mod_cast coveredCount_mono (disclosedSome_subset_disclosed_pad landings padding)

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The value of a map into optional landings at an attempt, padded with a landing. -/
def padValue (f : A → Option (Landing I K F)) (q : A × Landing I K F) : Landing I K F :=
  (f q.1).getD q.2

/-- **The mean price of the padded streams**: a map uniform on `some`, padded uniformly, gives
uniform landings, whose mean price is `expectedPrice`. -/
theorem mean_price_disclosed_pad [Nonempty A] [Nonempty (Landing I K F)]
    (f : A → Option (Landing I K F))
    (hunif : ∀ v v', #(univ.filter fun a ↦ f a = some v) =
      #(univ.filter fun a ↦ f a = some v'))
    (n : ℕ) :
    (∑ q : Fin n → A × Landing I K F, price (disclosed (padValue f ∘ q))) /
      Fintype.card (Fin n → A × Landing I K F) = expectedPrice I K F n := by
  obtain ⟨c, hc⟩ := exists_equalFibers_getD f hunif
  have hsum : ∑ q : Fin n → A × Landing I K F, price (disclosed (padValue f ∘ q)) =
      c ^ n • ∑ d, price (disclosed d) :=
    (hc.pi n).sum_comp fun d ↦ price (disclosed d)
  have hcard := hc.card_mul
  have hV : ((Fintype.card I : ℚ) * Fintype.card F ^ Fintype.card K) =
      Fintype.card (Landing I K F) := by
    rw [Fintype.card_prod, Fintype.card_fun]
    push_cast
    rfl
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, zero_mul] at hcard
      exact absurd hcard.symm Fintype.card_ne_zero
    · exact h
  rw [expectedPrice, hV, hsum, Fintype.card_fun, Fintype.card_fin, ← hcard, nsmul_eq_mul]
  push_cast
  rw [mul_pow, mul_div_mul_left _ _ (by positivity)]

/-- **The mean price of the disclosures of `n` walks** whose landings are uniform on `some` is at
most the mean price of `n` uniform landings. -/
theorem mean_price_disclosedSome_le [Nonempty A] [Nonempty (Landing I K F)]
    (f : A → Option (Landing I K F))
    (hunif : ∀ v v', #(univ.filter fun a ↦ f a = some v) =
      #(univ.filter fun a ↦ f a = some v'))
    (n : ℕ) :
    (∑ a : Fin n → A, price (disclosedSome (f ∘ a))) / Fintype.card (Fin n → A) ≤
      expectedPrice I K F n := by
  rw [← mean_price_disclosed_pad f hunif n]
  have hA : (0 : ℚ) < Fintype.card (Fin n → A) := by positivity
  have hV : (0 : ℚ) < Fintype.card (Fin n → Landing I K F) := by positivity
  have hstep : ∀ a : Fin n → A,
      price (disclosedSome (f ∘ a)) * Fintype.card (Fin n → Landing I K F) ≤
        ∑ p : Fin n → Landing I K F, price (disclosed (pad (f ∘ a) p)) := by
    intro a
    have h := card_nsmul_le_sum univ (fun p ↦ price (disclosed (pad (f ∘ a) p)))
      (price (disclosedSome (f ∘ a))) fun p _ ↦ price_disclosedSome_le (f ∘ a) p
    rw [card_univ, nsmul_eq_mul, mul_comm] at h
    exact h
  have hprod : ∑ a : Fin n → A, ∑ p : Fin n → Landing I K F,
      price (disclosed (pad (f ∘ a) p)) =
        ∑ q : Fin n → A × Landing I K F, price (disclosed (padValue f ∘ q)) := by
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A)
      fun _ ↦ Landing I K F) fun x ↦ price (disclosed (pad (f ∘ x.1) x.2))).symm
  have hcard : (Fintype.card (Fin n → A × Landing I K F) : ℚ) =
      Fintype.card (Fin n → A) * Fintype.card (Fin n → Landing I K F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [← hprod, hcard, div_le_div_iff₀ hA (by positivity)]
  calc (∑ a : Fin n → A, price (disclosedSome (f ∘ a))) *
        (Fintype.card (Fin n → A) * Fintype.card (Fin n → Landing I K F))
      = (∑ a : Fin n → A, price (disclosedSome (f ∘ a)) *
          Fintype.card (Fin n → Landing I K F)) * Fintype.card (Fin n → A) := by
        simp only [sum_mul]
        exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ (∑ a : Fin n → A, ∑ p : Fin n → Landing I K F, price (disclosed (pad (f ∘ a) p))) *
          Fintype.card (Fin n → A) :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun a _ ↦ hstep a) hA.le

end padding

/-! ## The walk on a stream -/

section walk

variable {Attempt V : Type*} [Fintype Attempt] [DecidableEq Attempt] [Fintype V] [DecidableEq V]

/-- **The walk on a finite stream of attempts**: the first attempt at which `landingOf` lands,
with its landing; none when no attempt lands. -/
def walkLanding (landingOf : Attempt → Option V) :
    {limit : ℕ} → (Fin limit → Attempt) → Option (Fin limit × V)
  | 0, _ => none
  | _ + 1, attempts =>
    match landingOf (attempts 0) with
    | some v => some (0, v)
    | none => (walkLanding landingOf (Fin.tail attempts)).map (Prod.map Fin.succ id)

/-- The landing of the walk alone. -/
def walkValue (landingOf : Attempt → Option V) {limit : ℕ} (attempts : Fin limit → Attempt) :
    Option V :=
  (walkLanding landingOf attempts).map Prod.snd

theorem walkLanding_zero (landingOf : Attempt → Option V) (attempts : Fin 0 → Attempt) :
    walkLanding landingOf attempts = none :=
  rfl

theorem walkLanding_cons (landingOf : Attempt → Option V) {limit : ℕ} (first : Attempt)
    (rest : Fin limit → Attempt) :
    walkLanding landingOf (Fin.cons first rest) =
      match landingOf first with
      | some v => some (0, v)
      | none => (walkLanding landingOf rest).map (Prod.map Fin.succ id) := by
  rw [walkLanding, Fin.cons_zero, Fin.tail_cons]

/-- The walk lands at the first attempt if it lands there, else as the walk on the rest. -/
theorem walkValue_cons (landingOf : Attempt → Option V) {limit : ℕ} (first : Attempt)
    (rest : Fin limit → Attempt) :
    walkValue landingOf (Fin.cons first rest) =
      (landingOf first).or (walkValue landingOf rest) := by
  unfold walkValue
  rw [walkLanding_cons]
  cases landingOf first with
  | none =>
    rw [Option.none_or, Option.map_map]
    rfl
  | some v => rfl

/-- The number of streams of `limit` attempts whose walk lands at a given landing, when `hit`
attempt values land there, `miss` land nowhere and there are `total` attempt values. -/
def walkFiber (hit miss total : ℕ) : ℕ → ℕ
  | 0 => 0
  | limit + 1 => hit * total ^ limit + miss * walkFiber hit miss total limit

/-- **The walk lands uniformly**: when every landing is the image of `hit` attempt values, the
streams whose walk lands at a given landing number `walkFiber`, whatever the landing. -/
theorem card_filter_walkValue_eq_some (landingOf : Attempt → Option V) {hit : ℕ}
    (hhit : ∀ v, #(univ.filter fun a ↦ landingOf a = some v) = hit) (v : V) :
    ∀ limit : ℕ,
      #(univ.filter fun attempts : Fin limit → Attempt ↦
        walkValue landingOf attempts = some v) =
      walkFiber hit #(univ.filter fun a ↦ landingOf a = none) (Fintype.card Attempt) limit
  | 0 => by
    rw [walkFiber, card_eq_zero, filter_eq_empty_iff]
    intro attempts _
    simp [walkValue, walkLanding_zero]
  | limit + 1 => by
    have ih := card_filter_walkValue_eq_some landingOf hhit v limit
    rw [walkFiber, ← ih, ← hhit v]
    have hsplit : (univ.filter fun p : Attempt × (Fin limit → Attempt) ↦
        walkValue landingOf (Fin.cons p.1 p.2) = some v) =
          (univ.filter fun a ↦ landingOf a = some v) ×ˢ univ ∪
            (univ.filter fun a ↦ landingOf a = none) ×ˢ
              (univ.filter fun rest : Fin limit → Attempt ↦
                walkValue landingOf rest = some v) := by
      ext ⟨first, rest⟩
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, walkValue_cons]
      cases landingOf first <;> simp
    have hdisj : Disjoint ((univ.filter fun a ↦ landingOf a = some v) ×ˢ univ)
        ((univ.filter fun a ↦ landingOf a = none) ×ˢ
          (univ.filter fun rest : Fin limit → Attempt ↦ walkValue landingOf rest = some v)) := by
      rw [disjoint_left]
      rintro ⟨first, rest⟩ ha hb
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at ha hb
      rw [ha] at hb
      exact Option.some_ne_none v hb.1
    have hcard : #(univ.filter fun attempts : Fin (limit + 1) → Attempt ↦
        walkValue landingOf attempts = some v) =
          #(univ.filter fun p : Attempt × (Fin limit → Attempt) ↦
            walkValue landingOf (Fin.cons p.1 p.2) = some v) := by
      refine card_equiv (Fin.consEquiv fun _ ↦ Attempt).symm fun attempts ↦ ?_
      simp only [mem_filter, mem_univ, true_and]
      rw [show (Fin.consEquiv fun _ ↦ Attempt).symm attempts = (attempts 0, Fin.tail attempts)
        from rfl, Fin.cons_self_tail]
    rw [hcard, hsplit, card_union_of_disjoint hdisj, card_product, card_product, card_univ,
      Fintype.card_fun, Fintype.card_fin]

/-- The count of the streams landing at a landing does not depend on the landing. -/
theorem card_filter_walkValue_eq (landingOf : Attempt → Option V) {hit : ℕ}
    (hhit : ∀ v, #(univ.filter fun a ↦ landingOf a = some v) = hit) {limit : ℕ} (v v' : V) :
    #(univ.filter fun attempts : Fin limit → Attempt ↦
      walkValue landingOf attempts = some v) =
    #(univ.filter fun attempts : Fin limit → Attempt ↦
      walkValue landingOf attempts = some v') := by
  rw [card_filter_walkValue_eq_some landingOf hhit v,
    card_filter_walkValue_eq_some landingOf hhit v']

end walk

/-! ## The signer's walk -/

variable [Params]

/-- **The kept landing an attempt's output selects**, when its index is kept: the index as an
index of the kept subtree, with the output's FORS leaves. -/
def attemptLanding (first : HashOutput) :
    Option (Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :=
  if h : Landed (blockIndex first) then
    some (⟨(blockIndex first).val, (landed_iff _).1 h⟩, (outputLanding first).2)
  else none

theorem attemptLanding_eq_some_iff (first : HashOutput)
    (v : Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :
    attemptLanding first = some v ↔ outputLanding first = (keptIndex v.1, v.2) := by
  unfold attemptLanding
  by_cases h : Landed (blockIndex first)
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      exact Prod.ext (Fin.ext rfl) rfl
    · intro hv
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
      refine Prod.ext (Fin.ext ?_) h2
      show (outputLanding first).1.val = v.1.val
      rw [h1]
      rfl
  · rw [dite_eq_right h]
    constructor
    · exact fun h' ↦ (Option.some_ne_none v h'.symm).elim
    · intro hv
      refine absurd ((landed_iff _).2 ?_) h
      show (outputLanding first).1.val < 2 ^ subtreeHeight
      rw [hv]
      exact v.1.isLt

/-- Every kept landing is the image of `2^outputFreeBits` hash outputs. -/
theorem card_filter_attemptLanding_eq_some (v : Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :
    #(univ.filter fun first : HashOutput ↦ attemptLanding first = some v) =
      2 ^ outputFreeBits := by
  rw [filter_congr fun first _ ↦ attemptLanding_eq_some_iff first v]
  exact equalFibers_outputLanding _

/-- The digest of one call is the output cut to the digest's bits. -/
theorem truncateMessageDigest_const (first : HashOutput) :
    truncateMessageDigest (fun _ ↦ first) = BitVec.ofNat messageDigestBits first.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateMessageDigest, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 messageDigestBits_le_hashOutputBits),
    digestValue_mod]

namespace SeededHashes

variable (L : SeededHashes)

/-- An attempt's index is the index of its landing. -/
theorem attemptIndex_eq (message : Message) (randomness : Randomness) :
    L.attemptIndex message randomness =
      (attemptLanding (L.digestOutput message randomness)).map fun v ↦ keptIndex v.1 := by
  rw [attemptIndex, attemptLanding]
  by_cases h : Landed (blockIndex (L.digestOutput message randomness))
  · rw [ite_eq_left h, dite_eq_left h, Option.map_some]
    rfl
  · rw [ite_eq_right h, dite_eq_right h, Option.map_none]

/-- **The signer's walk is the walk on the stream of its digest outputs**: at the attempts
`randomness, randomness + 1, …`, with the index of the landing. -/
theorem walkSearch_eq (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness),
      L.walkSearch message attempts randomness =
        (walkLanding attemptLanding fun i : Fin attempts ↦
            L.digestOutput message (randomness + BitVec.ofNat digestBits i.val)).map
          fun p ↦ (randomness + BitVec.ofNat digestBits p.1.val, keptIndex p.2.1)
  | 0, _ => rfl
  | attempts + 1, randomness => by
    rw [walkSearch, attemptIndex_eq]
    have hcons : (fun i : Fin (attempts + 1) ↦
        L.digestOutput message (randomness + BitVec.ofNat digestBits i.val)) =
          Fin.cons (L.digestOutput message randomness) fun i : Fin attempts ↦
            L.digestOutput message (randomness + 1 + BitVec.ofNat digestBits i.val) := by
      refine funext fun i ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp
      · rw [Fin.cons_succ, Fin.val_succ, BitVec.ofNat_add,
          show BitVec.ofNat digestBits 1 = 1 from rfl, add_comm (BitVec.ofNat _ _) 1, ← add_assoc]
    rw [hcons, walkLanding_cons]
    cases attemptLanding (L.digestOutput message randomness) with
    | some v => simp
    | none =>
      simp only [Option.map_none, Option.map_map]
      rw [walkSearch_eq message attempts (randomness + 1)]
      congr 1
      funext ⟨i, w⟩
      simp only [Function.comp_apply, Prod.map, id_eq, Fin.val_succ, BitVec.ofNat_add]
      rw [show BitVec.ofNat digestBits 1 = 1 from rfl, add_comm (BitVec.ofNat _ _) 1, add_assoc]

/-- **The signer's landing is the walk on the stream of its digest outputs** from `R_0`. -/
theorem landing_eq (message : Message) :
    L.landing message =
      (walkLanding attemptLanding fun i : Fin digestAttemptLimit ↦
          L.digestOutput message (L.walkStart message + BitVec.ofNat digestBits i.val)).map
        fun p ↦ (L.walkStart message + BitVec.ofNat digestBits p.1.val, keptIndex p.2.1) :=
  L.walkSearch_eq message digestAttemptLimit (L.walkStart message)

/-- The index and the FORS leaves of a landed attempt are those of its landing. -/
theorem index_eq_of_attemptLanding {message : Message} {randomness : Randomness}
    {v : Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf}
    (h : attemptLanding (L.digestOutput message randomness) = some v) :
    L.index message randomness = keptIndex v.1 ∧ L.leaves message randomness = v.2 := by
  rw [attemptLanding_eq_some_iff] at h
  rw [index, leaves, messageDigest, truncateMessageDigest_const]
  exact Prod.ext_iff.1 h

end SeededHashes

/-- **The mean price of the signer's walks**: over uniform streams of `digestAttemptLimit` hash
outputs for each of `signatureLimit` messages, the mean price of the disclosures of the walks'
landings, embedded in all indices, is at most the coverage probability of the key. -/
theorem mean_price_signerWalks_le :
    (∑ streams : Fin signatureLimit → Fin digestAttemptLimit → HashOutput,
        price (keptDisclosures (disclosedSome fun j ↦ walkValue attemptLanding (streams j)))) /
      Fintype.card (Fin signatureLimit → Fin digestAttemptLimit → HashOutput) ≤
      coverageProbability := by
  have hunif := fun v v' ↦ card_filter_walkValue_eq attemptLanding
    card_filter_attemptLanding_eq_some (limit := digestAttemptLimit) v v'
  have : Nonempty (Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :=
    ⟨(⟨0, Nat.two_pow_pos _⟩, fun _ ↦ ⟨0, Nat.two_pow_pos _⟩)⟩
  have h := mean_price_disclosedSome_le (walkValue attemptLanding) hunif signatureLimit
  rw [coverageProbability_eq_expectedPrice]
  simp only [price_keptDisclosures]
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end leanSphincs.Quantum
