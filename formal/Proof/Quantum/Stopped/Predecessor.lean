module

public import Proof.Quantum.Stopped.Kept
public import Proof.Quantum.Stopped.Resample
public import Proof.Quantum.Stopped.Runtime
public import Proof.Quantum.Stopped.View

/-!
# The predecessor of the accepted input

A stopped scan over consecutive base addresses reads every cell up to the first landing, so the
predecessor (in `Base`, cyclically) of the accepted input was itself read and rejected unless the
scan landed immediately (`window_pred_rejected`). Hence the event "the scan accepts and the
predecessor of its accepted input lands" is exactly "the base cell lands and the predecessor of
the base lands" (`predLands_iff`), whatever background the transcript is programmed over.

On a fresh uniform table the predecessor of the accepted input therefore lands with probability
`p²`, not `p`, where `p = 1 - miss hit` is the landing probability of one cell; this is exact for
every positive window length, exhaustion included (`avg_predLands`, `avg_predLands_program`,
`Engine.avg_predLands`). With `p = 1/1024` this is `1/1024²` (`avg_predLands_standard`), in particular for the
standard key's landed hit (`avg_predLands_landed_standard`).
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.Predecessor

open scoped ENNReal

variable {D Y V : Type}

/-- The transcript accepts the input at base `c`, and the input at base `c - 1` lands in `g`. -/
def PredLands (addr : Base → D) (hit : Y → Bool) (tr : List (D × Y)) (g : D → Y) : Prop :=
  ∃ c y, accepted hit tr = some (addr c, y) ∧ hit (g (addr (c - 1))) = true

section Iff

variable {addr : Base → D} (haddr : Function.Injective addr) (hit : Y → Bool) (f : D → Y)
  (b : Base)

include haddr in
theorem addr_pred_ne : addr (b - 1) ≠ addr b := fun h ↦
  absurd (sub_eq_self.1 (haddr h)) (by decide)

variable [DecidableEq D]

include haddr in
/-- **Only immediate success lets the predecessor land.** Over any background `g`, the scan
accepts and the predecessor of its accepted input lands in the programmed table iff the base cell
lands and the predecessor of the base lands in `g`. -/
theorem predLands_iff (g : D → Y) {L : ℕ} (hL : 0 < L) :
    PredLands addr hit (grindR hit f (window addr b L))
        (program (grindR hit f (window addr b L)) g) ↔
      hit (f (addr b)) = true ∧ hit (g (addr (b - 1))) = true := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  cases h0 : hit (f (addr b))
  · simp only [Bool.false_eq_true, false_and, iff_false]
    rintro ⟨c, y, hacc, hc⟩
    obtain ⟨pre, suf, hds, hpre, hd, -⟩ := (accepted_grindR_eq_some_iff hit f _ _).1 hacc
    simp only at hds hd
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre', x, rfl⟩
    · rw [window_succ, List.nil_append, List.cons.injEq] at hds
      rw [← hds.1, h0] at hd
      exact Bool.false_ne_true hd
    · have hx : (window addr b (n + 1))[pre'.length]? = some x := by rw [hds]; simp
      have hc' : (window addr b (n + 1))[pre'.length + 1]? = some (addr c) := by
        rw [hds]; simp
      obtain ⟨_, hx⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨_, hc'⟩ := List.getElem?_eq_some_iff.1 hc'
      rw [getElem_window] at hx hc'
      have hcb : c - 1 = b + BitVec.ofNat 160 pre'.length := by
        rw [← haddr hc', BitVec.ofNat_add, ← add_assoc]
        exact add_sub_cancel_right _ _
      have hxpre : x ∈ pre'.concat x := by simp
      have hkey : x ∈ (grindR hit f (window addr b (n + 1))).map Prod.fst := by
        rw [hds, grindR_land hit f hpre hd, List.map_map]
        exact List.mem_map.2 ⟨x, List.mem_append_left _ hxpre, rfl⟩
      rw [hcb, hx, program_grindR_of_mem hit f hkey, hpre x hxpre] at hc
      exact Bool.false_ne_true hc
  · have htr : grindR hit f (window addr b (n + 1)) = [(addr b, f (addr b))] := by
      rw [window_succ, grindR_cons_of_hit hit f h0]
    have hp : program [(addr b, f (addr b))] g (addr (b - 1)) = g (addr (b - 1)) := by
      rw [program_cons, ite_eq_right (addr_pred_ne haddr b), program_nil]
    rw [htr]
    simp only [PredLands, accepted, h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨c, y, ⟨hbc, -⟩, hc⟩
      rw [← haddr hbc, hp] at hc
      exact hc
    · exact fun h ↦ ⟨b, _, ⟨rfl, rfl⟩, hp ▸ h⟩

include haddr in
/-- In the actual table the event is "the base cell and its predecessor both land". -/
theorem predLands_self_iff {L : ℕ} (hL : 0 < L) :
    PredLands addr hit (grindR hit f (window addr b L)) f ↔
      hit (f (addr b)) = true ∧ hit (f (addr (b - 1))) = true := by
  have := predLands_iff haddr hit f b f hL
  rwa [program_grindR_self] at this

end Iff

section Law

variable [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]

/-- One fresh cell lands with probability `1 - miss hit`. -/
theorem avg_hit_at (hit : Y → Bool) (a : D) :
    avg (fun f : D → Y ↦ if hit (f a) then 1 else 0) = 1 - miss hit := by
  rw [avg_update a, one_sub_miss]
  exact avg_congr fun y ↦ by simp only [Function.update_self, avg_const]

variable {addr : Base → D} (haddr : Function.Injective addr) (hit : Y → Bool) (b : Base)
  {L : ℕ} (hL : 0 < L)

open Classical in
include haddr hL in
/-- **Joint predecessor law on the programmed table.** The fresh scan is laid over an independent
uniform tail `u`; the predecessor of the accepted input lands with probability `p²`. -/
theorem avg_predLands_program :
    avg (fun f ↦ avg fun u ↦
      if PredLands addr hit (grindR hit f (window addr b L))
          (program (grindR hit f (window addr b L)) u) then 1 else 0) =
      (1 - miss hit) ^ 2 := by
  have h : ∀ f u : D → Y,
      (if PredLands addr hit (grindR hit f (window addr b L))
          (program (grindR hit f (window addr b L)) u) then (1 : ℝ≥0∞) else 0) =
        (if hit (f (addr b)) then 1 else 0) * if hit (u (addr (b - 1))) then 1 else 0 := by
    intro f u
    rw [if_congr (predLands_iff haddr hit f b u hL) rfl rfl]
    cases hit (f (addr b)) <;> cases hit (u (addr (b - 1))) <;> simp
  simp only [h, avg_mul, avg_hit_at, mul_comm _ (1 - miss hit)]
  rw [sq]

open Classical in
include haddr hL in
/-- **Joint predecessor law on the actual table.** On a fresh uniform table, the scan accepts and
the predecessor of the accepted input lands with probability exactly `p²`; only immediate success
permits it. -/
theorem avg_predLands :
    avg (fun f ↦ if PredLands addr hit (grindR hit f (window addr b L)) f then 1 else 0) =
      (1 - miss hit) ^ 2 := by
  rw [avg_grindR_program hit (window addr b L)
    fun tr f ↦ if PredLands addr hit tr f then 1 else 0]
  exact avg_predLands_program haddr hit b hL

/-- Landing probability `1/1024` gives joint predecessor probability `1/1024²`. -/
theorem one_sub_sq_standard {m : ℝ≥0∞} (hm : m = 1023 / 1024) : (1 - m) ^ 2 = 1 / 1024 ^ 2 := by
  have h : 1 - m = 1 / 1024 := by
    refine ENNReal.sub_eq_of_eq_add (hm ▸ ENNReal.div_ne_top (by simp) (by simp)) ?_
    rw [hm, ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 1023 = 1024 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  rw [h, one_div, one_div, ENNReal.inv_pow]

open Classical in
include haddr hL in
/-- Standard landing probability `p = 1/1024`: the predecessor lands with probability `1/1024²`. -/
theorem avg_predLands_standard (hm : miss hit = 1023 / 1024) :
    avg (fun f ↦ if PredLands addr hit (grindR hit f (window addr b L)) f then 1 else 0) =
      1 / 1024 ^ 2 := by
  rw [avg_predLands haddr hit b hL, one_sub_sq_standard hm]

end Law

section Standard

open leanSphincs.Security

attribute [local instance] standardUsersKey

open Classical in
/-- Standard key: the predecessor of the accepted input lands with probability `1/1024²`. -/
theorem avg_predLands_landed_standard [Fintype D] [DecidableEq D] {addr : Base → D}
    (haddr : Function.Injective addr) (b : Base) {L : ℕ} (hL : 0 < L) :
    avg (fun f : D → HashOutput ↦
      if PredLands addr landedHit (grindR landedHit f (window addr b L)) f then 1 else 0) =
      1 / 1024 ^ 2 :=
  avg_predLands_standard haddr landedHit b hL miss_landedHit_standard

end Standard

theorem limit_pos : ∀ p, 0 < limit p
  | .standard => by simp [limit]
  | .automated => by simp [limit]

open Classical in
/-- **Fresh runtime scan.** For a fresh base and a fresh uniform table, the scan accepts and the
predecessor of its accepted input lands with probability `p²`. -/
theorem Engine.avg_predLands [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]
    (e : Engine D Y V) (m : Req) (haddr : Function.Injective (e.addr m)) :
    avg (fun b ↦ avg fun f ↦
      if PredLands (e.addr m) e.hit (e.scan m b f).trials f then 1 else 0) =
      (1 - miss e.hit) ^ 2 := by
  refine (avg_congr fun b ↦ ?_).trans (avg_const _)
  exact Predecessor.avg_predLands haddr e.hit b (limit_pos e.profile)

end leanSphincs.QuantumGame.Stopped.Predecessor
