module

public import Proof.Qrom.Multi.FillH
public import Proof.Qrom.Parallel.Decouple

@[expose] public section

/-! # Densities of the two joint fills

For one fixed basis query the hidden vectors are averaged:

* **SHAKE** (`avg_changed_fillXs`): a changed cell carries some user's seed in bytes `40..72`,
  and these bytes force one seed value (`Carries.unique`). Some coordinate of `S` equals it
  with probability at most `n / 2^256`. No distinctness of seeds is used.
* **PRF** (`avg_changed_fillHs`): a changed cell is the PRF input of some user. Its bytes
  `32..50` are that user's public field, so at distinct public fields they name one user, and
  bytes `0..32` force that user's key: probability at most `2^-256`, not `n / 2^256`, and no
  distinctness of keys. At repeated public fields `fillHs` changes nothing.

A batch of `P` lanes, routed or not, has `P` times the lane density
(`avg_changed_routed_fillXs`, `avg_changed_routed_fillHs`, `avg_changed_act_fillXs`,
`avg_changed_act_fillHs`), i.e. amplitudes `2 q √(P n) / 2^128` (`hop_users`) and
`2 q √P / 2^128` (`Parallel.hop_width`). -/

namespace leanSphincs.QuantumGame.Multi.Qrom

open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Qrom QuantumGame.Qrom
open QuantumGame.Parallel QuantumGame.Parallel.Qrom
open scoped ENNReal

variable {n : ℕ}

theorem avg_zero_le {Θ : Type} [Fintype Θ] [Nonempty Θ] {f : Θ → ℝ≥0∞} (hf : ∀ t, f t = 0)
    (c : ℝ≥0∞) : avg f ≤ c :=
  avg_le fun t ↦ (hf t).trans_le zero_le

/-- **SHAKE lane density** `n / 2^256`, for every fixed table and values. -/
theorem avg_changed_fillXs (p : Profile) (v : Fin n × Option Slot → ExpansionResponse)
    (H : Digests) (X : Expansions) (i : Bool) (x : romReg Address i) :
    avg (fun S : Fin n → Seed ↦ flag (romAct H X i x ≠ romAct H (fillXs p S v X) i x)) ≤
      n * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  cases i with
  | false => exact avg_zero_le (fun S ↦ flag_false fun h ↦ h rfl) _
  | true =>
    by_cases h₀ : ∃ s, Carries (List.drop 40) 72 s x.1
    · obtain ⟨s₀, hs₀⟩ := h₀
      refine (avg_mono fun S ↦ flag_mono fun hS ↦ ?_).trans
        ((avg_flag_exists_coord_eq s₀).trans_eq (by rw [Fintype.card_fin, card_seed]))
      obtain ⟨u, hu⟩ := carries_of_fillXs_ne (ne_of_oracleEquiv_ne x hS)
      exact ⟨u, hu.unique (by omega) hs₀⟩
    · refine avg_zero_le (fun S ↦ flag_false fun hS ↦ h₀ ?_) _
      obtain ⟨u, hu⟩ := carries_of_fillXs_ne (ne_of_oracleEquiv_ne x hS)
      exact ⟨_, hu⟩

/-- A cell changed by `fillHs` is the PRF input of some user. -/
theorem prf_of_fillHs_ne {A : Fin n → Word} {k : Fin n → Seed}
    {w : Fin n × Req → DigestResponse} {H : Digests} {z : Address}
    (h : fillHs A k w H z ≠ H z) : ∃ u m, z = address (prfInput (A u) (k u) m) := by
  by_contra hc
  push Not at hc
  exact h (fillHs_of_ne hc)

/-- **PRF lane density** `2^-256`, for every fixed table, values and public fields. -/
theorem avg_changed_fillHs (A : Fin n → Word) (w : Fin n × Req → DigestResponse)
    (H : Digests) (X : Expansions) (i : Bool) (x : romReg Address i) :
    avg (fun k : Fin n → Seed ↦ flag (romAct H X i x ≠ romAct (fillHs A k w H) X i x)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  cases i with
  | true => exact avg_zero_le (fun k ↦ flag_false fun h ↦ h rfl) _
  | false =>
    by_cases hA : Function.Injective A
    · by_cases h₀ : ∃ u s m, x.1 = address (prfInput (A u) s m)
      · obtain ⟨u₀, s₀, m₀, e₀⟩ := h₀
        refine (avg_mono fun k ↦ flag_mono fun hk ↦ ?_).trans
          ((avg_coord u₀ fun s ↦ flag (s = s₀)).trans_le
            ((avg_flag_le_inv_card _ fun _ _ h h' ↦ h.trans h'.symm).trans_eq
              (by rw [card_seed])))
        obtain ⟨u, m, e⟩ := prf_of_fillHs_ne (ne_of_oracleEquiv_ne x hk)
        obtain ⟨hP, hs, -⟩ := prfInput_inj (prfInput_eq_of_address (e.symm.trans e₀))
        exact hA hP ▸ hs
      · refine avg_zero_le (fun k ↦ flag_false fun hk ↦ h₀ ?_) _
        obtain ⟨u, m, e⟩ := prf_of_fillHs_ne (ne_of_oracleEquiv_ne x hk)
        exact ⟨u, k u, m, e⟩
    · exact avg_zero_le (fun k ↦ flag_false fun h ↦ h (by rw [fillHs_of_not_injective hA])) _

variable {P : ℕ}

/-- SHAKE batch density on product slots: `P n / 2^256`. -/
theorem avg_changed_act_fillXs (p : Profile) (v : Fin n × Option Slot → ExpansionResponse)
    (H : Digests) (X : Expansions) (b : Fin P → Bool) (x : reg P (romReg Address) b) :
    avg (fun S : Fin n → Seed ↦
      flag (act P (romAct H X) b x ≠ act P (romAct H (fillXs p S v X)) b x)) ≤
      P * (n * (2 ^ 256 : ℝ≥0∞)⁻¹) :=
  avg_changed_act (romAct H X) (fun S ↦ romAct H (fillXs p S v X))
    (fun i z ↦ avg_changed_fillXs p v H X i z) b x

/-- PRF batch density on product slots: `P / 2^256`. -/
theorem avg_changed_act_fillHs (A : Fin n → Word) (w : Fin n × Req → DigestResponse)
    (H : Digests) (X : Expansions) (b : Fin P → Bool) (x : reg P (romReg Address) b) :
    avg (fun k : Fin n → Seed ↦
      flag (act P (romAct H X) b x ≠ act P (romAct (fillHs A k w H) X) b x)) ≤
      P * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  avg_changed_act (romAct H X) (fun k ↦ romAct (fillHs A k w H) X)
    (fun i z ↦ avg_changed_fillHs A w H X i z) b x

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- SHAKE batch density on coherent routed slots: `P n / 2^256`. -/
theorem avg_changed_routed_fillXs (p : Profile) (r : D ↪ Address ⊕ E) (H : Digests)
    (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    (v : Fin n × Option Slot → ExpansionResponse) (b : Fin P → Unit)
    (x : reg P (choiceReg D) b) :
    avg (fun S : Fin n → Seed ↦
      flag (routed P r H hE X xE b x ≠ routed P r H hE (fillXs p S v X) xE b x)) ≤
      P * (n * (2 ^ 256 : ℝ≥0∞)⁻¹) :=
  avg_changed_routed r H hE X xE (fun _ ↦ H) (fun S ↦ fillXs p S v X)
    (fun i z ↦ avg_changed_fillXs p v H X i z) b x

/-- PRF batch density on coherent routed slots: `P / 2^256`. -/
theorem avg_changed_routed_fillHs (A : Fin n → Word) (r : D ↪ Address ⊕ E) (H : Digests)
    (hE : E → DigestResponse) (X : Expansions) (xE : E → ExpansionResponse)
    (w : Fin n × Req → DigestResponse) (b : Fin P → Unit) (x : reg P (choiceReg D) b) :
    avg (fun k : Fin n → Seed ↦
      flag (routed P r H hE X xE b x ≠ routed P r (fillHs A k w H) hE X xE b x)) ≤
      P * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  avg_changed_routed r H hE X xE (fun k ↦ fillHs A k w H) (fun _ ↦ X)
    (fun i z ↦ avg_changed_fillHs A w H X i z) b x

/-- The SHAKE hop amplitude: `2 q √(P n) / 2^128`. -/
theorem hop_users (q P n : ℕ) :
    2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * (n * (2 ^ 256 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ) =
      2 * q * ((P : ℝ≥0∞) * n) ^ (2⁻¹ : ℝ) / 2 ^ 128 := by
  rw [← mul_assoc, ← Nat.cast_mul, hop_width, Nat.cast_mul]

end leanSphincs.QuantumGame.Multi.Qrom
