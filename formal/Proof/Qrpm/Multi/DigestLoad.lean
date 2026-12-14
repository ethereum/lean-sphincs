module

public import Proof.Qrpm.Assembly.LoadRoot
public import Proof.Qrpm.Assembly.GraphLabels

@[expose] public section

/-!
# Global rate injection and cap load sixteen of the digest labels of all users

The digest labels of `n` users are `GLab n = Fin n × Lab` (`n · 2^432` labels). User `i` hashes
label `(m, b)` at the input `hmIn (P i) (root i) (m, b)` (zero capacity), with `P i` its public
word and `root i` its root, both fixed before the transformed coordinates `(π, k, k')` are averaged.

* `gIn_injective`: for distinct public words the inputs of all labels of all users are distinct:
  the one-block `H_msg` inputs carry the public word at bytes `[18, 36)`.
* `DigestLoad16`: the middle rates of all labels are distinct and at most sixteen labels of all
  users share an `h` cell. It is a condition on the reference coordinates only.
* `avg_not_digestLoad16_le`: for every `k` it fails for at most `D₀² / |X| + D₀^17 / |Z|^16` of
  `(π, k')`, `D₀ = n · 2^432`; `avg_not_digestLoad16_keys_le` over a uniform joint key, with the
  numbers `n² 2^-224 + n^17 2^-848` (`digestCost`), at most `2^-144 + 2^-168` for `n ≤ 2^40`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Model Spec Private QuantumBridge Keccak

/-- **The digest labels of all users.** -/
abbrev GLab (n : ℕ) : Type := Fin n × Lab

theorem card_glab (n : ℕ) : (Fintype.card (GLab n) : ℝ≥0∞) = n * 2 ^ 432 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_lab, Fintype.card_fin]

/-- **The permutation input of a global label**: its owner's `H_msg` input. -/
def gIn {n : ℕ} (P root : Fin n → Bytes) (z : GLab n) : X × Z := hmIn (P z.1) (root z.1) z.2

/-- The public word sits at bytes `[18, 36)` of an `H_msg` address. -/
theorem addr_param {P root : Bytes} (hP : P.length = N) (m : Req) (b : Stopped.Base) :
    ((Stopped.addr P root m b).drop 18).take 18 = P := by
  rw [Stopped.addr, Quantum.Windows.hmsgInput, List.append_assoc, List.append_assoc,
    List.append_assoc, List.drop_left' (Stopped.length_be_word _)]
  exact List.take_left' hP

theorem gIn_snd {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (z : GLab n) : (gIn P root z).2 = 0 :=
  hmIn_snd (hP z.1) (hr z.1) z.2

/-- **Distinct users' labels have distinct inputs** when the public words are distinct. -/
theorem gIn_injective {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) :
    Function.Injective (gIn P root) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hl (l : Fin n) (c : Lab) : (Stopped.addr (P l) (root l) c.1 c.2).length < 136 := by
    rw [Stopped.length_addr (hP l) (hr l)]
    norm_num
  have h1 := keccakStateEquiv.injective h
  rw [Quantum.Layout.firstInput_inj] at h1
  have h2 := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) (hl i a) (hl j b) h1).1
  have hij : i = j := by
    refine hinj ?_
    have e := congrArg (fun l : Bytes ↦ (l.drop 18).take 18) h2
    rwa [addr_param (hP i), addr_param (hP j)] at e
  subst hij
  exact Prod.ext rfl (hmIn_injective (hP i) (hr i) h)

/-- Distinct labels of all users have distinct input rates (the `k` cells). -/
theorem gIn_fst_injective {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) :
    Function.Injective fun z ↦ (gIn P root z).1 := fun a b h ↦
  gIn_injective hP hr hinj (Prod.ext h ((gIn_snd hP hr a).trans (gIn_snd hP hr b).symm))

/-- **Global rate injection and cap load sixteen**: the middle rates of all users' labels are
distinct and at most sixteen labels share an `h` cell. -/
def DigestLoad16 {n : ℕ} (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) :
    Prop :=
  Static 16 k k' π (gIn P root)

/-- **The cost of the global digest load**: `n² 2^-224 + n^17 2^-848`. -/
noncomputable def digestCost (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 224)⁻¹ + (n : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 848)⁻¹

theorem digestCost_eq (n : ℕ) :
    (Fintype.card (GLab n) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (Fintype.card (GLab n) : ℝ≥0∞) ^ (16 + 1) * ((Fintype.card Z : ℝ≥0∞) ^ 16)⁻¹ =
      digestCost n := by
  have hX : (Fintype.card X : ℝ≥0∞) = 2 ^ 1088 := by
    rw [card_rate, Nat.cast_pow, Nat.cast_ofNat]
  have hZ : (Fintype.card Z : ℝ≥0∞) = 2 ^ 512 := by
    rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  rw [card_glab, hX, hZ, digestCost, mul_pow, mul_pow, mul_assoc, mul_assoc, ← pow_mul, ← pow_mul,
    ← pow_mul]
  congr 2
  · exact two_pow_mul_inv (432 * 2) 224
  · exact two_pow_mul_inv (432 * (16 + 1)) 848

/-- **The global digest load fails** for at most `D₀² / |X| + D₀^17 / |Z|^16` of `(π, k')`, for
every `k`, public words and roots, the words distinct. -/
theorem avg_not_digestLoad16_le {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬DigestLoad16 P root k k' π)) ≤
      digestCost n := by
  rw [← digestCost_eq]
  exact avg_not_static_le (gIn P root) (gIn_injective hP hr hinj) k 16

/-- **Over the joint key**, in the order `π, f`. -/
theorem avg_not_digestLoad16_keys_le {n : ℕ} {P root : Fin n → Bytes}
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : Paths.JointKey ↦
      flag (¬DigestLoad16 P root (Paths.keys f).1 (Paths.keys f).2 π)) ≤ digestCost n := by
  rw [avg_congr fun π ↦ Paths.avg_keys fun k k' ↦ flag (¬DigestLoad16 P root k k' π), avg_comm]
  exact avg_le fun k ↦ avg_not_digestLoad16_le hP hr hinj k

/-- The words of the users as bytes. -/
theorem word_bytes_injective {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A) :
    Function.Injective fun i ↦ (A i).toList :=
  fun _ _ h ↦ hA (Vector.toList_inj.mp h)

/-- **At the users' public words and roots** `rootBytes p (y i)`. -/
theorem avg_not_digestLoad16_users_le (p : Profile) {n : ℕ} {A : Fin n → Word}
    (hA : Function.Injective A) (y : Fin n → @Paths.Round p.params → X) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : Paths.JointKey ↦
      flag (¬DigestLoad16 (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i))
        (Paths.keys f).1 (Paths.keys f).2 π)) ≤ digestCost n :=
  avg_not_digestLoad16_keys_le (fun _ ↦ Vector.length_toList) (fun i ↦ by
    let _ := p.params
    exact (bytesLE_length _ _).trans hashBytes_eq) (word_bytes_injective hA)

/-- **At most `2^40` users**: `digestCost n ≤ 2^-144 + 2^-168`. -/
theorem digestCost_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    digestCost n ≤ ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 168)⁻¹ := by
  have h1 : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  unfold digestCost
  gcongr
  · calc (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 224)⁻¹ ≤ (2 ^ 40) ^ 2 * ((2 : ℝ≥0∞) ^ 224)⁻¹ := by gcongr
      _ = _ := by rw [← pow_mul]; exact two_pow_mul_inv (40 * 2) 144
  · calc (n : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 848)⁻¹ ≤ (2 ^ 40) ^ 17 * ((2 : ℝ≥0∞) ^ 848)⁻¹ := by
          gcongr
      _ = _ := by rw [← pow_mul]; exact two_pow_mul_inv (40 * 17) 168

end leanSphincs.QuantumGame.Multi.Qrpm

end
