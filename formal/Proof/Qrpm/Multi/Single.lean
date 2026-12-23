module

public import Proof.Qrpm.Assembly.SingleWiring
public import Proof.Qrpm.Assembly.LoadRoot

@[expose] public section

/-!
# The joint single masks of all users: bounded congestion

The one-block candidate labels of all users are `Singleₙ n = Fin n × (Position × Digest)`; the
label `(i, l)` enters at the first block of user `i`'s one-block input, `block (par i) l`. The
first block fixes the public parameter at offset `0` and the whole one-block input
(`block_eq_block`), so for distinct public parameters the entering points of all labels are
distinct (`blockₙ_injective`), whatever the shared keys.

At `n = 2^40` users the `#Singleₙ ≤ n·2^221` candidates cannot have injective masked capacities.
The enabling condition keeps instead

* `EnabledMasks par π f`: injective masked (middle) rates over all labels of all users, **global
  masked-capacity load at most two**. It depends only on the parameters, `π` and the shared keys
  `f`; it forces distinct blocks and parameters (`EnabledMasks.blk_injective`,
  `EnabledMasks.par_injective`). No user's scalar `Joint.Unique` is asked: the multi-user sources
  read only the global load, so a capacity collision inside one user's labels is paid by the same
  load two as one across users.
* `card_singleₙ`: `#Singleₙ ≤ n · 2^221` (`Joint.card_single`).
* `avg_not_enabled_le`: for distinct parameters and **every entering key `k`**, the average over
  `π` and the middle key `k'` fails for at most
  `E_dis = S² 2^-1087 + S³ 2^-1024` (`S ≥ #Singleₙ`): `Load.avg_not_static_le'` at the inputs
  `(blockₙ par l, 0)` with load two. This is not a fixed-`k'` estimate.
* `avg_keys_not_enabled_le`: the same over `π` and the whole uniform joint key.
* `paramₙ`, `param_injective`, `avg_keys_not_enabled_param`: at the public words `A` of the users,
  with `S = n · 2^221`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged _root_.leanSphincs.QuantumGame.Qrpm.Load
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge
open scoped ENNReal Classical

section labels

variable [Params] {n : ℕ}

/-- The one-block candidate labels of all users. -/
abbrev Singleₙ (n : ℕ) := Fin n × Joint.Single

/-- The entering block of a label: the first block of its user's one-block input. -/
noncomputable def blockₙ (par : Fin n → PublicParameter) (l : Singleₙ n) : X :=
  Joint.block (par l.1) l.2

/-- The entering state of a label before the entering key: its block at zero capacity. -/
noncomputable def inputₙ (par : Fin n → PublicParameter) (l : Singleₙ n) : X × Z :=
  (blockₙ par l, 0)

/-- The masked cells of all labels of all users, for the shared keys. -/
noncomputable def masksₙ (par : Fin n → PublicParameter) (π : Equiv.Perm (X × Z)) :
    Mass.LabCells X Z (Singleₙ n) JointKey where
  blkX _ := blockₙ par
  rateX f l := (π (blockₙ par l, (keys f).1 (blockₙ par l))).1
  capZ f l := gcap (keys f).2 (π (blockₙ par l, (keys f).1 (blockₙ par l)))

/-- **The joint enabling condition**: injective masked rates over all labels of all users and global
masked-capacity load at most two. -/
def EnabledMasks (par : Fin n → PublicParameter) (π : Equiv.Perm (X × Z)) (f : JointKey) :
    Prop :=
  Function.Injective ((masksₙ par π).rateX f) ∧ CapLoad 2 ((masksₙ par π).capZ f)

/-- **The first block fixes the public parameter and the label.** -/
theorem block_eq_block {P P' : PublicParameter} {l l' : Joint.Single}
    (h : Joint.block P l = Joint.block P' l') : P = P' ∧ l = l' := by
  have hh := (Joint.head_block P l).trans ((congrArg some h).trans (Joint.head_block P' l').symm)
  have hP : P = P' := (tweak_head_inj hh).2
  subst hP
  exact ⟨rfl, Joint.block_injective P h⟩

/-- **Distinct parameters give distinct entering blocks** for all labels of all users. -/
theorem blockₙ_injective {par : Fin n → PublicParameter} (hpar : Function.Injective par) :
    Function.Injective (blockₙ par) := by
  rintro ⟨i, l⟩ ⟨i', l'⟩ h
  obtain ⟨hp, hl⟩ := block_eq_block h
  exact Prod.ext (hpar hp) hl

theorem inputₙ_injective {par : Fin n → PublicParameter} (hpar : Function.Injective par) :
    Function.Injective (inputₙ par) :=
  fun _ _ h ↦ blockₙ_injective hpar (congrArg Prod.fst h)

variable {par : Fin n → PublicParameter} {π : Equiv.Perm (X × Z)} {f : JointKey}

theorem EnabledMasks.rate_injective (h : EnabledMasks par π f) :
    Function.Injective ((masksₙ par π).rateX f) :=
  h.1

/-- **At most two labels of all users share a masked capacity.** -/
theorem EnabledMasks.capLoad (h : EnabledMasks par π f) (z : Z) :
    (Finset.univ.filter fun l ↦ (masksₙ par π).capZ f l = z).card ≤ 2 :=
  h.2 z

/-- The masked rate is a function of the entering block, so `EnabledMasks` forces distinct
blocks. -/
theorem EnabledMasks.blk_injective (h : EnabledMasks par π f) :
    Function.Injective (blockₙ par) :=
  fun a b hab ↦ h.1 (by simp only [masksₙ, hab])

/-- `EnabledMasks` forces distinct public parameters: no injectivity of the users' words is
assumed on the enabled branch. -/
theorem EnabledMasks.par_injective (h : EnabledMasks par π f) (l : Joint.Single) :
    Function.Injective par := by
  intro i j hij
  have := h.blk_injective (a₁ := (i, l)) (a₂ := (j, l)) (by simp only [blockₙ, hij])
  exact congrArg Prod.fst this

/-- **The static condition at the inputs is the global part of `EnabledMasks`**: by `zero_add`,
`rateOut` and `capCell` at `(blockₙ par l, 0)` are the masked rate and capacity projections. -/
theorem enabled_of_static {k k' : X → Z} (hs : Static 2 k k' π (inputₙ par)) :
    EnabledMasks par π (keys.symm (k, k')) := by
  have hk : keys (keys.symm (k, k')) = (k, k') := keys.apply_symm_apply _
  have hr : (masksₙ par π).rateX (keys.symm (k, k')) = fun l ↦ rateOut k π (inputₙ par l) := by
    funext l
    simp only [masksₙ, hk, rateOut, inputₙ, zero_add]
  have hc : (masksₙ par π).capZ (keys.symm (k, k')) = fun l ↦ capCell k k' π (inputₙ par l) := by
    funext l
    simp only [masksₙ, hk, capCell, rateOut, gcap, inputₙ, zero_add]
  refine ⟨?_, ?_⟩
  · rw [hr]
    exact hs.1
  · rw [hc]
    exact hs.2

end labels

section count

variable (p : Spec.Profile) {n : ℕ}

/-- **`#Singleₙ ≤ n · 2^221`**, from `#Position ≤ 2^61` and `#Digest = 2^160`. -/
theorem card_singleₙ : Fintype.card (@Singleₙ p.params n) ≤ n * 2 ^ 221 := by
  let _ := p.params
  have hs : Fintype.card Joint.Single ≤ 2 ^ 221 := by exact_mod_cast Joint.card_single p
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ hs

/-- **`E_dis` for every entering key**: for distinct public parameters, a fixed entering key `k`
and `S ≥ #Singleₙ`, the joint masks are disabled for at most `S² 2^-1087 + S³ 2^-1024` of the
permutations **and** middle keys `k'`. -/
theorem avg_not_enabled_le {par : Fin n → @PublicParameter p.params}
    (hpar : Function.Injective par) {S : ℕ} (hS : Fintype.card (@Singleₙ p.params n) ≤ S)
    (k : X → Z) :
    letI := p.params
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        flag (¬EnabledMasks par π (keys.symm (k, k')))) ≤
      (S : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + (S : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ := by
  let _ := p.params
  have h1 := avg_not_static_le' (inputₙ par) (inputₙ_injective hpar) k 2
  rw [card_rate, card_capacity] at h1
  have hch : ((Fintype.card (Singleₙ n)).choose (2 + 1) : ℝ≥0∞) ≤ (S : ℝ≥0∞) ^ 3 := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hS 3)
  have hS' : (Fintype.card (Singleₙ n) : ℝ≥0∞) ≤ S := by exact_mod_cast hS
  refine (avg_mono fun π ↦ avg_mono fun k' ↦ flag_mono fun hE hs ↦
    hE (enabled_of_static hs)).trans (h1.trans ?_)
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  gcongr
  · exact one_le_two
  · norm_num

/-- **`E_dis` over the uniform joint key**: the entering key stays outside, `π` and `k'` are
uniform inside. -/
theorem avg_keys_not_enabled_le {par : Fin n → @PublicParameter p.params}
    (hpar : Function.Injective par) {S : ℕ} (hS : Fintype.card (@Singleₙ p.params n) ≤ S) :
    letI := p.params
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ flag (¬EnabledMasks par π f)) ≤
      (S : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + (S : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ := by
  let _ := p.params
  rw [avg_comm]
  have he (f : JointKey) : avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬EnabledMasks par π f)) =
      (fun k k' ↦ avg fun π : Equiv.Perm (X × Z) ↦
        flag (¬EnabledMasks par π (keys.symm (k, k')))) (keys f).1 (keys f).2 := by
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  refine ((avg_congr he).trans (Paths.avg_keys fun k k' ↦ avg fun π : Equiv.Perm (X × Z) ↦
    flag (¬EnabledMasks par π (keys.symm (k, k'))))).trans_le (avg_le fun k ↦ ?_)
  rw [avg_comm]
  exact avg_not_enabled_le p hpar hS k

end count

section profile

variable (p : Spec.Profile) {n : ℕ}

/-- The public parameters of the users' public words. -/
noncomputable def paramₙ (A : Fin n → Private.Word) : Fin n → @PublicParameter p.params :=
  fun i ↦ Joint.param p (A i)

/-- **The public parameter determines the public word.** -/
theorem param_injective : Function.Injective (Joint.param p) := by
  let _ := p.params
  intro P P' h
  have e : P.toList = P'.toList := by
    rw [← StaticWave.GraphSigner.par_bytes p P (Classical.arbitrary _),
      ← StaticWave.GraphSigner.par_bytes p P' (Classical.arbitrary _)]
    exact congrArg (bytesLE hashBytes) h
  exact Vector.toList_inj.mp e

theorem paramₙ_injective {A : Fin n → Private.Word} (hA : Function.Injective A) :
    Function.Injective (paramₙ p A) :=
  (param_injective p).comp hA

/-- **`E_dis` at the users' words**, for both profiles: injective words, `S = n · 2^221`. -/
theorem avg_keys_not_enabled_param {A : Fin n → Private.Word} (hA : Function.Injective A) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (¬@EnabledMasks p.params n (paramₙ p A) π f)) ≤
      ((n * 2 ^ 221 : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((n * 2 ^ 221 : ℕ) : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ :=
  avg_keys_not_enabled_le p (paramₙ_injective p hA) (card_singleₙ p)

end profile

end leanSphincs.QuantumGame.Multi.Qrpm
