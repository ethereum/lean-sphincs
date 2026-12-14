module

public import Proof.Quantum.Layout.Block
public import Proof.Quantum.Layout.Bytes

@[expose] public section

/-!
# The honest hash inputs and their first blocks

`Input` names every honest hash input of key generation, signing and verification by family, role,
layer, tree, leaf, chain, step, height, index and counter; `Input.bytes P prf S` is the byte string
that `Scheme/Spec.lean` hashes (literally its expression) and `Input.WF` fixes the exact widths and
field ranges. Every input is `pre ‖ ADRS ‖ payload` (with the type at byte 29), `PRF_msg`'s
`prf ‖ P ‖ FRAME ‖ m` or `H_msg`'s `R ‖ P ‖ root ‖ FRAME ‖ m` (`Raw`).

| Input | Bytes | Calls | | Input | Bytes | Calls |
|---|---:|---:|---|---|---:|---:|
| chain, FORS leaf | 62 | 1 | | FORS roots | 382 | 3 |
| tree, FORS parent | 82 | 1 | | WOTS endpoints | 842 | 7 |
| digits (`encoding`) | 66 | 1 | | SHAKE (all) | 74 | `1 + ⌊(L-1)/136⌋` |
| `PRF_msg` / `H_msg` | 112 / 120 | 1 | | | | |

Deterministic layout (`GoodLayout`), all without probabilistic assumptions except the key event:

* `Input.bytes_injective`: distinct honest inputs are distinct byte strings, across Keccak-256 and
  SHAKE256 alike (the QROM view).
* `hmsg_firstBlock_eq_root`: `H_msg` meets block zero of a 22-byte-addressed input of 136 bytes or more
  (`FORS_ROOTS`, `WOTS_PK`) only if `R = P`, `P = ADRS[0:20]` and `root[0:2] = ADRS[20:22]`.
  `prfMsg_firstBlock_eq_root`: `PRF_msg` meets it only if `prf[0:20] = P`.
* `Input.firstInput_eq_iff` (the QRPM view): with `GoodKey P prf`, two honest inputs have the same first
  permutation input exactly when they are equal or are two `WOTS_PK` (or two `FORS_ROOTS`) inputs at the
  same address whose payloads agree on their first 94 bytes: distinct fully padded strings can share
  their first block.
* `GoodKey P prf`: `P` is not the first 20 bytes of any of the `2^31 + 2^25 + 2^20` honest
  `FORS_ROOTS`/`WOTS_PK` addresses (`rootPrefixes`) and `prf[0:20] ≠ P`; its probability is in
  `Proof.Quantum.Layout.GoodKey`.
* `Input.getElem?_29_shake`, `Input.drop_42_shake`, `Input.firstBlock_shake`: every SHAKE input is 74
  bytes, the seed at `[42:74]`, `0x1F` at byte 74 and the type at byte 29 in `{5, 6, 8, 9}`.
-/

namespace leanSphincs.Quantum.Layout

open leanSphincs.Spec leanSphincs.Keccak

theorem take_append_eq {α : Type} {A B : List α} {n : ℕ} (h : A.length ≤ n) :
    (A ++ B).take n = A ++ B.take (n - A.length) := by
  rw [List.take_append, List.take_of_length_le h]

/-! ## The honest `FORS_ROOTS` and `WOTS_PK` addresses -/

/-- The addresses of the multi-block Keccak inputs: `FORS_ROOTS` under each of the `2^30` bottom
leaves, and `WOTS_PK` at the `2^30 + 2^25 + 2^20` leaves of the three layers. -/
def RootAddress (layer tree typ keypair : ℕ) : Prop :=
  (typ = FORS_ROOTS ∧ layer = 0 ∧ tree < 2 ^ 25 ∧ keypair < 2 ^ 5) ∨
  (typ = WOTS_PK ∧ layer = 0 ∧ tree < 2 ^ 25 ∧ keypair < 2 ^ 5) ∨
  (typ = WOTS_PK ∧ layer = 1 ∧ tree < 2 ^ 20 ∧ keypair < 2 ^ 5) ∨
  (typ = WOTS_PK ∧ layer = 2 ∧ tree = 0 ∧ keypair < 2 ^ 20)

theorem RootAddress.typ {l t ty kp : ℕ} (h : RootAddress l t ty kp) : ty = WOTS_PK ∨ ty = FORS_ROOTS := by
  rcases h with h | h | h | h <;> simp [h.1]

theorem RootAddress.range {l t ty kp : ℕ} (h : RootAddress l t ty kp) : AdrsRange l t ty kp 0 0 := by
  unfold AdrsRange
  rcases h with ⟨rfl, rfl, ht, hk⟩ | ⟨rfl, rfl, ht, hk⟩ | ⟨rfl, rfl, ht, hk⟩ | ⟨rfl, rfl, rfl, hk⟩ <;>
    simp only [FORS_ROOTS, WOTS_PK] <;> norm_num at * <;> omega

/-- Every address of the verifier's path is honest: at an index below `2^30`, the `WOTS_PK` address of
each layer and the `FORS_ROOTS` address of the bottom layer. -/
theorem rootAddress_position {index layer : ℕ} (hi : index < 2 ^ 30) (hl : layer < 3) :
    RootAddress layer (position index layer).1 WOTS_PK (position index layer).2 := by
  unfold RootAddress
  interval_cases layer <;> simp [position, LAYERS] <;> omega

theorem rootAddress_position_fors {index : ℕ} (hi : index < 2 ^ 30) :
    RootAddress 0 (position index 0).1 FORS_ROOTS (position index 0).2 := by
  unfold RootAddress
  simp [position, LAYERS]
  omega

/-- The key event: `P` is no honest root address prefix, and `prf` does not start with `P`. -/
def GoodKey (P prf : Bytes) : Prop :=
  (∀ l t ty kp, RootAddress l t ty kp → (adrs l t ty kp).take 20 ≠ P) ∧ prf.take 20 ≠ P

/-! ## One-block inputs against block zero of an addressed input -/

/-- `H_msg` against block zero of `P' ‖ ADRS ‖ x`: equal first blocks need `R = P'`,
`P = ADRS[0:20]` and `root[0:2] = ADRS[20:22]`. -/
theorem hmsg_firstBlock_eq_root {f g : UInt8} {R P root m P' A x : Bytes} (hR : R.length = 20)
    (hP : P.length = 20) (hroot : root.length = 20) (hP' : P'.length = 20) (hA : A.length = 22)
    (h : firstBlock f (R ++ P ++ root ++ FRAME ++ m) = firstBlock g (P' ++ A ++ x)) :
    R = P' ∧ P = A.take 20 ∧ root.take 2 = A.drop 20 := by
  have h42 := take_eq_of_firstBlock_eq (k := 42) (by norm_num)
    (by simp only [List.length_append, hR, hP, hroot]; omega)
    (by simp only [List.length_append, hP', hA]; omega) h
  have hL : (R ++ P ++ root ++ FRAME ++ m).take 42 = R ++ (P ++ root.take 2) := by
    simp only [List.append_assoc]
    rw [take_append_eq (by omega), hR, take_append_eq (by omega), hP,
      List.take_append_of_le_length (by omega)]
  rw [hL, List.take_left' (by simp [hP', hA])] at h42
  obtain ⟨h1, h2⟩ := List.append_inj h42 (by rw [hR, hP'])
  refine ⟨h1, ?_, ?_⟩
  · rw [← h2, List.take_left' hP]
  · rw [← h2, List.drop_left' hP]

/-- `PRF_msg` against block zero of `P' ‖ ADRS ‖ x`: equal first blocks need `prf[0:20] = P'`. -/
theorem prfMsg_firstBlock_eq_root {f g : UInt8} {prf P m P' A x : Bytes} (hprf : prf.length = 32)
    (hP' : P'.length = 20) (h : firstBlock f (prf ++ P ++ FRAME ++ m) = firstBlock g (P' ++ A ++ x)) :
    prf.take 20 = P' := by
  have h20 := take_eq_of_firstBlock_eq (k := 20) (by norm_num)
    (by simp only [List.length_append, hprf]; omega) (by simp only [List.length_append, hP']; omega) h
  simp only [List.append_assoc] at h20
  rwa [List.take_append_of_le_length (by omega), List.take_left' hP'] at h20

/-! ## The shapes of the inputs -/

/-- The shape of a hash input: `pre ‖ ADRS ‖ payload`, `prf ‖ P ‖ FRAME ‖ m` or
`R ‖ P ‖ root ‖ FRAME ‖ m`. -/
inductive Raw where
  | addressed (pre : Bytes) (layer tree typ keypair word2 word3 : ℕ) (payload : Bytes)
  | prfMsg (prf P m : Bytes)
  | hmsg (R P root m : Bytes)

def Raw.bytes : Raw → Bytes
  | .addressed pre l t ty kp w2 w3 x => pre ++ adrs l t ty kp w2 w3 ++ x
  | .prfMsg prf P m => prf ++ P ++ FRAME ++ m
  | .hmsg R P root m => R ++ P ++ root ++ FRAME ++ m

/-- The shapes of the honest inputs under the key's `P` and `prf`: an addressed input is either short
(at most 40 payload bytes, neither `WOTS_PK` nor `FORS_ROOTS`) or a root input under `P`. -/
def Raw.WF (P prf : Bytes) : Raw → Prop
  | .addressed pre l t ty kp w2 w3 x => pre.length = 20 ∧ AdrsRange l t ty kp w2 w3 ∧
      ((ty ≠ WOTS_PK ∧ ty ≠ FORS_ROOTS ∧ x.length ≤ 40) ∨
        (pre = P ∧ w2 = 0 ∧ w3 = 0 ∧ RootAddress l t ty kp ∧ 94 ≤ x.length))
  | .prfMsg k P' m => k = prf ∧ P' = P ∧ m.length = 40
  | .hmsg R P' root m => R.length = 20 ∧ P' = P ∧ root.length = 20 ∧ m.length = 40

/-- Two root inputs at the same address whose payloads agree on 94 bytes: one first block. -/
def Raw.Shares (r s : Raw) : Prop :=
  ∃ pre l t ty kp w2 w3 x y, r = .addressed pre l t ty kp w2 w3 x ∧
    s = .addressed pre l t ty kp w2 w3 y ∧ 94 ≤ x.length ∧ 94 ≤ y.length ∧ x.take 94 = y.take 94

theorem Raw.Shares.symm {r s : Raw} (h : r.Shares s) : s.Shares r := by
  obtain ⟨pre, l, t, ty, kp, w2, w3, x, y, rfl, rfl, hx, hy, hxy⟩ := h
  exact ⟨pre, l, t, ty, kp, w2, w3, y, x, rfl, rfl, hy, hx, hxy.symm⟩

theorem Raw.getElem?_29 {pre : Bytes} (hpre : pre.length = 20) (l t ty kp w2 w3 : ℕ) (x : Bytes) :
    (Raw.addressed pre l t ty kp w2 w3 x).bytes[29]? = some ty.toUInt8 := by
  rw [Raw.bytes, List.getElem?_append_left (by simp [hpre, length_adrs]),
    List.getElem?_append_right (by omega), hpre]
  exact getElem?_adrs_9 l t ty kp w2 w3

variable {P prf : Bytes}

/-- An honest input is one block, or a root input under `P`. -/
theorem Raw.single_or_root (hP : P.length = 20) (hprf : prf.length = 32) {r : Raw}
    (hr : r.WF P prf) : (42 ≤ r.bytes.length ∧ r.bytes.length < 136) ∨
      ∃ l t ty kp x, r = .addressed P l t ty kp 0 0 x ∧ RootAddress l t ty kp ∧ 94 ≤ x.length := by
  cases r with
  | addressed pre l t ty kp w2 w3 x =>
    obtain ⟨hpre, -, ⟨-, -, hx⟩ | ⟨rfl, rfl, rfl, hroot, hx⟩⟩ := hr
    · left
      simp only [Raw.bytes, List.length_append, hpre, length_adrs]
      omega
    · exact Or.inr ⟨l, t, ty, kp, x, rfl, hroot, hx⟩
  | prfMsg k P' m =>
    obtain ⟨rfl, rfl, hm⟩ := hr
    left
    simp only [Raw.bytes, List.length_append, hprf, hP, length_FRAME, hm]
    omega
  | hmsg R P' root m =>
    obtain ⟨hR, rfl, hroot, hm⟩ := hr
    left
    simp only [Raw.bytes, List.length_append, hR, hP, hroot, length_FRAME, hm]
    omega

/-- A root input under `P` shares its first block only with a root input at the same address. -/
theorem Raw.shares_of_root (hP : P.length = 20) (hprf : prf.length = 32) (hk : GoodKey P prf) {l t ty kp : ℕ} {x : Bytes}
    (hroot : RootAddress l t ty kp) (hx : 94 ≤ x.length) {s : Raw} (hs : s.WF P prf) {f g : UInt8}
    (h : firstBlock f (Raw.addressed P l t ty kp 0 0 x).bytes = firstBlock g s.bytes) :
    (Raw.addressed P l t ty kp 0 0 x).Shares s := by
  have hlen : 136 ≤ (Raw.addressed P l t ty kp 0 0 x).bytes.length := by
    simp only [Raw.bytes, List.length_append, hP, length_adrs]
    omega
  cases s with
  | addressed pre l' t' ty' kp' w2 w3 y =>
    obtain ⟨hpre, hr', hcase⟩ := hs
    have h42 := take_eq_of_firstBlock_eq (k := 42) (by norm_num) (by omega)
      (by simp only [Raw.bytes, List.length_append, hpre, length_adrs]; omega) h
    simp only [Raw.bytes] at h42
    rw [List.take_left' (by simp [hP, length_adrs]),
      List.take_left' (by simp [hpre, length_adrs])] at h42
    obtain ⟨hPpre, hadrs⟩ := List.append_inj h42 (by rw [hP, hpre])
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := adrs_inj hroot.range hr' hadrs
    subst hPpre
    rcases hcase with ⟨h1, h4, -⟩ | ⟨-, -, -, -, hy⟩
    · rcases hroot.typ with h' | h' <;> contradiction
    · have h136 := (firstBlock_eq_iff_of_le hlen
        (by simp only [Raw.bytes, List.length_append, hpre, length_adrs]; omega)).1 h
      simp only [Raw.bytes] at h136
      have h42' : (P ++ adrs l t ty kp).length = 42 := by simp [hpre, length_adrs]
      rw [take_append_eq (by omega), take_append_eq (by omega), h42'] at h136
      exact ⟨P, l, t, ty, kp, 0, 0, x, y, rfl, rfl, hx, hy, List.append_cancel_left h136⟩
  | prfMsg k P' m =>
    obtain ⟨hkprf, -, -⟩ := hs
    subst hkprf
    exact absurd (prfMsg_firstBlock_eq_root hprf hP h.symm) hk.2
  | hmsg R P' root m =>
    obtain ⟨hR, rfl, hroot', -⟩ := hs
    simp only [Raw.bytes] at h
    obtain ⟨-, hPA, -⟩ := hmsg_firstBlock_eq_root (f := g) (g := f) (m := m) (x := x) hR hP hroot' hP
      (length_adrs l t ty kp 0 0) h.symm
    exact (hk.1 l t ty kp hroot hPA.symm).elim

/-- Honest shapes with equal first blocks: equal one-block strings of the same function, or root inputs
at one address sharing their first 94 payload bytes. -/
theorem Raw.firstBlock_eq (hP : P.length = 20) (hprf : prf.length = 32) (hk : GoodKey P prf)
    {r s : Raw} (hr : r.WF P prf) (hs : s.WF P prf) {f g : UInt8} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : firstBlock f r.bytes = firstBlock g s.bytes) : (r.bytes = s.bytes ∧ f = g) ∨ r.Shares s := by
  rcases Raw.single_or_root hP hprf hr with ⟨-, hr1⟩ | ⟨l, t, ty, kp, x, rfl, hroot, hx⟩
  · rcases Raw.single_or_root hP hprf hs with ⟨-, hs1⟩ | ⟨l, t, ty, kp, x, rfl, hroot, hx⟩
    · exact Or.inl (firstBlock_inj_of_lt hf hg hr1 hs1 h)
    · exact Or.inr (Raw.shares_of_root hP hprf hk hroot hx hr h.symm).symm
  · exact Or.inr (Raw.shares_of_root hP hprf hk hroot hx hs h)

/-- Honest shapes are determined by their bytes. -/
theorem Raw.bytes_inj (hP : P.length = 20) (hprf : prf.length = 32) {r s : Raw} (hr : r.WF P prf)
    (hs : s.WF P prf) (h : r.bytes = s.bytes) : r = s := by
  have hlen := congrArg List.length h
  cases r with
  | addressed pre l t ty kp w2 w3 x =>
    obtain ⟨hpre, hr', hc⟩ := hr
    have hx : x.length ≤ 40 ∨ 94 ≤ x.length := by
      rcases hc with ⟨-, -, hx⟩ | ⟨-, -, -, -, hx⟩ <;> omega
    cases s with
    | addressed pre' l' t' ty' kp' w2' w3' y =>
      obtain ⟨hpre', hs', -⟩ := hs
      simp only [Raw.bytes] at h
      obtain ⟨h1, rfl⟩ := List.append_inj h (by simp [hpre, hpre', length_adrs])
      obtain ⟨rfl, ha⟩ := List.append_inj h1 (by rw [hpre, hpre'])
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := adrs_inj hr' hs' ha
      rfl
    | prfMsg k P' m =>
      obtain ⟨rfl, rfl, hm⟩ := hs
      simp only [Raw.bytes, List.length_append, hpre, length_adrs, hprf, hP, length_FRAME, hm] at hlen
      omega
    | hmsg R P' root m =>
      obtain ⟨hR, rfl, hroot, hm⟩ := hs
      simp only [Raw.bytes, List.length_append, hpre, length_adrs, hR, hP, hroot, length_FRAME,
        hm] at hlen
      omega
  | prfMsg k P' m =>
    obtain ⟨rfl, rfl, hm⟩ := hr
    cases s with
    | addressed pre' l' t' ty' kp' w2' w3' y =>
      obtain ⟨hpre', -, hc⟩ := hs
      simp only [Raw.bytes, List.length_append, hpre', length_adrs, hprf, hP, length_FRAME,
        hm] at hlen
      rcases hc with ⟨-, -, hy⟩ | ⟨-, -, -, -, hy⟩ <;> omega
    | prfMsg k' P'' m' =>
      obtain ⟨rfl, rfl, hm'⟩ := hs
      simp only [Raw.bytes] at h
      rw [(List.append_inj' h (by rw [hm, hm'])).2]
    | hmsg R P'' root m' =>
      obtain ⟨hR, rfl, hroot, hm'⟩ := hs
      simp only [Raw.bytes, List.length_append, hR, hP, hroot, length_FRAME, hm, hm', hprf] at hlen
      omega
  | hmsg R P' root m =>
    obtain ⟨hR, rfl, hroot, hm⟩ := hr
    cases s with
    | addressed pre' l' t' ty' kp' w2' w3' y =>
      obtain ⟨hpre', -, hc⟩ := hs
      simp only [Raw.bytes, List.length_append, hpre', length_adrs, hR, hP, hroot, length_FRAME,
        hm] at hlen
      rcases hc with ⟨-, -, hy⟩ | ⟨-, -, -, -, hy⟩ <;> omega
    | prfMsg k' P'' m' =>
      obtain ⟨rfl, rfl, hm'⟩ := hs
      simp only [Raw.bytes, List.length_append, hR, hP, hroot, length_FRAME, hm, hm', hprf] at hlen
      omega
    | hmsg R' P'' root' m' =>
      obtain ⟨hR', rfl, hroot', hm'⟩ := hs
      simp only [Raw.bytes] at h
      obtain ⟨h1, rfl⟩ := List.append_inj' h (by rw [hm, hm'])
      obtain ⟨h2, -⟩ := List.append_inj' h1 rfl
      obtain ⟨h3, rfl⟩ := List.append_inj' h2 (by rw [hroot, hroot'])
      obtain ⟨rfl, -⟩ := List.append_inj' h3 rfl
      rfl

/-! ## The honest inputs -/

/-- An honest hash input. Keccak-256: `chain` (step `step` of chain `chain` of the WOTS+C key at
`(layer, tree, leaf)`), `wotsPk` (its endpoints), `treeNode` (node `index` at height `height` of a
hypertree tree), `forsLeaf` and `forsNode` (FORS tree nodes under the bottom leaf `(tree, leaf)`, `index`
counting across the `K` trees), `forsRoots`, `encoding` (the digits of `M` under counter bytes
`counter`), `prfMsg` and `hmsg`. SHAKE256: `wotsSecrets`, `forsSecrets` (FORS tree `c`), `surrogates`
and `keys` (key expansion with `2^b` kept leaves). -/
inductive Input where
  | chain (layer tree leaf chain step : ℕ) (x : Bytes)
  | wotsPk (layer tree leaf : ℕ) (ends : Bytes)
  | treeNode (layer tree height index : ℕ) (x : Bytes)
  | forsLeaf (tree leaf index : ℕ) (x : Bytes)
  | forsNode (tree leaf height index : ℕ) (x : Bytes)
  | forsRoots (tree leaf : ℕ) (roots : Bytes)
  | encoding (layer tree leaf : ℕ) (M counter : Bytes)
  | prfMsg (m : Bytes)
  | hmsg (R root m : Bytes)
  | wotsSecrets (layer tree leaf : ℕ)
  | forsSecrets (tree leaf c : ℕ)
  | surrogates
  | keys (b : ℕ)

namespace Input

/-- The bytes `Scheme/Spec.lean` hashes, under the public parameter `P`, the randomizer secret `prf`
and the seed `S`. -/
def bytes (P prf S : Bytes) : Input → Bytes
  | chain l t leaf i j x => P ++ adrs l t CHAIN leaf i j ++ x
  | wotsPk l t leaf e => P ++ adrs l t WOTS_PK leaf ++ e
  | treeNode l t z i x => P ++ adrs l t TREE 0 z i ++ x
  | forsLeaf t leaf i x => P ++ adrs 0 t FORS_TREE leaf 0 i ++ x
  | forsNode t leaf z i x => P ++ adrs 0 t FORS_TREE leaf z i ++ x
  | forsRoots t leaf r => P ++ adrs 0 t FORS_ROOTS leaf ++ r
  | encoding l t leaf M c => P ++ adrs l t ENCODING leaf ++ M ++ c
  | prfMsg m => prf ++ P ++ FRAME ++ m
  | hmsg R root m => R ++ P ++ root ++ FRAME ++ m
  | wotsSecrets l t leaf => P ++ adrs l t WOTS_PRF leaf ++ S
  | forsSecrets t leaf c => P ++ adrs 0 t FORS_PRF leaf 0 (c * 2 ^ A) ++ S
  | surrogates => P ++ adrs 2 0 SURROGATE ++ S
  | keys b => TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S

/-- The SHAKE256 inputs. -/
def isShake : Input → Bool
  | wotsSecrets .. | forsSecrets .. | surrogates | keys _ => true
  | _ => false

/-- The first padding byte: `0x1F` for SHAKE256, `0x01` for Keccak-256. -/
def pad (u : Input) : UInt8 := if u.isShake then shakePadFirst else padFirst

/-- The first permutation input of the hash call. -/
def firstInput (P prf S : Bytes) (u : Input) : Model.KeccakState :=
  Layout.firstInput u.pad (u.bytes P prf S)

/-- Exact widths and field ranges. The root inputs are at honest addresses (`RootAddress`). -/
def WF : Input → Prop
  | chain l t leaf i j x => AdrsRange l t CHAIN leaf i j ∧ x.length = N
  | wotsPk l t leaf e => RootAddress l t WOTS_PK leaf ∧ e.length = V * N
  | treeNode l t z i x => AdrsRange l t TREE 0 z i ∧ x.length = 2 * N
  | forsLeaf t leaf i x => AdrsRange 0 t FORS_TREE leaf 0 i ∧ x.length = N
  | forsNode t leaf z i x => 0 < z ∧ AdrsRange 0 t FORS_TREE leaf z i ∧ x.length = 2 * N
  | forsRoots t leaf r => RootAddress 0 t FORS_ROOTS leaf ∧ r.length = K * N
  | encoding l t leaf M c => AdrsRange l t ENCODING leaf 0 0 ∧ M.length = N ∧ c.length = 4
  | prfMsg m => m.length = MSG_LEN
  | hmsg R root m => R.length = N ∧ root.length = N ∧ m.length = MSG_LEN
  | wotsSecrets l t leaf => AdrsRange l t WOTS_PRF leaf 0 0
  | forsSecrets t leaf c => AdrsRange 0 t FORS_PRF leaf 0 (c * 2 ^ A)
  | surrogates => True
  | keys b => b < 256

/-- The bytes of each input. -/
def len : Input → ℕ
  | chain .. | forsLeaf .. => 62
  | wotsPk .. => 842
  | treeNode .. | forsNode .. => 82
  | forsRoots .. => 382
  | encoding .. => 66
  | prfMsg _ => 112
  | hmsg .. => 120
  | wotsSecrets .. | forsSecrets .. | surrogates | keys _ => 74

/-- The permutation calls of absorbing each input. -/
def absorbCalls : Input → ℕ
  | wotsPk .. => 7
  | forsRoots .. => 3
  | _ => 1

/-- The shape of each input. -/
def raw (P prf S : Bytes) : Input → Raw
  | chain l t leaf i j x => .addressed P l t CHAIN leaf i j x
  | wotsPk l t leaf e => .addressed P l t WOTS_PK leaf 0 0 e
  | treeNode l t z i x => .addressed P l t TREE 0 z i x
  | forsLeaf t leaf i x => .addressed P 0 t FORS_TREE leaf 0 i x
  | forsNode t leaf z i x => .addressed P 0 t FORS_TREE leaf z i x
  | forsRoots t leaf r => .addressed P 0 t FORS_ROOTS leaf 0 0 r
  | encoding l t leaf M c => .addressed P l t ENCODING leaf 0 0 (M ++ c)
  | prfMsg m => .prfMsg prf P m
  | hmsg R root m => .hmsg R P root m
  | wotsSecrets l t leaf => .addressed P l t WOTS_PRF leaf 0 0 S
  | forsSecrets t leaf c => .addressed P 0 t FORS_PRF leaf 0 (c * 2 ^ A) S
  | surrogates => .addressed P 2 0 SURROGATE 0 0 0 S
  | keys b => .addressed (TAG ++ List.replicate 8 0 ++ be 1 b) 0 0 KEYS 0 0 0 S

variable {P prf S : Bytes}

theorem bytes_eq_raw (u : Input) : u.bytes P prf S = (u.raw P prf S).bytes := by
  cases u <;> simp [bytes, raw, Raw.bytes, List.append_assoc]

theorem pad_ne_zero (u : Input) : u.pad ≠ 0 := by
  unfold pad
  split <;> decide

theorem raw_WF (hP : P.length = N) (hS : S.length = 32) {u : Input} (hu : u.WF) :
    (u.raw P prf S).WF P prf := by
  cases u with
  | chain l t leaf i j x =>
    exact ⟨hP, hu.1, Or.inl ⟨by decide, by decide, by rw [hu.2]; decide⟩⟩
  | wotsPk l t leaf e => exact ⟨hP, hu.1.range, Or.inr ⟨rfl, rfl, rfl, hu.1, by rw [hu.2]; decide⟩⟩
  | treeNode l t z i x =>
    exact ⟨hP, hu.1, Or.inl ⟨by decide, by decide, by rw [hu.2]; decide⟩⟩
  | forsLeaf t leaf i x =>
    exact ⟨hP, hu.1, Or.inl ⟨by decide, by decide, by rw [hu.2]; decide⟩⟩
  | forsNode t leaf z i x =>
    exact ⟨hP, hu.2.1, Or.inl ⟨by decide, by decide, by rw [hu.2.2]; decide⟩⟩
  | forsRoots t leaf r =>
    exact ⟨hP, hu.1.range, Or.inr ⟨rfl, rfl, rfl, hu.1, by rw [hu.2]; decide⟩⟩
  | encoding l t leaf M c =>
    exact ⟨hP, hu.1, Or.inl ⟨by decide, by decide, by
      rw [List.length_append, hu.2.1, hu.2.2]; decide⟩⟩
  | prfMsg m => exact ⟨rfl, rfl, hu⟩
  | hmsg R root m => exact ⟨hu.1, rfl, hu.2.1, hu.2.2⟩
  | wotsSecrets l t leaf =>
    exact ⟨hP, hu, Or.inl ⟨by decide, by decide, by rw [hS]; decide⟩⟩
  | forsSecrets t leaf c =>
    exact ⟨hP, hu, Or.inl ⟨by decide, by decide, by rw [hS]; decide⟩⟩
  | surrogates =>
    exact ⟨hP, by norm_num [AdrsRange, SURROGATE], Or.inl ⟨by decide, by decide, by rw [hS]; decide⟩⟩
  | keys b =>
    exact ⟨by simp [length_TAG, length_be], by norm_num [AdrsRange, KEYS],
      Or.inl ⟨by decide, by decide, by rw [hS]; decide⟩⟩

/-- An honest input is determined by its shape. -/
theorem raw_inj {u v : Input} (hu : u.WF) (hv : v.WF) (h : u.raw P prf S = v.raw P prf S) :
    u = v := by
  cases u <;> cases v <;>
    simp [raw, CHAIN, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF, ENCODING,
      SURROGATE, KEYS] at h ⊢ <;> simp only [WF] at hu hv
  all_goals first
    | exact h
    | exact absurd h.2.2.1 (Nat.ne_of_lt hv.1)
    | exact absurd h.2.2.1 (Nat.ne_of_gt hu.1)
    | exact ⟨h.1, h.2.1, h.2.2.1, List.append_inj h.2.2.2 (hu.2.1.trans hv.2.1.symm)⟩
    | exact be_inj (by simpa using hu) (by simpa using hv) h

/-- Distinct honest inputs are distinct byte strings, across both functions. -/
theorem bytes_injective (hP : P.length = N) (hprf : prf.length = 32) (hS : S.length = 32)
    {u v : Input} (hu : u.WF) (hv : v.WF) (h : u.bytes P prf S = v.bytes P prf S) : u = v :=
  raw_inj hu hv (Raw.bytes_inj hP hprf (raw_WF hP hS hu) (raw_WF hP hS hv)
    (by rwa [← bytes_eq_raw, ← bytes_eq_raw]))

/-- The exact lengths: 62, 842, 82, 62, 82, 382, 66, 112, 120 and 74 for SHAKE. -/
theorem length_bytes (hP : P.length = N) (hprf : prf.length = 32) (hS : S.length = 32) {u : Input}
    (hu : u.WF) : (u.bytes P prf S).length = u.len := by
  cases u <;> simp only [WF] at hu <;>
    simp_all [bytes, len, length_adrs, length_FRAME, length_TAG, length_be, N, V, K, MSG_LEN]

theorem keccak256With_calls_input (hP : P.length = N) (hprf : prf.length = 32)
    (hS : S.length = 32) {u : Input} (hu : u.WF) (hk : u.isShake = false)
    (f : Model.KeccakState → Model.KeccakState) :
    (keccak256With (tick f) (u.bytes P prf S)).2 = u.absorbCalls := by
  rw [keccak256With_calls, length_bytes hP hprf hS hu]
  cases u <;> simp_all [isShake, len, absorbCalls]

theorem shake256With_calls_input (hP : P.length = N) (hprf : prf.length = 32)
    (hS : S.length = 32) {u : Input} (hu : u.WF) (hk : u.isShake = true)
    (f : Model.KeccakState → Model.KeccakState) (L : ℕ) :
    (shake256With (tick f) (u.bytes P prf S) L).2 = 1 + (L - 1) / 136 := by
  rw [shake256With_calls, length_bytes hP hprf hS hu]
  cases u <;> simp_all [isShake, len]

/-- SHAKE rows of the table: key expansion 52 bytes in 1 call, standard surrogates 200 in 2, one WOTS
key 800 in 6, one FORS tree 20,480 in 151. -/
theorem shake_calls_table :
    1 + (N + 32 - 1) / 136 = 1 ∧ 1 + ((20 - Profile.standard.b) * N - 1) / 136 = 2 ∧
      1 + (V * N - 1) / 136 = 6 ∧ 1 + (2 ^ A * N - 1) / 136 = 151 := by
  decide

/-- Two root inputs at one address whose payloads agree on their first 94 bytes. -/
def SharedFirstBlock : Input → Input → Prop
  | wotsPk l t leaf e, wotsPk l' t' leaf' e' => l = l' ∧ t = t' ∧ leaf = leaf' ∧ e.take 94 = e'.take 94
  | forsRoots t leaf r, forsRoots t' leaf' r' => t = t' ∧ leaf = leaf' ∧ r.take 94 = r'.take 94
  | _, _ => False

/-- Only `WOTS_PK` and `FORS_ROOTS` inputs have 94 payload bytes or more. -/
theorem root_of_raw (hS : S.length = 32) {u : Input} (hu : u.WF) {pre : Bytes}
    {l t ty kp w2 w3 : ℕ} {x : Bytes} (h : u.raw P prf S = .addressed pre l t ty kp w2 w3 x)
    (hx : 94 ≤ x.length) :
    (u = wotsPk l t kp x ∧ ty = WOTS_PK) ∨ (u = forsRoots t kp x ∧ l = 0 ∧ ty = FORS_ROOTS) := by
  cases u <;> simp only [raw, Raw.addressed.injEq, reduceCtorEq] at h <;> simp only [WF] at hu
  all_goals first
    | (obtain ⟨-, rfl, rfl, rfl, rfl, -, -, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩)
    | (obtain ⟨-, rfl, rfl, rfl, rfl, -, -, rfl⟩ := h; exact Or.inr ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨-, -, -, -, -, -, -, rfl⟩ := h
       first
        | (rw [hS] at hx; omega)
        | (simp only [List.length_append, hu.2.1, hu.2.2, N] at hx; omega)
        | (rw [hu.2] at hx; simp [N] at hx))

theorem shared_of_shares (hS : S.length = 32) {u v : Input} (hu : u.WF) (hv : v.WF)
    (h : (u.raw P prf S).Shares (v.raw P prf S)) : u.SharedFirstBlock v := by
  obtain ⟨pre, l, t, ty, kp, w2, w3, x, y, hu', hv', hx, hy, hxy⟩ := h
  rcases root_of_raw hS hu hu' hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases root_of_raw hS hv hv' hy with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · exact ⟨rfl, rfl, rfl, hxy⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨rfl, rfl, hxy⟩

/-- **First permutation inputs.** Under `GoodKey P prf`, two honest inputs have the same first
permutation input exactly when they are equal or are root inputs at one address sharing their first
96 payload bytes. -/
theorem firstInput_eq_iff (hP : P.length = N) (hprf : prf.length = 32) (hS : S.length = 32)
    (hk : GoodKey P prf) {u v : Input} (hu : u.WF) (hv : v.WF) :
    u.firstInput P prf S = v.firstInput P prf S ↔ u = v ∨ u.SharedFirstBlock v := by
  constructor
  · intro h
    rw [firstInput, firstInput, firstInput_inj, bytes_eq_raw, bytes_eq_raw] at h
    rcases Raw.firstBlock_eq hP hprf hk (raw_WF hP hS hu) (raw_WF hP hS hv) (pad_ne_zero u)
      (pad_ne_zero v) h with ⟨hb, -⟩ | hsh
    · exact Or.inl (raw_inj hu hv (Raw.bytes_inj hP hprf (raw_WF hP hS hu) (raw_WF hP hS hv) hb))
    · exact Or.inr (shared_of_shares hS hu hv hsh)
  · rintro (rfl | hsh)
    · rfl
    have hu' := length_bytes hP hprf hS hu
    have hv' := length_bytes hP hprf hS hv
    rw [firstInput, firstInput, firstInput_inj]
    cases u <;> cases v <;> simp only [SharedFirstBlock] at hsh
    · obtain ⟨rfl, rfl, rfl, he⟩ := hsh
      simp only [len] at hu' hv'
      rw [firstBlock_eq_iff_of_le (by omega) (by omega)]
      simp only [bytes]
      rw [take_append_eq (by simp [hP, length_adrs, N]), take_append_eq (by simp [hP, length_adrs, N])]
      simp only [List.length_append, hP, length_adrs]
      rw [show 136 - (N + 22) = 94 from rfl, he]
    · obtain ⟨rfl, rfl, he⟩ := hsh
      simp only [len] at hu' hv'
      rw [firstBlock_eq_iff_of_le (by omega) (by omega)]
      simp only [bytes]
      rw [take_append_eq (by simp [hP, length_adrs, N]), take_append_eq (by simp [hP, length_adrs, N])]
      simp only [List.length_append, hP, length_adrs]
      rw [show 136 - (N + 22) = 94 from rfl, he]

/-- The SHAKE inputs: 74 bytes, the seed at `[42:74]`, padded to `bytes ‖ 0x1F ‖ 0^60 ‖ 0x80`. -/
theorem drop_42_shake (hP : P.length = N) {u : Input} (hk : u.isShake = true) :
    (u.bytes P prf S).drop 42 = S := by
  cases u <;> simp only [isShake, reduceCtorEq] at hk <;> simp only [bytes] <;>
    exact List.drop_left' (by simp [hP, length_adrs, length_TAG, length_be, N])

theorem firstBlock_shake (hP : P.length = N) (hprf : prf.length = 32) (hS : S.length = 32)
    {u : Input} (hu : u.WF) (hk : u.isShake = true) :
    firstBlock u.pad (u.bytes P prf S) = u.bytes P prf S ++ [0x1F] ++ List.replicate 60 0 ++ [0x80] := by
  rw [firstBlock_of_length_74 (by rw [length_bytes hP hprf hS hu]; cases u <;> simp_all [isShake, len])]
  simp [pad, hk, shakePadFirst]

/-- The type byte of a SHAKE input, byte 29, is `5`, `6`, `8` or `9` (neither `WOTS_PK` nor
`FORS_ROOTS`). -/
theorem getElem?_29_shake (hP : P.length = N) {u : Input} (hk : u.isShake = true) :
    (u.bytes P prf S)[29]? = some 5 ∨ (u.bytes P prf S)[29]? = some 6 ∨
      (u.bytes P prf S)[29]? = some 8 ∨ (u.bytes P prf S)[29]? = some 9 := by
  rw [bytes_eq_raw]
  cases u <;> simp only [isShake, reduceCtorEq] at hk <;> simp only [raw] <;>
    rw [Raw.getElem?_29 (by simp [hP, length_TAG, length_be, N])] <;> decide

/-- The type byte of a root input: `WOTS_PK` or `FORS_ROOTS`. -/
theorem getElem?_29_wotsPk (hP : P.length = N) (l t leaf : ℕ) (e : Bytes) :
    ((wotsPk l t leaf e).bytes P prf S)[29]? = some 1 := by
  rw [bytes_eq_raw, raw, Raw.getElem?_29 hP]
  rfl

theorem getElem?_29_forsRoots (hP : P.length = N) (t leaf : ℕ) (r : Bytes) :
    ((forsRoots t leaf r).bytes P prf S)[29]? = some 4 := by
  rw [bytes_eq_raw, raw, Raw.getElem?_29 hP]
  rfl

end Input

/-- The deterministic layout of the key `(P, prf, S)`: first permutation inputs of honest inputs meet
only for equal inputs or root inputs at one address sharing their first block. -/
def GoodLayout (P prf S : Bytes) : Prop :=
  ∀ u v : Input, u.WF → v.WF →
    (u.firstInput P prf S = v.firstInput P prf S ↔ u = v ∨ u.SharedFirstBlock v)

theorem goodLayout_of_goodKey {P prf S : Bytes} (hP : P.length = N) (hprf : prf.length = 32)
    (hS : S.length = 32) (hk : GoodKey P prf) : GoodLayout P prf S :=
  fun _ _ hu hv ↦ Input.firstInput_eq_iff hP hprf hS hk hu hv

end leanSphincs.Quantum.Layout

