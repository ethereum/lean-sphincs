module

public import Quantum.CoverageCount
public import Proof.Scheme.DigestView
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The landing of a digest

Slice S5 of `quantum-security/qrpm-design.md` (§3.5), part 3: a uniform hash output lands
uniformly.

The event `CoverageHit` is decided by the value of one digest cell: the forger's digest is the
first `digestBytes` bytes of a Keccak-256 output, and its landing (`digestLanding`: the index
`digestIndex` and the FORS leaves `digestLeaves`) is the landing of `Quantum/CoverageCount.lean`
that the disclosures must cover. The per-cell probability of the event is therefore the
fraction of the hash outputs whose landing is covered, and this file shows it is the price of
the disclosures: the map from hash outputs to landings has *equal fibers*
(`equalFibers_outputLanding`), every landing being the image of exactly
`2^(hashOutputBits - totalHeight - forsTrees · forsHeight)` outputs.

The proof factors the map through the digest's three byte groups (the `MD` bytes of the leaves,
the `TB` bytes of the tree and the `LB` bytes of the leaf of the bottom layer, each read as a
big-endian integer by `digestInt`): the digest and the triple of group integers are in
bijection (`groupsEquiv`), the leaves are the top `forsTrees · forsHeight` bits of the first
group (a division with equal fibers followed by a bijection), and the index is built from the
residues of the other two groups (two reductions with equal fibers followed by a bijection).
`EqualFibers` composes along such chains.

The signer's landings lie in the kept subtree: `keptDisclosures` embeds disclosures on the
`2^subtreeHeight` kept instances into disclosures on all indices, which cover the same number
of landings (`coveredCount_keptDisclosures`), so that a uniform stream of kept landings and a
uniform hash output put the forger on a covered landing with probability the coverage
probability of `Quantum/CoverageCertificate.lean` (`mean_covered_outputLanding`).

**Status.** This file counts hash outputs and landings: no security bound is stated. No
theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open leanSphincs.Concrete (digestByte digestInt digestIndex digestLeaves digestTree digestKeypair
  bottomHeight_le digestBytes_le)

namespace leanSphincs.Quantum

/-! ## Maps with equal fibers -/

section EqualFibers

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

/-- Every value of `f` has exactly `c` preimages. -/
def EqualFibers (f : A → B) (c : ℕ) : Prop := ∀ b, #(univ.filter fun a ↦ f a = b) = c

theorem EqualFibers.comp {f : A → B} {g : B → C} {c₁ c₂ : ℕ} (hf : EqualFibers f c₁)
    (hg : EqualFibers g c₂) : EqualFibers (g ∘ f) (c₁ * c₂) := by
  intro c
  calc #(univ.filter fun a ↦ (g ∘ f) a = c)
      = ∑ b ∈ univ.filter (fun b ↦ g b = c),
          #((univ.filter fun a ↦ (g ∘ f) a = c).filter fun a ↦ f a = b) :=
        card_eq_sum_card_fiberwise fun a ha ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩
    _ = ∑ b ∈ univ.filter (fun b ↦ g b = c), c₁ := by
        refine sum_congr rfl fun b hb ↦ ?_
        rw [← hf b]
        congr 1
        ext a
        simp only [mem_filter, mem_univ, true_and, Function.comp]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact (mem_filter.1 hb).2, h⟩⟩
    _ = c₁ * c₂ := by rw [sum_const, hg c, smul_eq_mul, mul_comm]

theorem EqualFibers.of_equiv (e : A ≃ B) : EqualFibers e 1 := by
  intro b
  rw [card_eq_one]
  exact ⟨e.symm b, by ext a; simp [Equiv.eq_symm_apply]⟩

theorem EqualFibers.of_comp_equiv {A' : Type*} [Fintype A'] [DecidableEq A'] (e : A' ≃ A)
    {f : A → B} {c : ℕ} (h : EqualFibers (f ∘ e) c) : EqualFibers f c := by
  have h2 := (EqualFibers.of_equiv e.symm).comp h
  rw [one_mul] at h2
  convert h2 using 1
  ext a
  simp

theorem EqualFibers.prodMap {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq B']
    {f : A → B} {f' : A' → B'} {c c' : ℕ} (hf : EqualFibers f c) (hf' : EqualFibers f' c') :
    EqualFibers (Prod.map f f') (c * c') := by
  rintro ⟨b, b'⟩
  rw [← hf b, ← hf' b', ← card_product]
  congr 1
  ext ⟨a, a'⟩
  simp [Prod.ext_iff]

/-- Through a map with equal fibers, a predicate's preimage is `c` times its extent. -/
theorem EqualFibers.card_filter_comp {f : A → B} {c : ℕ} (hf : EqualFibers f c) (p : B → Prop)
    [DecidablePred p] : #(univ.filter fun a ↦ p (f a)) = c * #(univ.filter p) := by
  rw [card_eq_sum_card_fiberwise (t := univ.filter p) (f := f)
    (fun a ha ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)]
  calc ∑ b ∈ univ.filter p, #((univ.filter fun a ↦ p (f a)).filter fun a ↦ f a = b)
      = ∑ b ∈ univ.filter p, c := by
        refine sum_congr rfl fun b hb ↦ ?_
        rw [← hf b]
        congr 1
        ext a
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact (mem_filter.1 hb).2, h⟩⟩
    _ = c * #(univ.filter p) := by rw [sum_const, smul_eq_mul, mul_comm]

theorem equalFibers_fst (M q : ℕ) : EqualFibers (Prod.fst : Fin M × Fin q → Fin M) q := by
  intro i
  have h : (univ.filter fun p : Fin M × Fin q ↦ p.1 = i) = {i} ×ˢ univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [h, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

theorem equalFibers_snd (M q : ℕ) : EqualFibers (Prod.snd : Fin M × Fin q → Fin q) M := by
  intro r
  have h : (univ.filter fun p : Fin M × Fin q ↦ p.2 = r) = univ ×ˢ {r} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [h, card_product, card_singleton, card_univ, Fintype.card_fin, mul_one]

/-- The residue modulo `q` of a number below `M · q`. -/
def finMod (M q : ℕ) [NeZero q] (x : Fin (M * q)) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ (NeZero.pos q)⟩

/-- The quotient by `q` of a number below `M · q`. -/
def finDiv (M q : ℕ) [NeZero q] (x : Fin (M * q)) : Fin M :=
  ⟨x.val / q, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (mul_comm M q))⟩

theorem finMod_finProdFinEquiv (M q : ℕ) [NeZero q] (p : Fin M × Fin q) :
    finMod M q (finProdFinEquiv p) = p.2 := by
  apply Fin.ext
  show (p.2.val + q * p.1.val) % q = p.2.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

theorem finDiv_finProdFinEquiv (M q : ℕ) [NeZero q] (p : Fin M × Fin q) :
    finDiv M q (finProdFinEquiv p) = p.1 := by
  apply Fin.ext
  show (p.2.val + q * p.1.val) / q = p.1.val
  rw [Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt p.2.isLt, zero_add]

theorem equalFibers_finMod (M q : ℕ) [NeZero q] : EqualFibers (finMod M q) M := by
  refine EqualFibers.of_comp_equiv finProdFinEquiv ?_
  convert equalFibers_snd M q using 1
  funext p
  exact finMod_finProdFinEquiv M q p

theorem equalFibers_finDiv (M q : ℕ) [NeZero q] : EqualFibers (finDiv M q) q := by
  refine EqualFibers.of_comp_equiv finProdFinEquiv ?_
  convert equalFibers_fst M q using 1
  funext p
  exact finDiv_finProdFinEquiv M q p

end EqualFibers

/-! ## The bytes of a digest -/

variable [Params]

/-- Byte `j` of a digest, as an element of `Fin 256`. -/
def byteFin (digest : MessageDigest) (j : Fin digestBytes) : Fin 256 :=
  ⟨digestByte digest j, Nat.mod_lt _ (by norm_num)⟩

theorem two_pow_messageDigestBits : (2 : ℕ) ^ messageDigestBits = 256 ^ digestBytes := by
  rw [messageDigestBits, pow_mul]
  norm_num

theorem finFunctionFinEquiv_symm_apply_val' {m n : ℕ} (x : Fin (m ^ n)) (i : Fin n) :
    (finFunctionFinEquiv.symm x i : ℕ) = x / m ^ (i : ℕ) % m := rfl

/-- The digit `i` of a base-`256` expansion is byte `i`. -/
theorem digestByte_eq (digest : MessageDigest) (j : ℕ) :
    digestByte digest j = digest.toNat / 256 ^ j % 256 := by
  rw [digestByte, pow_mul]
  norm_num

/-- A digest is its bytes. -/
def digestBytesEquiv : MessageDigest ≃ (Fin digestBytes → Fin 256) where
  toFun := byteFin
  invFun bytes := BitVec.ofNat messageDigestBits (finFunctionFinEquiv bytes).val
  left_inv digest := by
    have hlt : digest.toNat < 256 ^ digestBytes :=
      lt_of_lt_of_eq digest.isLt two_pow_messageDigestBits
    have hbytes : byteFin digest = finFunctionFinEquiv.symm ⟨digest.toNat, hlt⟩ := by
      funext j
      apply Fin.ext
      rw [finFunctionFinEquiv_symm_apply_val']
      exact digestByte_eq digest j
    show BitVec.ofNat messageDigestBits (finFunctionFinEquiv (byteFin digest)).val = digest
    rw [hbytes, Equiv.apply_symm_apply]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt digest.isLt]
  right_inv bytes := by
    funext j
    apply Fin.ext
    have hlt : (finFunctionFinEquiv bytes).val < 2 ^ messageDigestBits :=
      lt_of_lt_of_eq (finFunctionFinEquiv bytes).isLt two_pow_messageDigestBits.symm
    show digestByte _ j = bytes j
    rw [digestByte_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      ← finFunctionFinEquiv_symm_apply_val', Equiv.symm_apply_apply]

/-- The big-endian integer of the `count` bytes from `start`, as an element of
`Fin (256 ^ count)`. -/
def groupInt (bytes : Fin digestBytes → Fin 256) (start count : ℕ)
    (h : start + count ≤ digestBytes) : Fin (256 ^ count) :=
  finFunctionFinEquiv fun i : Fin count ↦ bytes ⟨start + (count - 1 - i.val), by omega⟩

theorem groupInt_byteFin_val (digest : MessageDigest) (start count : ℕ)
    (h : start + count ≤ digestBytes) :
    (groupInt (byteFin digest) start count h).val = digestInt digest start count := by
  rw [groupInt, finFunctionFinEquiv_apply, digestInt]
  rfl

/-- Two byte strings with the same group integer agree on the group. -/
theorem byte_eq_of_groupInt_eq {bytes bytes' : Fin digestBytes → Fin 256} {start count : ℕ}
    (h : start + count ≤ digestBytes)
    (heq : groupInt bytes start count h = groupInt bytes' start count h) (j : Fin digestBytes)
    (hj : start ≤ j.val ∧ j.val < start + count) : bytes j = bytes' j := by
  have hf := finFunctionFinEquiv.injective heq
  have hi := congrFun hf ⟨count - 1 - (j.val - start), by omega⟩
  have hidx : start + (count - 1 - (count - 1 - (j.val - start))) = j.val := by omega
  simp only at hi
  convert hi using 2 <;> exact Fin.ext hidx.symm

theorem digestBytes_eq : digestBytes = forsMessageBytes + treeIndexBytes + leafIndexBytes := by
  rw [digestBytes]
  ring

/-- The three byte groups of a digest: the leaves' bytes, the tree's bytes, the leaf's bytes. -/
def groups (bytes : Fin digestBytes → Fin 256) :
    Fin (256 ^ forsMessageBytes) × Fin (256 ^ treeIndexBytes) × Fin (256 ^ leafIndexBytes) :=
  (groupInt bytes 0 forsMessageBytes (by rw [digestBytes_eq]; omega),
    groupInt bytes forsMessageBytes treeIndexBytes (by rw [digestBytes_eq]; omega),
    groupInt bytes (forsMessageBytes + treeIndexBytes) leafIndexBytes (by rw [digestBytes_eq]))

theorem groups_injective : Function.Injective groups := by
  intro bytes bytes' heq
  simp only [groups, Prod.mk.injEq] at heq
  funext j
  have hj : j.val < forsMessageBytes + treeIndexBytes + leafIndexBytes :=
    lt_of_lt_of_eq j.isLt digestBytes_eq
  by_cases h1 : j.val < forsMessageBytes
  · exact byte_eq_of_groupInt_eq _ heq.1 j ⟨Nat.zero_le _, by omega⟩
  by_cases h2 : j.val < forsMessageBytes + treeIndexBytes
  · exact byte_eq_of_groupInt_eq _ heq.2.1 j ⟨by omega, h2⟩
  exact byte_eq_of_groupInt_eq _ heq.2.2 j ⟨by omega, by omega⟩

theorem groups_bijective : Function.Bijective groups := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨groups_injective, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
  rw [← pow_add, ← pow_add, digestBytes_eq, add_assoc]

/-- A digest's bytes are its three group integers. -/
noncomputable def groupsEquiv : (Fin digestBytes → Fin 256) ≃
    Fin (256 ^ forsMessageBytes) × Fin (256 ^ treeIndexBytes) × Fin (256 ^ leafIndexBytes) :=
  Equiv.ofBijective groups groups_bijective

/-! ## The landing of the group integers -/

/-- The free bits of the leaves' group: its bytes beyond the `k a` bits of the leaves. -/
def leafFreeBits : ℕ := 8 * forsMessageBytes - forsTrees * forsHeight

theorem forsBits_le_eight_mul : forsTrees * forsHeight ≤ 8 * forsMessageBytes := by
  rw [forsMessageBytes]
  omega

theorem two_pow_forsMessageBytes :
    (256 : ℕ) ^ forsMessageBytes = 2 ^ (forsHeight * forsTrees) * 2 ^ leafFreeBits := by
  rw [← pow_add, leafFreeBits, mul_comm forsHeight]
  have h := forsBits_le_eight_mul
  rw [Nat.add_sub_cancel' h, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

theorem two_pow_forsHeight_pow :
    ((2 : ℕ) ^ forsHeight) ^ forsTrees = 2 ^ (forsHeight * forsTrees) :=
  (pow_mul 2 forsHeight forsTrees).symm

/-- Reading the leaves off the top bits in the order of the trees: the first tree takes the
most significant bits. -/
def reverseLeaves : (FTree → FLeaf) ≃ (FTree → FLeaf) where
  toFun f := f ∘ Fin.rev
  invFun f := f ∘ Fin.rev
  left_inv f := by funext κ; simp [Function.comp, Fin.rev_rev]
  right_inv f := by funext κ; simp [Function.comp, Fin.rev_rev]

/-- The leaves selected by the leaves' group integer. -/
def leavesOf (x : Fin (256 ^ forsMessageBytes)) : FTree → FLeaf :=
  reverseLeaves (finFunctionFinEquiv.symm (finCongr two_pow_forsHeight_pow.symm
    (finDiv (2 ^ (forsHeight * forsTrees)) (2 ^ leafFreeBits)
      (finCongr two_pow_forsMessageBytes x))))

theorem leavesOf_val (x : Fin (256 ^ forsMessageBytes)) (κ : FTree) :
    (leavesOf x κ : ℕ) = x.val / 2 ^ (8 * forsMessageBytes - forsHeight * (κ.val + 1)) %
      2 ^ forsHeight := by
  have hκ : κ.val + 1 ≤ forsTrees := κ.isLt
  have hle := forsBits_le_eight_mul
  show (finFunctionFinEquiv.symm (finCongr two_pow_forsHeight_pow.symm
    (finDiv (2 ^ (forsHeight * forsTrees)) (2 ^ leafFreeBits)
      (finCongr two_pow_forsMessageBytes x))) (Fin.rev κ) : ℕ) = _
  have hY : ((finCongr two_pow_forsHeight_pow.symm (finDiv (2 ^ (forsHeight * forsTrees))
      (2 ^ leafFreeBits) (finCongr two_pow_forsMessageBytes x)) : Fin _) : ℕ) =
      x.val / 2 ^ leafFreeBits := rfl
  rw [finFunctionFinEquiv_symm_apply_val', hY, Fin.val_rev, Nat.div_div_eq_div_mul, ← pow_mul,
    ← pow_add]
  congr 3
  have hsplit : forsHeight * (forsTrees - (κ.val + 1)) =
      forsHeight * forsTrees - forsHeight * (κ.val + 1) := Nat.mul_sub forsHeight _ _
  have h1 : forsHeight * (κ.val + 1) ≤ forsHeight * forsTrees := Nat.mul_le_mul_left _ hκ
  have h2 : forsHeight * forsTrees ≤ 8 * forsMessageBytes := by
    rw [Nat.mul_comm]
    exact hle
  rw [leafFreeBits, hsplit, Nat.mul_comm forsTrees forsHeight]
  generalize forsHeight * (κ.val + 1) = p at h1 ⊢
  generalize forsHeight * forsTrees = t at h1 h2 ⊢
  omega

theorem equalFibers_leavesOf : EqualFibers leavesOf (2 ^ leafFreeBits) := by
  have h1 : EqualFibers (finDiv (2 ^ (forsHeight * forsTrees)) (2 ^ leafFreeBits) ∘
      finCongr two_pow_forsMessageBytes) (1 * 2 ^ leafFreeBits) :=
    (EqualFibers.of_equiv _).comp (equalFibers_finDiv _ _)
  have h2 := h1.comp (EqualFibers.of_equiv
    ((finCongr two_pow_forsHeight_pow.symm).trans
      (finFunctionFinEquiv.symm.trans reverseLeaves)))
  rw [one_mul, mul_one] at h2
  exact h2

/-- The bits of the tree's group above the tree index. -/
def treeFreeBits : ℕ := 8 * treeIndexBytes - (totalHeight - bottomHeight)

/-- The bits of the leaf's group above the leaf index. -/
def leafIndexFreeBits : ℕ := 8 * leafIndexBytes - bottomHeight

theorem two_pow_treeIndexBytes :
    (256 : ℕ) ^ treeIndexBytes = 2 ^ treeFreeBits * 2 ^ (totalHeight - bottomHeight) := by
  rw [← pow_add, treeFreeBits, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  congr 1
  rw [treeIndexBytes]
  omega

theorem two_pow_leafIndexBytes :
    (256 : ℕ) ^ leafIndexBytes = 2 ^ leafIndexFreeBits * 2 ^ bottomHeight := by
  rw [← pow_add, leafIndexFreeBits, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  congr 1
  rw [leafIndexBytes]
  omega

theorem two_pow_totalHeight_split :
    (2 : ℕ) ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight = 2 ^ totalHeight := by
  rw [← pow_add, Nat.sub_add_cancel bottomHeight_le]

/-- The index selected by the tree's and the leaf's group integers. -/
def indexOf (p : Fin (256 ^ treeIndexBytes) × Fin (256 ^ leafIndexBytes)) : Index :=
  finCongr two_pow_totalHeight_split (finProdFinEquiv
    (finMod (2 ^ treeFreeBits) (2 ^ (totalHeight - bottomHeight))
        (finCongr two_pow_treeIndexBytes p.1),
      finMod (2 ^ leafIndexFreeBits) (2 ^ bottomHeight) (finCongr two_pow_leafIndexBytes p.2)))

theorem indexOf_val (p : Fin (256 ^ treeIndexBytes) × Fin (256 ^ leafIndexBytes)) :
    (indexOf p : ℕ) = p.1.val % 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight +
      p.2.val % 2 ^ bottomHeight := by
  show ((finProdFinEquiv _ : Fin _) : ℕ) = _
  rw [finProdFinEquiv_apply_val]
  simp only [finMod, finCongr_apply, Fin.val_cast]
  ring

theorem equalFibers_indexOf : EqualFibers indexOf (2 ^ treeFreeBits * 2 ^ leafIndexFreeBits) := by
  have h1 : EqualFibers (finMod (2 ^ treeFreeBits) (2 ^ (totalHeight - bottomHeight)) ∘
      finCongr two_pow_treeIndexBytes) (1 * 2 ^ treeFreeBits) :=
    (EqualFibers.of_equiv _).comp (equalFibers_finMod _ _)
  have h2 : EqualFibers (finMod (2 ^ leafIndexFreeBits) (2 ^ bottomHeight) ∘
      finCongr two_pow_leafIndexBytes) (1 * 2 ^ leafIndexFreeBits) :=
    (EqualFibers.of_equiv _).comp (equalFibers_finMod _ _)
  have h3 := (h1.prodMap h2).comp (EqualFibers.of_equiv
    (finProdFinEquiv.trans (finCongr two_pow_totalHeight_split)))
  rw [one_mul, one_mul, mul_one] at h3
  exact h3

/-! ## The landing of a digest -/

/-- The landing a digest selects: its index and its FORS leaves. -/
def digestLanding (digest : MessageDigest) : Landing Index FTree FLeaf :=
  (digestIndex digest, digestLeaves digest)

/-- The landing through the bytes and the group integers. -/
theorem digestLanding_eq :
    digestLanding = (Equiv.prodComm _ _ ∘ Prod.map leavesOf indexOf) ∘
      groupsEquiv ∘ digestBytesEquiv := by
  funext digest
  have hMD : 0 + forsMessageBytes ≤ digestBytes := by rw [digestBytes_eq]; omega
  have hTB : forsMessageBytes + treeIndexBytes ≤ digestBytes := by rw [digestBytes_eq]; omega
  have hLB : forsMessageBytes + treeIndexBytes + leafIndexBytes ≤ digestBytes := by
    rw [digestBytes_eq]
  show (digestIndex digest, digestLeaves digest) =
    (indexOf (groups (byteFin digest)).2, leavesOf (groups (byteFin digest)).1)
  simp only [groups]
  refine Prod.ext ?_ ?_
  · apply Fin.ext
    show (digestIndex digest : ℕ) = (indexOf (_, _) : ℕ)
    rw [indexOf_val, groupInt_byteFin_val, groupInt_byteFin_val]
    rfl
  · funext κ
    apply Fin.ext
    show (digestLeaves digest κ : ℕ) = (leavesOf _ κ : ℕ)
    rw [leavesOf_val, groupInt_byteFin_val]
    rfl

/-- The bits of a hash output that are not the digest's, with the index and leaves removed. -/
def digestFreeBits : ℕ := messageDigestBits - totalHeight - forsTrees * forsHeight

theorem equalFibers_digestLanding : EqualFibers digestLanding (2 ^ digestFreeBits) := by
  rw [digestLanding_eq]
  have h := ((EqualFibers.of_equiv digestBytesEquiv).comp (EqualFibers.of_equiv groupsEquiv)).comp
    ((equalFibers_leavesOf.prodMap equalFibers_indexOf).comp
      (EqualFibers.of_equiv (Equiv.prodComm _ _)))
  rw [one_mul, one_mul, mul_one] at h
  convert h using 2
  rw [← pow_add, ← pow_add, digestFreeBits, messageDigestBits, digestBytes_eq, leafFreeBits,
    treeFreeBits, leafIndexFreeBits]
  have h1 := forsBits_le_eight_mul
  have h2 : totalHeight - bottomHeight ≤ 8 * treeIndexBytes := by rw [treeIndexBytes]; omega
  have h3 : bottomHeight ≤ 8 * leafIndexBytes := by rw [leafIndexBytes]; omega
  have h4 := bottomHeight_le
  congr 1
  omega

/-! ## The landing of a hash output -/

/-- The landing of a hash output: that of the digest cut from it. -/
def outputLanding (first : HashOutput) : Landing Index FTree FLeaf :=
  digestLanding (BitVec.ofNat messageDigestBits first.toNat)

/-- A bit vector and its number. -/
def bitVecEquivFin (w : ℕ) : BitVec w ≃ Fin (2 ^ w) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv x := BitVec.ofFin_toFin x
  right_inv x := BitVec.toFin_ofFin x

theorem messageDigestBits_le_hashOutputBits : messageDigestBits ≤ hashOutputBits := by
  have h := digestBytes_le
  rw [messageDigestBits, hashOutputBits]
  omega

theorem two_pow_hashOutputBits :
    (2 : ℕ) ^ hashOutputBits =
      2 ^ (hashOutputBits - messageDigestBits) * 2 ^ messageDigestBits := by
  rw [← pow_add, Nat.sub_add_cancel messageDigestBits_le_hashOutputBits]

/-- Cutting the digest from a hash output, through the numbers. -/
theorem ofNat_toNat_eq (first : HashOutput) :
    BitVec.ofNat messageDigestBits first.toNat =
      (bitVecEquivFin messageDigestBits).symm
        (finMod (2 ^ (hashOutputBits - messageDigestBits)) (2 ^ messageDigestBits)
          (finCongr two_pow_hashOutputBits (bitVecEquivFin hashOutputBits first))) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rfl

theorem equalFibers_truncate :
    EqualFibers (fun first : HashOutput ↦ BitVec.ofNat messageDigestBits first.toNat)
      (2 ^ (hashOutputBits - messageDigestBits)) := by
  have h := (((EqualFibers.of_equiv (bitVecEquivFin hashOutputBits)).comp
    (EqualFibers.of_equiv (finCongr two_pow_hashOutputBits))).comp
      (equalFibers_finMod (2 ^ (hashOutputBits - messageDigestBits)) (2 ^ messageDigestBits))).comp
      (EqualFibers.of_equiv (bitVecEquivFin messageDigestBits).symm)
  rw [one_mul, one_mul, mul_one] at h
  convert h using 1
  funext first
  exact ofNat_toNat_eq first

/-- The free bits of a hash output: all but the index and the leaves. -/
def outputFreeBits : ℕ := hashOutputBits - totalHeight - forsTrees * forsHeight

theorem equalFibers_outputLanding : EqualFibers outputLanding (2 ^ outputFreeBits) := by
  have h := equalFibers_truncate.comp equalFibers_digestLanding
  have hfun : outputLanding =
      digestLanding ∘ fun first : HashOutput ↦ BitVec.ofNat messageDigestBits first.toNat := rfl
  rw [hfun]
  convert h using 2
  rw [← pow_add, outputFreeBits, digestFreeBits]
  congr 1
  have h1 := messageDigestBits_le_hashOutputBits
  have h2 : totalHeight + forsTrees * forsHeight ≤ messageDigestBits := by
    rw [messageDigestBits, digestBytes_eq]
    have := forsBits_le_eight_mul
    have h3 : totalHeight - bottomHeight ≤ 8 * treeIndexBytes := by rw [treeIndexBytes]; omega
    have h4 : bottomHeight ≤ 8 * leafIndexBytes := by rw [leafIndexBytes]; omega
    have h5 := bottomHeight_le
    omega
  omega

theorem card_index : Fintype.card Index = 2 ^ totalHeight := Fintype.card_fin _

theorem card_forsLeaf : Fintype.card FLeaf = 2 ^ forsHeight := Fintype.card_fin _

theorem card_forsTree : Fintype.card FTree = forsTrees := Fintype.card_fin _

/-- The hash outputs whose landing the disclosures cover: the price times all outputs. -/
theorem card_filter_covered_outputLanding (S : Disclosures Index FTree FLeaf) :
    (#(univ.filter fun first : HashOutput ↦ Covered S (outputLanding first)) : ℚ) =
      price S * 2 ^ hashOutputBits := by
  rw [equalFibers_outputLanding.card_filter_comp, price, Nat.cast_mul, Nat.cast_pow,
    card_index, card_forsLeaf, card_forsTree, coveredCount]
  have hle : totalHeight + forsTrees * forsHeight ≤ hashOutputBits := by
    have h1 := messageDigestBits_le_hashOutputBits
    have h2 := forsBits_le_eight_mul
    have h3 : totalHeight - bottomHeight ≤ 8 * treeIndexBytes := by rw [treeIndexBytes]; omega
    have h4 : bottomHeight ≤ 8 * leafIndexBytes := by rw [leafIndexBytes]; omega
    have h5 := bottomHeight_le
    rw [messageDigestBits, digestBytes_eq] at h1
    omega
  have hsplit : (2 : ℚ) ^ hashOutputBits =
      2 ^ outputFreeBits * (2 ^ totalHeight * (2 ^ forsHeight) ^ forsTrees) := by
    rw [← pow_mul, ← pow_add, ← pow_add, outputFreeBits, Nat.mul_comm forsHeight forsTrees]
    congr 1
    omega
  rw [hsplit]
  have hpos : (0 : ℚ) < 2 ^ totalHeight * (2 ^ forsHeight) ^ forsTrees := by positivity
  push_cast
  field_simp

/-! ## Disclosures on the kept subtree -/

/-- The index of a kept instance. -/
def keptIndex (j : Fin (2 ^ subtreeHeight)) : Index :=
  ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right two_pos subtreeHeight_le_total)⟩

/-- Disclosures on the kept instances, as disclosures on all indices: nothing is disclosed
outside the kept subtree. -/
def keptDisclosures (S : Disclosures (Fin (2 ^ subtreeHeight)) FTree FLeaf) :
    Disclosures Index FTree FLeaf := fun idx κ ↦
  if h : idx.val < 2 ^ subtreeHeight then S ⟨idx.val, h⟩ κ else ∅

theorem keptDisclosures_keptIndex (S : Disclosures (Fin (2 ^ subtreeHeight)) FTree FLeaf)
    (j : Fin (2 ^ subtreeHeight)) (κ : FTree) : keptDisclosures S (keptIndex j) κ = S j κ := by
  simp [keptDisclosures, keptIndex]

theorem covered_keptDisclosures_iff (S : Disclosures (Fin (2 ^ subtreeHeight)) FTree FLeaf)
    (v : Landing Index FTree FLeaf) :
    Covered (keptDisclosures S) v ↔
      ∃ h : v.1.val < 2 ^ subtreeHeight, Covered S (⟨v.1.val, h⟩, v.2) := by
  constructor
  · intro hv
    have hκ : ∃ κ : FTree, True := ⟨⟨0, Params.forsTrees_pos⟩, trivial⟩
    obtain ⟨κ, -⟩ := hκ
    have h := hv κ
    by_cases hlt : v.1.val < 2 ^ subtreeHeight
    · exact ⟨hlt, fun κ' ↦ by simpa [keptDisclosures, hlt] using hv κ'⟩
    · simp [keptDisclosures, hlt] at h
  · rintro ⟨h, hv⟩ κ
    simpa [keptDisclosures, h] using hv κ

theorem coveredCount_keptDisclosures (S : Disclosures (Fin (2 ^ subtreeHeight)) FTree FLeaf) :
    coveredCount (keptDisclosures S) = coveredCount S := by
  unfold coveredCount
  symm
  refine card_bij' (fun v _ ↦ (keptIndex v.1, v.2)) (fun v hv ↦
    (⟨v.1.val, ((covered_keptDisclosures_iff S v).1 (mem_filter.1 hv).2).1⟩, v.2)) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ _, (covered_keptDisclosures_iff S _).2 ⟨v.1.isLt, hv.2⟩⟩
  · intro v hv
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ _, ((covered_keptDisclosures_iff S v).1 hv.2).2⟩
  · intro v _
    rfl
  · intro v _
    rfl

theorem price_keptDisclosures (S : Disclosures (Fin (2 ^ subtreeHeight)) FTree FLeaf) :
    price (keptDisclosures S) = 2 ^ subtreeHeight / 2 ^ totalHeight * price S := by
  rw [price, price, coveredCount_keptDisclosures, card_index, Fintype.card_fin]
  have h1 : (0 : ℚ) < 2 ^ totalHeight := by positivity
  have h2 : (0 : ℚ) < 2 ^ subtreeHeight := by positivity
  have h3 : (0 : ℚ) < (Fintype.card FLeaf : ℚ) ^ Fintype.card FTree := by
    rw [card_forsLeaf]; positivity
  simp only [Fintype.card_fin]
  push_cast
  field_simp

/-- The disclosures of a stream of kept landings, on all indices. -/
theorem keptDisclosures_disclosed {n : ℕ}
    (d : Fin n → Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :
    keptDisclosures (disclosed d) = disclosed fun j ↦ (keptIndex (d j).1, (d j).2) := by
  funext idx κ
  by_cases h : idx.val < 2 ^ subtreeHeight
  · have hidx : idx = keptIndex ⟨idx.val, h⟩ := Fin.ext rfl
    rw [hidx, keptDisclosures_keptIndex]
    simp only [disclosed]
    refine congrArg (Finset.image fun j ↦ (d j).2 κ) ?_
    ext j
    simp only [mem_filter, mem_univ, true_and, keptIndex, Fin.ext_iff]
  · simp only [keptDisclosures, h, dite_false, disclosed]
    symm
    rw [image_eq_empty, filter_eq_empty_iff]
    intro j _ hj
    apply h
    rw [← hj]
    exact (d j).1.isLt

/-- A uniform stream of `n` kept landings and a uniform hash output: the output's landing is
covered with probability the kept-subtree factor times the expected price, which at
`n = signatureLimit` is the coverage probability of the key. -/
theorem mean_covered_outputLanding (n : ℕ) :
    (∑ d : Fin n → Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf,
        (#(univ.filter fun first : HashOutput ↦
          Covered (keptDisclosures (disclosed d)) (outputLanding first)) : ℚ) /
          2 ^ hashOutputBits) /
      (Fintype.card (Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) : ℚ) ^ n =
      2 ^ subtreeHeight / 2 ^ totalHeight *
        expectedPrice (Fin (2 ^ subtreeHeight)) FTree FLeaf n := by
  have hpow : (0 : ℚ) < 2 ^ hashOutputBits := by positivity
  simp only [card_filter_covered_outputLanding, mul_div_cancel_right₀ _ hpow.ne',
    price_keptDisclosures]
  rw [expectedPrice, ← mul_sum, mul_div_assoc, Fintype.card_prod, Fintype.card_fun]
  push_cast
  rfl

theorem mean_covered_outputLanding_signatureLimit :
    (∑ d : Fin signatureLimit → Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf,
        (#(univ.filter fun first : HashOutput ↦
          Covered (keptDisclosures (disclosed d)) (outputLanding first)) : ℚ) /
          2 ^ hashOutputBits) /
      (Fintype.card (Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) : ℚ) ^ signatureLimit =
      coverageProbability := by
  rw [mean_covered_outputLanding, coverageProbability_eq_expectedPrice]

end leanSphincs.Quantum
