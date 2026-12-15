module

public import Proof.Evm.Artifact
public import Proof.Evm.HashDomain
public import Proof.Evm.Concrete
public import Proof.Evm.Encode
public import Proof.Evm.Refine
public import Proof.Evm.SmallStep
public import Proof.Evm.Verify

@[expose] public section

namespace leanSphincs
open Evm OracleComp

/-- The result of the normative verifier over Keccak-f[1600], with the three
right-padding checks required by the contract's bytes32 interface. -/
def evmAnswer (sig : Spec.Bytes) (p r m n : Wd) : Bool :=
  decide (p <<< 160 = 0 ∧ r <<< 160 = 0 ∧ n <<< 64 = 0) &&
    Id.run (simulateQ keccakOracle (Spec.verify (high p ++ high r) (bytes m ++ (bytes n).take 8) sig))

theorem evm_answer_eq (sig : Spec.Bytes) (p r m n : Wd) :
    Evm.verify concrete sig p r m n = evmAnswer sig p r m n := by
  rw [evmAnswer, Evm.Concrete.verify, verify_eq concrete concrete_sized]

/-- The deployed image implements `Spec.verify`. The input is canonical ABI calldata
for `verify(bytes32,bytes32,bytes32,bytes32,bytes)` with zero call value. The bound
is on gas at frame entry. No signing or validity hypothesis is made on the signature. -/
theorem evm_equivalence (sig : Spec.Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (gas : ℕ) (hg : 91194 ≤ gas) :
    Encodes image runtime ∧ ∀ out : Spec.Bytes,
      Returns image concrete (abi sig p r m n) gas out ↔ out = answer (evmAnswer sig p r m n) := by
  have run := run_verify concrete sig p r m n hs gas hg
  rw [evm_answer_eq] at run
  exact ⟨runtime_encoded, fun _ => ⟨fun h => h.unique run, fun h => h.symm ▸ run⟩⟩

/-- Byte-string interface: for every 40-byte public key and message the sole normal
return value is the ABI encoding of `Spec.verify` evaluated with real Keccak-f. -/
theorem evm_verify (pk m sig : Spec.Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (gas : ℕ) (hg : 91194 ≤ gas) (out : Spec.Bytes) :
    Returns image concrete (Evm.call pk m sig) gas out ↔
      out = answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig))) := by
  obtain ⟨hp, ep⟩ := padded20 (pk.take 20) (by simp [hpk])
  obtain ⟨hr, er⟩ := padded20 (pk.drop 20) (by simp [hpk])
  obtain ⟨hn, en⟩ := padded8 (m.drop 32) (by simp [hm])
  rw [Evm.call, (evm_equivalence sig _ _ _ _ hs gas hg).2 out, evmAnswer, ep, er, en,
    bytes_word (m.take 32) (by simp [hm]), List.take_append_drop, List.take_append_drop]
  simp only [hp, hr, hn, and_self, decide_true, Bool.true_and]

/-- `none` means empty REVERT. A decoded but invalid signature gives `some false`. -/
def evmResult (c : Input) : Option Bool :=
  (decode c).map fun sig => evmAnswer sig (load c.data 4) (load c.data 36)
    (load c.data 68) (load c.data 100)

/-- Arbitrary calldata and call value, including noncanonical offsets, padding and trailing bytes. -/
theorem evm_calldata (c : Input) (gas : ℕ) (hg : 91194 ≤ gas) :
    Encodes image deployed ∧
    (Rejects concrete c 0 [] zero 276 ↔ evmResult c = none) ∧
    ∀ out, Returns image concrete c gas out ↔ (evmResult c).map answer = some out := by
  refine ⟨runtime_eq_deployed ▸ runtime_encoded, ?_⟩
  unfold evmResult
  cases h : decode c with
  | none =>
    have rev := dispatch_invalid concrete c h
    exact ⟨iff_of_true rev rfl, fun _ => iff_of_false rev.not_returns (by simp)⟩
  | some sig =>
    have run := run_decoded concrete c sig h gas hg
    rw [evm_answer_eq] at run
    refine ⟨iff_of_false (fun rev => rev.not_returns run) (by simp), fun out => ?_⟩
    rw [Option.map_some, Option.map_some, Option.some.injEq]
    exact ⟨fun r => run.unique r, fun e => e ▸ run⟩

/-- Run PR #90's literal deployed bytes, not the disassembler's basic blocks.
For every input the instruction-level machine halts with exactly this outcome. -/
theorem evm_runtime (c : Input) (gas : ℕ) (hg : 91194 ≤ gas) (halt : SmallStep.Halt) :
    SmallStep.Exec deployed concrete c (SmallStep.start gas) halt ↔
      halt = (evmResult c).elim (.revert []) (fun v => .ret (answer v)) := by
  obtain ⟨enc, rev, ret⟩ := evm_calldata c gas hg
  cases h : evmResult c with
  | none =>
    rw [← runtime_eq_deployed]
    exact SmallStep.rejects_unique (rev.mpr h)
      (Nat.le_trans (by decide : 276 + memCost 950 ≤ 91194) hg) halt
  | some v =>
    exact SmallStep.returns_unique enc ((ret (answer v)).mpr (by rw [h]; rfl)) halt

/-- Canonical calls on the compiler bytes, with no intermediate ABI or block relation. -/
theorem evm_call_runtime (pk m sig : Spec.Bytes) (hp : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : ℕ) (hg : 91194 ≤ g) (halt : SmallStep.Halt) :
    SmallStep.Exec deployed concrete (Evm.call pk m sig) (SmallStep.start g) halt ↔
      halt = .ret (answer (Id.run (simulateQ keccakOracle (Spec.verify pk m sig)))) := by
  have run := (evm_verify pk m sig hp hm hs g hg _).mpr rfl
  exact SmallStep.returns_unique (evm_calldata (Evm.call pk m sig) g hg).1 run halt

/-- A wrong-length signature in an otherwise well-formed call returns false, not REVERT. -/
theorem evm_wrong_length (sig : Spec.Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (bad : sig.length ≠ 6772) (g : ℕ) (hg : 91194 ≤ g) :
    SmallStep.Exec deployed concrete (abi sig p r m n) (SmallStep.start g) (.ret (answer false)) := by
  have run := run_verify concrete sig p r m n hs g hg
  rw [Evm.verify, ite_eq_left bad] at run
  exact (SmallStep.returns_unique (evm_calldata (abi sig p r m n) g hg).1 run _).mpr rfl

/-- Once the head words and the bytes slice are fixed, no other bytes can affect verification. -/
theorem evm_layout_independent (a b : Input) (hs : decode a = decode b)
    (hp : load a.data 4 = load b.data 4) (hr : load a.data 36 = load b.data 36)
    (hm : load a.data 68 = load b.data 68) (hn : load a.data 100 = load b.data 100)
    (g : ℕ) (hg : 91194 ≤ g) (out : Spec.Bytes) :
    Returns image concrete a g out ↔ Returns image concrete b g out := by
  rw [(evm_calldata a g hg).2.2, (evm_calldata b g hg).2.2]
  simp only [evmResult, hs, hp, hr, hm, hn]

/-- For the 160-bit instance, a true return implies both a fixed-size signature
and a true result from the normative verifier. No signing hypothesis is used. -/
theorem evm_accepts (pk m sig : Spec.Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : ℕ) (hg : 91194 ≤ g) :
    Returns image concrete (Evm.call pk m sig) g (answer true) ↔
      sig.length = 6772 ∧ (Evm.call pk m sig).data.length = 6980 ∧
      Id.run (simulateQ keccakOracle (Spec.verify pk m sig)) = true := by
  have diff : answer true ≠ answer false := by decide +kernel
  constructor
  · intro h
    have len : sig.length = 6772 := by
      by_contra bad
      unfold Evm.call at h
      have run := run_verify concrete sig (padded (pk.take 20) 12) (padded (pk.drop 20) 12)
        (word (m.take 32)) (padded (m.drop 32) 24) hs g hg
      rw [Evm.verify, ite_eq_left bad] at run
      exact diff (h.unique run)
    refine ⟨len, by simp [Evm.call, abi, length_be, length_bytes, len], ?_⟩
    rw [evm_verify pk m sig hpk hm hs g hg] at h
    cases hres : Id.run (simulateQ keccakOracle (Spec.verify pk m sig)) with
    | false => rw [hres] at h; exact False.elim (diff h)
    | true => rfl
  · rintro ⟨_, _, ok⟩
    rw [evm_verify pk m sig hpk hm hs g hg, ok]

end leanSphincs
