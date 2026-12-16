module

public import Proof.Geas.ABI
public import Proof.Geas.Artifact
public import Proof.Geas.Dispatch
public import Proof.Geas.Sound
public import Proof.Geas.Verify
public import Proof.Evm.Concrete
public import Proof.Evm.HashDomain

@[expose] public section
namespace leanSphincs
open Evm OracleComp

/-- Observable result of the Geas `verify(bytes,bytes,bytes)` dispatcher.
Ill-formed calls revert, decoded length errors return false, and the fixed
layout is evaluated by the normative verifier with concrete Keccak. -/
def geasResult (c : Input) : SmallStep.Halt :=
  (Geas.dispatch c).elim (.revert []) fun ok => .ret (answer (ok &&
    Id.run (simulateQ keccakOracle (Spec.verify
      (high (load c.data 132) ++ high (load c.data 152))
      (bytes (load c.data 228) ++ (bytes (load c.data 260)).take 8)
      ((c.data.drop 324).take 6772)))))

namespace Evm.Geas
open Spec

/-- Execution with the interpreter's own hash operation, even if opaque. -/
def resultFor (H : Hashes Id) (c : Input) : SmallStep.Halt :=
  (dispatch c).elim (.revert []) fun ok => .ret (answer (ok &&
    check H ((c.data.drop 324).take 6772) (load c.data 132) (load c.data 152)
      (load c.data 228) (load c.data 260)))

theorem run (H : Hashes Id) (c : Input) : Done H c 0 [] zero (resultFor H c) 76378 := by
  obtain ⟨accept, reject, revert⟩ := dispatch_run H c
  unfold resultFor
  cases h : dispatch c with
  | none => exact .more (revert h) (by decide)
  | some ok =>
    cases ok with
    | false => exact .more (reject h) (by decide)
    | true =>
      obtain ⟨start, size⟩ := accept h
      simp only [Option.elim_some, Bool.true_and]
      exact .pre start (check_run H c _ (data_of_size c size))

private theorem check_congr {H K : Hashes Id} (eq : VerifierHashes H K)
    (sig : Bytes) (hs : sig.length = 6772) (p r m n : Wd) :
    check H sig p r m n = check K sig p r m n := by
  simp only [check, eq.digest_eq, eq.forest_eq sig hs,
    eq.layer_eq sig p _ _ _ _ 3760 5 (by omega), eq.layer_eq sig p _ _ _ _ 4664 5 (by omega),
    eq.layer_eq sig p _ _ _ _ 5568 20 (by omega)]

private theorem dispatch_congr (d : Option Bool) (x y : Bool) (h : d = some true → x = y) :
    d.elim (SmallStep.Halt.revert []) (fun ok => .ret (answer (ok && x))) =
    d.elim (SmallStep.Halt.revert []) (fun ok => .ret (answer (ok && y))) := by
  rcases d with _ | (_ | _)
  · rfl
  · rfl
  · rw [h rfl]

theorem result_early (H : Hashes Id) (c : Input) (h : dispatch c ≠ some true) :
    resultFor H c = geasResult c := by
  unfold resultFor geasResult
  exact dispatch_congr _ _ _ (fun e => (h e).elim)

theorem result_eq {H : Hashes Id} (eq : VerifierHashes H concrete) (c : Input) :
    resultFor H c = geasResult c := by
  unfold resultFor geasResult
  refine dispatch_congr _ _ _ fun h => ?_
  have hs := (data_of_size c ((dispatch_run H c).1 h).2).len
  rw [Evm.Concrete.verify, check_congr eq _ hs, check_eq concrete concrete_sized _ _ _ _ _ hs]

private theorem exec_iff {H : Hashes Id} {c : Input} {out : SmallStep.Halt} {cost gas : ℕ}
    (done : Done H c 0 [] zero out cost) (hg : cost + memCost limit ≤ gas) (halt : SmallStep.Halt) :
    Exec deployed H c (SmallStep.start gas) halt ↔ halt = out := by
  have h := Done.sound layout done hg
  exact ⟨fun k => k.unique h, fun k => k.symm ▸ h⟩

theorem runtime (H : Hashes Id) (c : Input) (gas : ℕ) (hg : 76552 ≤ gas) (halt : SmallStep.Halt) :
    Exec deployed H c (SmallStep.start gas) halt ↔ halt = resultFor H c :=
  exec_iff (run H c) hg halt

open Dispatch

theorem dispatch_wrong_length (c : Input) (head : admitted c)
    (hp : inBounds c 4) (hm : inBounds c 36) (hs : inBounds c 68)
    (wrong : ¬ correctLengths c) : dispatch c = some false := by
  have miss : ¬ canonical c := by
    rintro ⟨_, p, m, s, lp, lm, ls⟩
    apply wrong
    unfold correctLengths argLen
    rw [p, m, s]
    exact ⟨lp, lm, ls⟩
  rw [dispatch, ite_eq_left head, ite_eq_right miss, ite_eq_left ⟨hp, hm, hs, wrong⟩]

theorem dispatch_noncanonical (c : Input) (head : admitted c) (lengths : correctLengths c)
    (offsets : ¬ (load c.data 4 = 96 ∧ load c.data 36 = 192 ∧ load c.data 68 = 288)) :
    dispatch c = none := by
  have miss : ¬ canonical c := by
    rintro ⟨_, p, m, s, _⟩
    exact offsets ⟨p, m, s⟩
  rw [dispatch, ite_eq_left head, ite_eq_right miss, ite_eq_right (fun h => h.2.2.2 lengths)]

end Evm.Geas

/-- From frame entry, for every calldata and call value, the pinned bytecode
halts with exactly the indicated result. The bound includes memory expansion. -/
theorem geas_runtime (c : Input) (gas : ℕ) (hg : 76552 ≤ gas) (halt : SmallStep.Halt) :
    Geas.Exec Geas.deployed concrete c (SmallStep.start gas) halt ↔ halt = geasResult c := by
  rw [Geas.runtime _ _ _ hg, Geas.result_eq (fun _ _ => rfl)]

/-- Any in-bounds offsets are allowed here, even if they overlap. A wrong
dynamic length returns a normal ABI false, not a revert. -/
theorem geas_wrong_length (H : Spec.Hashes Id) (c : Input) (head : Geas.Dispatch.admitted c)
    (hp : Geas.Dispatch.inBounds c 4) (hm : Geas.Dispatch.inBounds c 36)
    (hs : Geas.Dispatch.inBounds c 68) (wrong : ¬ Geas.Dispatch.correctLengths c)
    (gas : ℕ) (hg : 674 ≤ gas) (halt : SmallStep.Halt) :
    Geas.Exec Geas.deployed H c (SmallStep.start gas) halt ↔ halt = .ret (answer false) :=
  Geas.exec_iff ((Geas.dispatch_run H c).2.1
    (Geas.dispatch_wrong_length c head hp hm hs wrong)) hg halt

/-- The correct dynamic lengths do not suffice: any noncanonical head
offset causes an empty revert, whether or not the payloads fit. -/
theorem geas_noncanonical_reverts (H : Spec.Hashes Id) (c : Input) (head : Geas.Dispatch.admitted c)
    (lengths : Geas.Dispatch.correctLengths c)
    (offsets : ¬ (load c.data 4 = 96 ∧ load c.data 36 = 192 ∧ load c.data 68 = 288))
    (gas : ℕ) (hg : 674 ≤ gas) (halt : SmallStep.Halt) :
    Geas.Exec Geas.deployed H c (SmallStep.start gas) halt ↔ halt = .revert [] :=
  Geas.exec_iff ((Geas.dispatch_run H c).2.2
    (Geas.dispatch_noncanonical c head lengths offsets)) hg halt

/-- The two 24-byte padding regions are present in calldata but do not
contribute to verification, even when every padding byte is nonzero. -/
theorem geas_verify_dirty_padding (pk msg sig extra padPk padMsg : Spec.Bytes)
    (hp : pk.length = 40) (hm : msg.length = 40) (hs : sig.length = 6772)
    (hpp : padPk.length = 24) (hpm : padMsg.length = 24) (fits : 7096 + extra.length < 2^256)
    (gas : ℕ) (hg : 76552 ≤ gas) (halt : SmallStep.Halt) :
    Geas.Exec Geas.deployed concrete (Geas.callDataWithPadding pk msg sig extra padPk padMsg)
      (SmallStep.start gas) halt ↔
      halt = .ret (answer (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))) := by
  obtain ⟨v,len,sel,p,m,s,lp,lm,ls,key,message,signature⟩ :=
    Geas.callDataWithPadding_ok pk msg sig extra padPk padMsg hp hm hs hpp hpm
  have h := Geas.dispatch_ok _ v (by rw [len]; omega) (by rwa [len]) sel p m s lp lm ls
  rw [geas_runtime _ _ hg, geasResult, h, Option.elim_some, Bool.true_and, key, message, signature]

/-- The ABI-encoded result agrees with `Spec.verify` for all keys, messages,
and signatures of the indicated sizes, including unpadded or padded calls. -/
theorem geas_verify (pk msg sig extra : Spec.Bytes) (hp : pk.length = 40) (hm : msg.length = 40)
    (hs : sig.length = 6772) (fits : 7096 + extra.length < 2^256)
    (gas : ℕ) (hg : 76552 ≤ gas) (halt : SmallStep.Halt) :
    Geas.Exec Geas.deployed concrete (Geas.callData pk msg sig extra) (SmallStep.start gas) halt ↔
      halt = .ret (answer (Id.run (simulateQ keccakOracle (Spec.verify pk msg sig)))) :=
  geas_verify_dirty_padding pk msg sig extra (List.replicate 24 0) (List.replicate 24 0)
    hp hm hs List.length_replicate List.length_replicate fits gas hg halt

/-- Replacing the two zero pads in the standard encoding preserves the halt. -/
theorem geas_padding_irrelevant (pk msg sig extra padPk padMsg : Spec.Bytes)
    (hp : pk.length = 40) (hm : msg.length = 40) (hs : sig.length = 6772)
    (hpp : padPk.length = 24) (hpm : padMsg.length = 24) (fits : 7096 + extra.length < 2^256)
    (gas : ℕ) (hg : 76552 ≤ gas) (halt : SmallStep.Halt) :
    Geas.Exec Geas.deployed concrete (Geas.callDataWithPadding pk msg sig extra padPk padMsg)
      (SmallStep.start gas) halt ↔
    Geas.Exec Geas.deployed concrete (Geas.callData pk msg sig extra) (SmallStep.start gas) halt :=
  (geas_verify_dirty_padding pk msg sig extra padPk padMsg hp hm hs hpp hpm fits gas hg halt).trans
    (geas_verify pk msg sig extra hp hm hs fits gas hg halt).symm

end leanSphincs
