module

public import Proof.Quantum.Results.Pack
public import Proof.Quantum.Multi.Stop

/-! # Freshness and signing budgets on a single run

Reassociating a signing entry preserves the exact replay test and the number of attempts
for the forged user. The transcript length counts all attempts, including failed ones.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

/-- Use the game's abstract message and signature equality tests for transcript membership. -/
def freshAnswer {M S : Type} [DecidableEq M] [DecidableEq S]
    (f : Fin n × M × S) (log : Model.Quantum.SigningLog n M S) : Bool :=
  decide (((f.1, f.2.1), some f.2.2) ∉ log)

/-- Evaluate the model's forgery test, depth and counters of the adversary's work on the recorded
run. The honest parties' calls of `π` are left at zero. -/
def judge (h : Multi.Honest n) (r : Run n) : Model.Quantum.GameResult :=
  ⟨(h r.1.1).verify r.1.2 && freshAnswer r.1 r.2.1, r.2.2.1,
    fun kind ↦ match kind with
      | .direct => r.2.2.2.1
      | .signingRequests => r.2.1.length
      | .targetSigningRequests => r.2.1.countP fun entry ↦ decide (entry.1.1 = r.1.1)
      | .keygen | .signer | .verifier => 0⟩

/-- A result of the game with the honest parties' calls of `π` set to zero. -/
def forget (r : Model.Quantum.GameResult) : Model.Quantum.GameResult :=
  ⟨r.won, r.depth, fun kind ↦ match kind with
    | .keygen | .signer | .verifier => 0
    | kind => r.counts kind⟩

theorem won_iff (h : Multi.Honest n) (r : Run n) :
    (judge h r).won = true ↔ Multi.wins h (Multi.resultOutput (pack r)) := by
  simp only [judge, freshAnswer, Bool.and_eq_true, decide_eq_true_iff, Multi.wins, Multi.resultOutput, pack]
  exact and_congr Iff.rfl (not_congr (List.mem_map_of_injective
    (Equiv.prodAssoc (Fin n) Req Resp).injective (l := r.2.1)
    (a := ((r.1.1, r.1.2.1), some r.1.2.2))).symm)

theorem userCount_pack (h : Multi.Honest n) (r : Run n) :
    Multi.userCount (pack r).1.1.1 (pack r) = (judge h r).counts .targetSigningRequests := by
  rw [Multi.userCount, ← List.countP_eq_length_filter, pack, List.countP_map]
  rfl

/-- With one user, every signing attempt is for the target, including failed requests. -/
theorem targetSigningRequests_one (h : Multi.Honest 1) (r : Run 1) :
    (judge h r).counts .targetSigningRequests = (judge h r).counts .signingRequests := by
  simp only [judge, List.countP_eq_length_filter]
  rw [List.filter_eq_self.2 fun e _ ↦ decide_eq_true (Subsingleton.elim e.1.1 r.1.1)]

/-- With one user, the log counts only requests for the forged user. -/
theorem logCount_one (o : Multi.Output 1) : Multi.logCount o.1.1 o.2 = o.2.length := by
  rw [Multi.logCount, List.filter_eq_self.2 fun e _ ↦ decide_eq_true (Subsingleton.elim e.1 o.1.1)]

/-- The forgery test and the signing counts of the model, read on the packed run. -/
theorem judge_iff (h : Multi.Honest n) (r : Run n) :
    ((judge h r).won = true ↔ Multi.wins h (pack r).1) ∧
    (judge h r).depth = (pack r).2.1 ∧ (judge h r).counts .direct = (pack r).2.2 ∧
    (judge h r).counts .signingRequests = (pack r).1.2.length ∧
    (judge h r).counts .targetSigningRequests = Multi.logCount (pack r).1.1.1 (pack r).1.2 := by
  refine ⟨won_iff h r, rfl, rfl, ?_, (userCount_pack h r).symm⟩
  simp [judge, pack]

end leanSphincs.QuantumGame.ModelBridge
