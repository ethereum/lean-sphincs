module

public import Proof.V2.Front.World

@[expose] public section

/-!
# The adversary as a strategy, and its run in the eager world (BLUEPRINT §5.1; PLAN-FRONTEND §1.1)

`toStrat` turns an adversary into a strategy of the front end's game `game` (`World.lean`): key generation, then
draws, hash queries and signing queries as actions, the verifier's hash queries, and a final `halt` with the
game's outcome. `eagerReach` is the probability that the run of a strategy in the eager world at one sample
reaches a set of states; `Won` is the set of runs that halted with a win.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-! ## The adversary as a strategy -/

/-- The answer of the last step, if it was the action `a`. -/
noncomputable def lastAns (a : Act) (s : World) : Option a.Ans :=
  match s.hist.getLast? with
  | some ⟨a', x⟩ => if h : a' = a then some (h ▸ x) else none
  | none => none

/-- A hash computation as a strategy of hash queries, then `k` of its output. -/
noncomputable def hashStrat {α : Type} (k : α → game.Strategy) : OracleComp HashSpec α → game.Strategy :=
  OracleComp.construct (C := fun _ => game.Strategy) k fun y _ rec =>
    .move (Act.hash y) fun s => match lastAns (.hash y) s with
      | some h => rec h
      | none => .stop

/-- The adversary's interaction as a strategy, with the signing log so far: draws, hash queries and signing
queries are actions; a signing query beyond the `N`-th stops the run (such a run loses); the forgery is verified
by hash queries and the run halts with the game's outcome. -/
noncomputable def advStrat (pk : PublicKey) :
    OracleComp (OracleWorld + SigningSpec) SignedMessage → QueryLog SigningSpec → game.Strategy :=
  OracleComp.construct (C := fun _ => QueryLog SigningSpec → game.Strategy)
    (fun forgery log => hashStrat
      (fun verified => .move (Act.halt (decide (SigningTranscript.Valid log ∧
        ¬ SigningTranscript.Contains log forgery) && verified)) fun _ => .stop)
      (Concrete.verify pk forgery.message forgery.signature))
    fun t _ rec log =>
      match t, rec with
      | .inl (.inl n), rec => .move (Act.draw n) fun s => match lastAns (.draw n) s with
          | some u => rec u log
          | none => .stop
      | .inl (.inr y), rec => .move (Act.hash y) fun s => match lastAns (.hash y) s with
          | some h => rec h log
          | none => .stop
      | .inr m, rec =>
          if log.length < signatureLimit then
            .move (Act.sign m) fun s => match lastAns (.sign m) s with
              | some r => rec r.2 (log ++ [⟨m, r.2⟩])
              | none => .stop
          else .stop

/-- **The adversary's strategy**: key generation, then the adversary on the public key it answers. -/
noncomputable def toStrat (adversary : Adversary) : game.Strategy :=
  .move Act.keygen fun s => match lastAns .keygen s with
    | some v => advStrat v.pk (adversary.main v.pk) []
    | none => .stop

/-! ## The eager world's run -/

/-- The probability that the run of a strategy in the eager world at the sample `ω`, from `s`, reaches a state in
`E` (states in `E` absorb). As in `World.step`, an action that does not take effect leaves the state unchanged. -/
noncomputable def eagerReach (E : World → Prop) (ω : Sample) : game.Strategy → World → ℝ≥0∞
  | .stop, s => if E s then 1 else 0
  | .move a next, s => if E s then 1 else if s.Live a then
      expect (s.ansAt ω a) fun ans => eagerReach E ω (next (s.extend a ω ans)) (s.extend a ω ans)
    else eagerReach E ω (next s) s

/-- The run halted with a win. -/
def Won (s : World) : Prop := s.hist.getLast? = some ⟨Act.halt true, ()⟩

theorem eagerReach_le_one (E : World → Prop) (ω : Sample) :
    ∀ (σ : game.Strategy) (s : World), eagerReach E ω σ s ≤ 1 := by
  intro σ
  induction σ with
  | stop => intro s; unfold eagerReach; split_ifs <;> simp
  | move a next ih =>
      intro s
      unfold eagerReach
      split_ifs
      · exact le_rfl
      · exact expect_le_const _ fun ans => ih _ _
      · exact ih _ _

end leanSphincs.V2
