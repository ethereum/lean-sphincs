module

public import Proof.Quantum.Stopped.Persistence

/-!
# Stopped-scan examples

Concrete scans over consecutive `Base` addresses with a cell landing iff its value is
`0 mod 4`: first success, success after rejections with the exact rejected predecessor,
wraparound at the top of `Base`, exhaustion, and the `L = 1` scan.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.ScanExamples

/-- Cell value: the address modulo `4`. -/
def val (d : Base) : ℕ := d.toNat % 4

/-- A cell lands when its value is `0`. -/
def lands (y : ℕ) : Bool := y == 0

/-- First success: the base cell lands and nothing else is read. -/
example : grindR lands val (window id 8 5) = [(8, 0)] := by decide

/-- Success after rejections: three rejected cells are recorded, then the landing. -/
example : grindR lands val (window id 5 6) = [(5, 1), (6, 2), (7, 3), (8, 0)] := by decide

example : accepted lands (grindR lands val (window id 5 6)) = some (8, 0) := by decide

example : firstHit lands val (window id 5 6) = 3 := by decide

/-- The predecessor `7 = 8 - 1` of the returned cell was read and rejected, and programming
the transcript over any background keeps its real value. -/
example (u : Base → ℕ) :
    ((7 : Base), val 7) ∈ grindR lands val (window id 5 6) ∧ lands (val 7) = false ∧
      program (grindR lands val (window id 5 6)) u 7 = val 7 := by
  have h := window_pred_rejected id lands val 5 (L := 6) (k := 2) (by decide) (by decide) u
  have e : (5 : Base) + BitVec.ofNat 160 (2 + 1) - 1 = 7 := by decide
  simp only [id, e] at h
  exact h

/-- Re-grinding the programmed runtime on a repeated request reproduces the transcript. -/
example (u : Base → ℕ) :
    grindR lands (program (grindR lands val (window id 5 6)) u) (window id 5 6) =
      [(5, 1), (6, 2), (7, 3), (8, 0)] := by
  rw [grindR_program]
  decide

/-- Wraparound: the scan crosses from the top of `Base` to `0`. -/
example : grindR lands val (window id (-2) 4) = [(-2, 2), (-1, 3), (0, 0)] := by decide

/-- Exhaustion: every cell is rejected, the last rejection is recorded, nothing is accepted. -/
example : grindR lands val (window id 5 3) = [(5, 1), (6, 2), (7, 3)] := by decide

example : accepted lands (grindR lands val (window id 5 3)) = none := by decide

/-- `L = 1` reads one cell, landing or not. -/
example : grindR lands val (window id 5 (limit .automated)) = [(5, 1)] :=
  grindR_window_one id lands val 5

/-- A second request cannot replace an unsuccessful first ticket, even if the table
and base supplied as fresh inputs would now succeed. Both requests are charged. -/
example {D Y V : Type} [DecidableEq D] (e : Engine D Y V) (m : Req) (b c : Base)
    (f g : D → Y) (h : (e.scan m b f).answer = none) :
    let s := e.step (start f) m b f
    let t := e.step s m c g
    t.log = [(m, none), (m, none)] ∧ t.seen = s.seen ∧ t.table = s.table := by
  have hc : (e.step (start f) m b f).cache m = some (e.scan m b f) := by
    simp [Engine.step, start, Engine.commit, Engine.insert]
  dsimp only
  rw [e.step_cached _ _ _ _ hc]
  simp [Engine.step, start, Engine.repeatAt, Engine.repeatLog, Engine.commit, Engine.insert, h]

/-- Changing even just the signature encoding on a previously signed message is fresh. -/
example {D Y V : Type} [DecidableEq D] (e : Engine D Y V) (hs : e.Separate) (m : Req)
    (b : Base) (f : D → Y) (sig sig' : Spec.Bytes) (hne : sig' ≠ sig)
    (h : (e.scan m b f).answer = some sig) :
    QuantumGame.fresh ((m,sig'), (e.step (start f) m b f).log) := by
  exact e.changed (e.valid_step hs _ (e.valid_start f) m b f) (r := some sig)
    (by simp [Engine.step, start, Engine.commit, Engine.insert, h]) sig'
    (fun he ↦ hne (Option.some.inj he))

end leanSphincs.QuantumGame.Stopped.ScanExamples
