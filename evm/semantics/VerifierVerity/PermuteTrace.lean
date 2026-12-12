import Compiler.Keccak.Sponge

/-!
# The final addresses of Verity's Keccak circuit

`final_vstate_eq` gives the addresses `KeccakEngine.final_vstate` names, the tape positions of
the 25 output lanes. The tracer that computes them is related to a tracer that only counts
instructions (`Sim`), which the kernel runs in linear time.
-/

namespace Comparison.Ve
open KeccakEngine (Instr TracerM)

/-! ### The tracer's addresses, counting instructions instead of storing them -/

abbrev CountM := StateM Nat

def cEmit : CountM Nat := do
  let n ← get
  set (n + 1)
  return 25 + n

def cXor (_ _ : Nat) : CountM Nat := cEmit
def cXorConst (_ : Nat) : CountM Nat := cEmit
def cAnd (_ _ : Nat) : CountM Nat := cEmit
def cNot (_ : Nat) : CountM Nat := cEmit
def cRotl (_ _ : Nat) : CountM Nat := cEmit

def cTheta (A : Array Nat) : CountM (Array Nat) := do
  let mut C := Array.replicate 5 0
  let mut D := Array.replicate 5 0
  for x in [:5] do
    let mut cx := A[x]!
    for y in [1:5] do cx ← cXor cx (A[x + 5 * y]!)
    C := C.set! x cx
  for x in [:5] do
    let rot ← cRotl C[(x + 1) % 5]! 1
    let dx ← cXor C[(x + 4) % 5]! rot
    D := D.set! x dx
  let mut newA := A
  for x in [:5] do
    for y in [:5] do
      let idx := x + 5 * y
      let ax ← cXor A[idx]! D[x]!
      newA := newA.set! idx ax
  return newA

/-- The rotations, as `KeccakEngine` lists them. -/
def rotV : Array Nat :=
  #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def cRhoPi (A : Array Nat) : CountM (Array Nat) := do
  let mut A' := Array.replicate 25 0
  for x in [:5] do
    for y in [:5] do
      let i := (x + 3 * y) % 5 + 5 * x
      let rot := rotV[i]!
      let rot_idx ← if rot == 0 then pure A[i]! else cRotl A[i]! rot
      A' := A'.set! (x + 5 * y) rot_idx
  return A'

def cChi (A' : Array Nat) : CountM (Array Nat) := do
  let mut A := Array.replicate 25 0
  for x in [:5] do
    for y in [:5] do
      let idx := x + 5 * y
      let a_next1 := A'[(x + 1) % 5 + 5 * y]!
      let a_next2 := A'[(x + 2) % 5 + 5 * y]!
      let not_next1 ← cNot a_next1
      let and_res ← cAnd not_next1 a_next2
      let ax ← cXor A'[idx]! and_res
      A := A.set! idx ax
  return A

def cIota (A : Array Nat) : CountM (Array Nat) := do
  let a0 ← cXorConst A[0]!
  let A := A.set! 0 a0
  return A

def cKeccakP (A : Array Nat) : CountM (Array Nat) := do
  let mut A := A
  for _ in [:24] do
    A ← cTheta A
    A ← cRhoPi A
    A ← cChi A
    A ← cIota A
  return A

/-- A tracer program and a counting one agree on results and on the number of instructions. -/
structure Sim {α : Type} (x : TracerM α) (y : CountM α) : Prop where
  run : ∀ c : Array Instr, (x.run c).1 = (y.run c.size).1 ∧ (x.run c).2.size = (y.run c.size).2

theorem Sim.pure {α : Type} (a : α) : Sim (Pure.pure a) (Pure.pure a) := ⟨fun _ => ⟨rfl, rfl⟩⟩

theorem Sim.bind {α β : Type} {x : TracerM α} {y : CountM α} {f : α → TracerM β}
    {g : α → CountM β} (h : Sim x y) (k : ∀ a, Sim (f a) (g a)) : Sim (x >>= f) (y >>= g) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨h1, h2⟩ := h.run c
  obtain ⟨k1, k2⟩ := (k (x.run c).1).run (x.run c).2
  constructor
  · change ((f (x.run c).1).run (x.run c).2).1 = ((g (y.run c.size).1).run (y.run c.size).2).1
    rw [k1, h2, h1]
  · change ((f (x.run c).1).run (x.run c).2).2.size = ((g (y.run c.size).1).run (y.run c.size).2).2
    rw [k2, h2, h1]

theorem Sim.ite {α : Type} {p : Prop} [Decidable p] {x x' : TracerM α} {y y' : CountM α}
    (h : Sim x y) (h' : Sim x' y') : Sim (if p then x else x') (if p then y else y') := by
  split
  · exact h
  · exact h'

theorem Sim.forList {β : Type} (l : List Nat) {f : Nat → β → TracerM (ForInStep β)}
    {g : Nat → β → CountM (ForInStep β)} (h : ∀ i b, Sim (f i b) (g i b)) (b : β) :
    Sim (forIn l b f) (forIn l b g) := by
  induction l generalizing b with
  | nil => exact Sim.pure b
  | cons i l ih =>
    simp only [List.forIn_cons]
    refine Sim.bind (h i b) fun s => ?_
    cases s with
    | done b => exact Sim.pure b
    | yield b => exact ih b

theorem Sim.forIn {β : Type} (r : Std.Legacy.Range) {f : Nat → β → TracerM (ForInStep β)}
    {g : Nat → β → CountM (ForInStep β)} (h : ∀ i b, Sim (f i b) (g i b)) (b : β) :
    Sim (ForIn.forIn r b f) (ForIn.forIn r b g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Sim.forList _ h b

theorem Sim.emit (i : Instr) : Sim (KeccakEngine.emit i) cEmit :=
  ⟨fun _ => ⟨rfl, Array.size_push ..⟩⟩

theorem Sim.xor (a b : Nat) : Sim (KeccakEngine.trXor a b) (cXor a b) := Sim.emit _
theorem Sim.xorConst (a : Nat) (k : BitVec 64) : Sim (KeccakEngine.trXorConst a k) (cXorConst a) :=
  Sim.emit _
theorem Sim.and (a b : Nat) : Sim (KeccakEngine.trAnd a b) (cAnd a b) := Sim.emit _
theorem Sim.not (a : Nat) : Sim (KeccakEngine.trNot a) (cNot a) := Sim.emit _
theorem Sim.rotl (a n m : Nat) : Sim (KeccakEngine.trRotl a n) (cRotl a m) := Sim.emit _

local macro "sim" : tactic => `(tactic|
  repeat (first
    | with_reducible apply Sim.bind | with_reducible apply Sim.forIn
    | with_reducible apply Sim.pure | apply Sim.ite | with_reducible apply Sim.xor
    | with_reducible apply Sim.xorConst | with_reducible apply Sim.and
    | with_reducible apply Sim.not | with_reducible apply Sim.rotl | intro _ | dsimp only))

theorem sim_theta (A : Array Nat) : Sim (KeccakEngine.traceTheta A) (cTheta A) := by
  unfold KeccakEngine.traceTheta cTheta; sim
theorem sim_rhoPi (A : Array Nat) : Sim (KeccakEngine.traceRhoPi A) (cRhoPi A) := by
  unfold KeccakEngine.traceRhoPi cRhoPi; sim
theorem sim_chi (A : Array Nat) : Sim (KeccakEngine.traceChi A) (cChi A) := by
  unfold KeccakEngine.traceChi cChi; sim
theorem sim_iota (A : Array Nat) (r : Nat) : Sim (KeccakEngine.traceIota A r) (cIota A) := by
  unfold KeccakEngine.traceIota cIota; sim
theorem sim_keccakP (A : Array Nat) : Sim (KeccakEngine.traceKeccakP A) (cKeccakP A) := by
  unfold KeccakEngine.traceKeccakP cKeccakP
  repeat (first
    | with_reducible apply Sim.bind | with_reducible apply Sim.forIn
    | with_reducible apply Sim.pure | with_reducible apply sim_theta
    | with_reducible apply sim_rhoPi | with_reducible apply sim_chi
    | with_reducible apply sim_iota | intro _ | dsimp only)

theorem cFinal : ((cKeccakP KeccakEngine.initial_vstate).run 0).1 = #[3744, 3686, 3701, 3716, 3731,
    3674, 3689, 3704, 3719, 3734, 3677, 3692, 3707, 3722, 3737, 3680, 3695, 3710, 3725, 3740, 3683,
    3698, 3713, 3728, 3743] := by
  decide +kernel

theorem final_vstate_eq : KeccakEngine.final_vstate = #[3744, 3686, 3701, 3716, 3731, 3674, 3689,
    3704, 3719, 3734, 3677, 3692, 3707, 3722, 3737, 3680, 3695, 3710, 3725, 3740, 3683, 3698, 3713,
    3728, 3743] := by
  rw [← cFinal]
  exact ((sim_keccakP _).run #[]).1

end Comparison.Ve
