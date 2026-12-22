module

public import Proof.Quantum.Parallel.Compiler
public import Proof.Quantum.Parallel.Width

/-!
# Rounds of any width as layers of a fixed width

A round of `w` slots on a register `C` acts by the same permutation `σ` on every slot
(`wideAct`). It is cut into `chunks P w = w / P + 1` chunks of `P` lanes. Lane `k` of chunk `j`
holds slot `j * P + k` if that slot exists, and is a padding lane on the trivial register
otherwise (`pats P w j k`). `reshape` is the exact change of coordinates from `Fin w → C` to the
register of the chunks, and it turns `wideAct σ` into the action on the real lanes
(`reshape_wideAct`).

* `pad`: a chunk, with its padding lanes, is one layer of width `P` on `C`. Each padding lane fills
  its wire with a dummy fixed by `σ` (`Width.laneBlock`), so the routed layer is `σ` on the real
  lanes and the identity on the padding lanes (`pad_oracle`). One call per chunk.
* `split hP W`: a round of width `w ≤ W` is made as its chunks, one call each, in order
  (`Parallel.serialPrefix`); a wider round is the empty block. Against the chunk oracle, a round of
  width at most `W` is the action on all of its slots (`split_step`), and its block makes at most
  `chunks P w` calls (`isTotalQueryBound_split_blk`).

Nothing here depends on the scheme: `C` is any register and `σ` any permutation of it.
-/

@[expose] public section

open _root_.Quantum IPFunctor

namespace leanSphincs.QuantumGame.Chunk

variable {C : QReg}

/-! ## Lanes -/

/-- A real lane holds one slot of `C`; a padding lane is trivial. -/
abbrev laneReg (C : QReg) : Bool → QReg
  | true => C
  | false => QReg.of Unit

/-- The action on a lane: `σ` on a real lane, nothing on a padding lane. -/
def laneAct (σ : Equiv.Perm C) : Action (laneReg C)
  | true => σ
  | false => Equiv.refl _

/-- A real lane goes to the wire of the target layer, a padding lane to the workspace. -/
def laneSplit : (b : Bool) → laneReg C b → C ⊕ Unit
  | true, c => .inl c
  | false, _ => .inr ()

theorem laneSplit_injective (b : Bool) : Function.Injective (laneSplit (C := C) b) := by
  cases b
  · intro x y _
    rfl
  · intro x y h
    simpa [laneSplit] using h

theorem laneSplit_laneAct (σ : Equiv.Perm C) (b : Bool) (x : laneReg C b) :
    laneSplit b (laneAct σ b x) = Sum.map σ (Equiv.refl Unit) (laneSplit b x) := by
  cases b <;> rfl

/-! ## Padding a chunk to one layer of width `P` -/

variable {P : ℕ}

/-- One chunk with lane pattern `pat`: every lane is routed through one call of the layer of width
`P`, a padding lane filling its wire with the dummy `d`. -/
noncomputable def padBlock (d : C → ℂ) (hd : ∑ t, star (d t) * d t = 1) (pat : Fin P → Bool) :
    Block (Parallel.reg P fun _ : Unit ↦ C) (Parallel.reg P (laneReg C) pat) :=
  Parallel.Width.laneBlock (N := fun _ ↦ Unit) pat (fun _ ↦ ()) (fun k ↦ laneSplit (pat k))
    (fun k ↦ laneSplit_injective (pat k)) (fun _ ↦ d) (fun _ ↦ hd) (fun _ ↦ Equiv.refl Unit)

/-- The compiler of chunks into layers of width `P`: one call per chunk. -/
noncomputable def pad (d : C → ℂ) (hd : ∑ t, star (d t) * d t = 1) :
    Compiler (Parallel.reg P (laneReg C)) (Parallel.reg P fun _ : Unit ↦ C) 1 where
  blk pat := padBlock d hd pat
  cost _ := Parallel.Width.laneBlock_cost ..

/-- **A padded chunk is the action on its real lanes**, if `σ` fixes the dummy. -/
theorem pad_oracle (d : C → ℂ) (hd : ∑ t, star (d t) * d t = 1) (σ : Equiv.Perm C)
    (hσ : ∀ t, d (σ t) = d t) :
    (pad (P := P) d hd).oracle (Parallel.oracle P fun _ ↦ σ) =
      Parallel.oracle P (laneAct σ) :=
  Compiler.oracle_unitary _ fun pat ↦
    Parallel.Width.run₂_laneBlock (N := fun _ ↦ Unit) (fun _ ↦ σ) pat (fun _ ↦ ())
      (fun k ↦ laneSplit (pat k)) (fun k ↦ laneSplit_injective (pat k)) (fun _ ↦ d)
      (fun _ ↦ hd) (fun _ ↦ Equiv.refl Unit)
      (Parallel.act P (laneAct σ) pat) (fun _ t ↦ hσ t)
      (fun s k ↦ laneSplit_laneAct σ (pat k) (s k))

/-! ## Chunks of a round -/

/-- The number of chunks of a round of width `w`: `w / P + 1`, so that every round, even of
width `0`, has at least one. -/
def chunks (P w : ℕ) : ℕ := w / P + 1

theorem chunks_mono {w W : ℕ} (h : w ≤ W) : chunks P w ≤ chunks P W :=
  Nat.succ_le_succ (Nat.div_le_div_right h)

/-- Lane `k` of chunk `j` is real if slot `j * P + k` exists. -/
def pats (P w : ℕ) (j : Fin (chunks P w)) (k : Fin P) : Bool :=
  decide ((j : ℕ) * P + k < w)

/-- The register of the chunks of a round of width `w`. -/
abbrev chunkReg (C : QReg) (P w : ℕ) : QReg :=
  Parallel.reg (chunks P w) (Parallel.reg P (laneReg C)) (pats P w)

/-- The register of a round of width `w`. -/
abbrev wideReg (C : QReg) (w : ℕ) : QReg := QReg.of (Fin w → C)

/-- A round acts by `σ` on each of its slots. -/
def wideAct (σ : Equiv.Perm C) : Action (wideReg C) :=
  fun _ ↦ Equiv.piCongrRight fun _ ↦ σ

/-! ## Coordinates of the chunks -/

/-- The content of a lane, from a slot that exists when the lane is real. -/
def laneIn : (b : Bool) → (b = true → C) → laneReg C b
  | true, f => f rfl
  | false, _ => ()

/-- The slot of a real lane. -/
def laneOut : (b : Bool) → laneReg C b → b = true → C
  | true, c, _ => c

theorem laneOut_laneIn (b : Bool) (f : b = true → C) (h : b = true) :
    laneOut b (laneIn b f) h = f h := by
  subst h
  rfl

theorem laneIn_laneOut (b : Bool) (x : laneReg C b) (f : b = true → C)
    (hf : ∀ h, f h = laneOut b x h) : laneIn b f = x := by
  cases b
  · rfl
  · exact hf rfl

theorem laneIn_laneAct (σ : Equiv.Perm C) (b : Bool) (f : b = true → C) :
    laneIn b (fun h ↦ σ (f h)) = laneAct σ b (laneIn b f) := by
  cases b <;> rfl

theorem laneOut_congr {K : ℕ} {b : Fin K → Fin P → Bool}
    (y : (j : Fin K) → (k : Fin P) → laneReg C (b j k)) {j j' : Fin K} {k k' : Fin P}
    (hj : j' = j) (hk : k' = k) (h' : b j' k' = true) (h : b j k = true) :
    laneOut _ (y j' k') h' = laneOut _ (y j k) h := by
  subst hj hk
  rfl

/-- The chunk of slot `i`. -/
def chunkOf {w : ℕ} (i : Fin w) : Fin (chunks P w) :=
  ⟨i / P, Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)⟩

variable (hP : 0 < P)

/-- The lane of slot `i` in its chunk. -/
def laneOf {w : ℕ} (i : Fin w) : Fin P :=
  ⟨i % P, Nat.mod_lt _ hP⟩

theorem pats_of {w : ℕ} (i : Fin w) : pats P w (chunkOf i) (laneOf hP i) = true := by
  simp only [pats, chunkOf, laneOf, Nat.div_add_mod']
  exact decide_eq_true i.2

include hP in
private theorem div_eq (j k : ℕ) (hk : k < P) : (j * P + k) / P = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hk, Nat.zero_add]

private theorem mod_eq (j k : ℕ) (hk : k < P) : (j * P + k) % P = k := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Slot `i` is lane `i % P` of chunk `i / P`. -/
def reshape (w : ℕ) : wideReg C w ≃ chunkReg C P w where
  toFun x j k := laneIn (pats P w j k) fun h ↦ x ⟨j * P + k, of_decide_eq_true h⟩
  invFun y i := laneOut _ (y (chunkOf i) (laneOf hP i)) (pats_of hP i)
  left_inv x := funext fun i ↦ by
    change laneOut _ (laneIn _ _) _ = x i
    rw [laneOut_laneIn]
    exact congrArg x (Fin.ext (Nat.div_add_mod' (i : ℕ) P))
  right_inv y := funext fun j ↦ funext fun k ↦ by
    refine laneIn_laneOut _ _ _ fun h ↦ ?_
    exact laneOut_congr y (Fin.ext (div_eq hP j k k.2)) (Fin.ext (mod_eq j k k.2)) _ h

/-- `reshape` turns the action on all slots into the action on the real lanes. -/
theorem reshape_wideAct (σ : Equiv.Perm C) (w : ℕ) (x : wideReg C w) :
    reshape hP w (wideAct σ w x) =
      Parallel.act (chunks P w) (Parallel.act P (laneAct σ)) (pats P w) (reshape hP w x) :=
  funext fun j ↦ funext fun k ↦ laneIn_laneAct σ (pats P w j k) _

/-! ## Splitting a round into its chunks -/

/-- Change to the coordinates of the chunks, call each chunk once, in order, and change back. -/
noncomputable def splitBlock (w : ℕ) : Block (Parallel.reg P (laneReg C)) (wideReg C w) :=
  (QComp.act (A := wideReg C w) (B := chunkReg C P w)
    (SubInstrument.relabel (reshape hP w))).bind fun _ ↦
    (Parallel.serialPrefix (Parallel.reg P (laneReg C)) (pats P w) (chunks P w) le_rfl).bind
      fun _ ↦ QComp.act (A := chunkReg C P w) (B := wideReg C w)
        (SubInstrument.relabel (reshape hP w).symm)

theorem isTotalQueryBound_splitBlock (w : ℕ) :
    QuantumComp.IsTotalQueryBound (splitBlock (C := C) hP w) (chunks P w) := by
  rw [splitBlock]
  exact IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (isTotalQueryBound_act _) fun _ ↦
    FreeM₂.isChargeBound_bind
      (Parallel.isTotalQueryBound_serialPrefix (Parallel.reg P (laneReg C)) (pats P w)
        (chunks P w) le_rfl)
      fun _ ↦ isTotalQueryBound_act _) (by omega)

/-- **The run of a split round** against the chunk oracle is the action on all of its slots. -/
theorem run₂_splitBlock (σ : Equiv.Perm C) (w : ℕ) :
    (unitaryOracle (Parallel.act P (laneAct σ))).run₂ .instruments (splitBlock hP w) =
      (unitaryOracle (wideAct σ)).step w := by
  rw [splitBlock, QuantumRuntime.run₂_act_bind]
  simp only [QuantumRuntime.run₂_bind, QuantumRuntime.run₂_act, Parallel.run₂_serialPrefix_unitary,
    Parallel.prefixPerm_full, SubInstrument.bind_pure]
  change _ = (SubInstrument.relabel (wideAct σ w)).frame Unit
  simp only [SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
  refine congrArg SubInstrument.relabel (Equiv.ext fun x ↦ Prod.ext ?_ rfl)
  change (reshape hP w).symm (Parallel.act _ _ _ (reshape hP w x.1)) = wideAct σ w x.1
  rw [← reshape_wideAct, Equiv.symm_apply_apply]

/-- A round of width at most `W` is split into its chunks; a wider round is the empty block. -/
noncomputable def splitBlk (W w : ℕ) : Block (Parallel.reg P (laneReg C)) (wideReg C w) :=
  if w ≤ W then splitBlock hP w else QuantumComp₂.pure ()

theorem splitBlk_of_le {W w : ℕ} (h : w ≤ W) : splitBlk (C := C) hP W w = splitBlock hP w := by
  simp only [splitBlk, h, ite_true]

theorem splitBlk_of_not_le {W w : ℕ} (h : ¬ w ≤ W) :
    splitBlk (C := C) hP W w = QuantumComp₂.pure () := by
  simp only [splitBlk, h, ite_false]

/-- The block of a round of width `w` makes at most `chunks P w` calls. -/
theorem isTotalQueryBound_splitBlk (W w : ℕ) :
    QuantumComp.IsTotalQueryBound (splitBlk (C := C) hP W w) (chunks P w) := by
  by_cases h : w ≤ W
  · rw [splitBlk_of_le hP h]
    exact isTotalQueryBound_splitBlock hP w
  · rw [splitBlk_of_not_le hP h]
    exact IFreeM.isChargeBound_pure _ _

/-- Rounds of width at most `W` are split into their chunks; wider rounds are dropped. -/
noncomputable def split (W : ℕ) :
    Compiler (wideReg C) (Parallel.reg P (laneReg C)) (chunks P W) where
  blk w := splitBlk hP W w
  cost w := by
    by_cases h : w ≤ W
    · exact (isTotalQueryBound_splitBlk hP W w).mono (chunks_mono h)
    · rw [splitBlk_of_not_le hP h]
      exact IFreeM.isChargeBound_pure _ _

theorem split_blk (W w : ℕ) : (split (C := C) hP W).blk w = splitBlk hP W w :=
  rfl

/-- Against the chunk oracle, a split round of width at most `W` is the action on its slots. -/
theorem split_step (σ : Equiv.Perm C) {W w : ℕ} (h : w ≤ W) :
    ((split hP W).oracle (Parallel.oracle P (laneAct σ))).step w =
      (unitaryOracle (wideAct σ)).step w := by
  change (unitaryOracle (Parallel.act P (laneAct σ))).run₂ .instruments (splitBlk hP W w) = _
  rw [splitBlk_of_le hP h]
  exact run₂_splitBlock hP σ w

end leanSphincs.QuantumGame.Chunk
