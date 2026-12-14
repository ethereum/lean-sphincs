module

public import Proof.Qrom.Multi.Store
public import Proof.Qrom.Multi.Outcome
public import Proof.Qrom.Multi.Joint
public import Proof.Qrom.Assembly.LeafPath
public import Proof.Qrom.Assembly.JudgeStaged

@[expose] public section

/-!
# The selected user's verifier on the global register

`judgeₙ p A w o` runs, once on the output branch, the byte verifier of the **selected** user
`o.1.1` on its forgery `o.1.2`: memory-keeping classical reads of the one shared `h` register of
the global machine `Machineₙ`. The log only decides freshness (`Won`, through `localLog`).

* `judgeₙ_calls`, `judgeₙ_nonKeep`: at most `829` reads on every path, all keeping the memory;
* `judgeₙ_path`: along every path with log `L`, every view holding `L` runs the address-retaining
  verifier `verifyOC` of the selected key to the path's verdict; hence the judge is held for every
  event containing the registers whose view holds an accepting log of a fresh forgery.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid IPFunctor OracleSpec
  Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged Qrom.Assembly.JudgeLeaf
  Qrom.Assembly.JudgeRead Qrpm.Judge
open Qrpm.Core (Prog compile Within isChargeBound_compile)
open scoped ENNReal

/-- Decidable equality of the global labels: the canonical product of `Finset.decidableEq` and
`Fintype.decidablePiFintype` (instance search does not find the `Finset` factor unaided). Used
only as a local instance. -/
noncomputable abbrev labelsDec [Params] (n : ℕ) :
    DecidableEq (Finset (Coordₙ n) × (Fin n → Selector.Memory)) :=
  @instDecidableEqProd _ _ Finset.decidableEq Fintype.decidablePiFintype

attribute [local instance] labelsDec

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)

/-- The scalar output of the selected user: its forgery and its projected log. -/
def localOut (o : Multi.Output n) : QuantumGame.Output := (o.1.2, localLog o.1.1 o.2)

theorem mem_Won_iff (o : Multi.Output n) (b : Bool) :
    (o, b) ∈ Won ↔ (localOut o, b) ∈ Qrom.Assembly.Won :=
  (mem_Won o b).trans Iff.rfl

/-- **The selected user's verifier on the global register.** -/
noncomputable def judgeₙ (o : Multi.Output n) :
    QComp (@Machineₙ p.params n) U U (Multi.Output n × Bool) :=
  letI := p.params
  let y : QComp (Circuitₙ n) U U (Multi.Output n × Bool) :=
    QuantumComp₂.map (fun r ↦ (o, r)) (readLiftQ _ (compile (hcall (M := Fin n → Selector.Memory) U)
      (judgeProg p (A o.1.1) (w o.1.1) (localOut o))))
  realizeT (curryₙ.symm w) y

/-- The judge makes only reads that keep the memory. -/
theorem judgeₙ_nonKeep (o : Multi.Output n) :
    letI := p.params
    IFreeM.IsChargeBound (judgeₙ p A w o)
      (portCharge (nonKeep DigestResponse Address (Finset (Coordₙ n) × (Fin n → Selector.Memory))
        (recSpec (Coordₙ n) (Fin n → Selector.Memory)))) 0 := by
  let := p.params
  have hκ : ∀ c : HwRead DigestResponse Address (Fin n → Selector.Memory), KeepUpd c →
      readCharge (nonKeep DigestResponse Address (Finset (Coordₙ n) × (Fin n → Selector.Memory))
        (recSpec (Coordₙ n) (Fin n → Selector.Memory))) (.inr c) = 0 := by
    intro c hc
    have hl : KeepUpd (liftRead (S := Coordₙ n) c) := by
      cases c <;> exact fun m o ↦ Prod.ext rfl (hc m.2 o)
    simp only [readCharge, nonKeep, hl, ↓reduceIte]
  unfold judgeₙ
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (charge_readLift _ _ (isChargeBound_compile _ _
    (fun x ↦ charge_map _ ((isChargeBound_readCall _ _ U).mono
      (hκ (.readH (address x) (keepUpd (address x))) fun _ _ ↦ rfl).le)) _ 829
        (within_verify _ _ _ _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by omega)

/-- The judge makes at most `829` calls on every path. -/
theorem judgeₙ_calls (o : Multi.Output n) :
    letI := p.params
    IFreeM.IsChargeBound (judgeₙ p A w o) (portCharge fun _ ↦ 1) 829 := by
  let := p.params
  unfold judgeₙ
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (charge_readLift _ _ (isChargeBound_compile _ _ (n := 1)
    (fun x ↦ charge_map _ (isChargeBound_readCall _ _ U)) _ 829
      (within_verify _ _ _ _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by omega)

/-- **The judge is held** for every event containing the registers of `Inv` whose view holds an
accepting log of the selected user's verifier `verifyOC` on the fresh forgery, from a register of
`I` with no empty cell. -/
theorem judgeₙ_path (o : Multi.Output n) (B : Set (@Storeₙ p.params n))
    (Inv : Hw DigestResponse Address × (Finset (@Coordₙ p.params n) ×
      (Fin n → @Selector.Memory p.params)) → Prop) (I : @Storeₙ p.params n → Prop)
    (hIncl : ∀ L : QueryLog (spongeOSpec DigestResponse Address), ∀ s₀ : @Storeₙ p.params n,
      I s₀ → NoBotDb s₀.1 →
      Path L (hwView s₀.2.1 s₀.1) (verifyOC (publicBytes p (A o.1.1) (w o.1.1)) o.1.2) true →
      fresh (localOut o) → ∀ s : @Storeₙ p.params n, Inv s.2 →
        DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B) :
    letI := p.params
    Held (T := recSpec (@Coordₙ p.params n) (Fin n → @Selector.Memory p.params))
      (LeafGoodD B Inv I Won 829 0 0) (judgeₙ p A w o) [] := by
  let := p.params
  unfold judgeₙ
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine Held.bind ((held_path (curryₙ.symm w) U (judgeProg p (A o.1.1) (w o.1.1) (localOut o))
    829 (within_verify _ _ _ _ _ _) []).mono fun L r h ↦ ?_)
  intro hw
  obtain ⟨-, hh, hk, hk', hV⟩ := h
  simp only [Sponge.readCount, List.countP_nil, zero_add] at hh hk hk'
  refine ⟨hh, hk.le, hk'.le, ?_⟩
  rintro ⟨s₀, hI, hn, hag⟩
  have hw' := (mem_Won o r).mp hw
  refine hIncl L s₀ hI hn ?_ hw'.2
  rw [← oc_verify (A o.1.1) (tab (w o.1.1)), ← hw'.1]
  exact hV _ hag

end leanSphincs.QuantumGame.Multi.Shared

end
