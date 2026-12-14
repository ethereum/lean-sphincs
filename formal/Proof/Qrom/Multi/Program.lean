module

public import Proof.Qrom.Multi.Signer
public import Proof.Qrom.Multi.Template
public import Proof.Quantum.Multi.Inline
public import Proof.Qrom.Assembly.AdaptiveCost

@[expose] public section

/-!
# The joint staged program of all users

`programmedₙ p A R a` is the multi-user analogue of `Staged.programmed`: the joint setup
(`setupₙ`: the public boundary fetch, the installation of the empty batch and the root of every
user, in order), then one tagged template of the logged adversary in which a request of user `u`
runs the lifted staged signer of `u` (`issueₙ`), then one read-only verifier call for the selected
user (`verdictₙ`). The adversary sees `keyₙ`: each user's public field, root and boundary nodes.

* `programmedₙ_legal`: reveals before it programs and keeps the label.
* `programmedₙ_charge`: `d` per direct call, `r` per read, record and program ports free:
  `d q + r (scanCutoff p + numLayers 2^19) B + 920 r` for `q` direct calls and `B` signing requests
  in total, whatever the users. `programmedₙ_sponge`: at most `q` quantum calls;
  `programmedₙ_reads`: at most `B (L + 3J) + 920` reads; `programmedₙ_readCount`: at most
  `readCount p n B` reads for `s = p.limit` requests per user.
* `verdictₙ_cost`, `verdictₙ_scalar`, `verdictₙ_legal`: the verifier makes at most `920` reads and
  no quantum call. The verifier depends on the public data only, not on the private bases.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged
  Coordinates Security.GraphView
open leanSphincs.Quantum.Truncation (scanCutoff)
open Qrpm.Core (compile isChargeBound_compile)
open leanSphincs.QuantumGame.Parallel (wiresOf)

/-- A verifier call is one read, for any memory. -/
theorem hcall_charge' {S M : Type} [Fintype M] [DecidableEq M]
    (κ : (recHwSpec DigestResponse Address S M).Port → ℕ) {r : ℕ}
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (B : QReg) (x : Bytes) :
    IFreeM.IsChargeBound (hcall (M := M) B x) (portCharge (readCharge κ)) r := by
  unfold hcall
  exact charge_map _ ((isChargeBound_readCall _ _ B).mono (hr _))

variable (p : Profile) {n : ℕ} (A : Fin n → Word)

/-- The public key shown to the adversary: field, root and boundary nodes of each user. -/
noncomputable def keyₙ (data : Fin n → Table × @PublicData p.params) : Fin n → PK :=
  letI := p.params
  fun u ↦ (A u).toList ++ bytesLE hashBytes (data u).2.root ++ (Surrogates.nodes p (data u).1).flatten

/-- The verifying key of each user: field and root. -/
noncomputable def vkₙ (data : Fin n → Table × @PublicData p.params) : Fin n → Bytes :=
  letI := p.params
  fun u ↦ (A u).toList ++ bytesLE hashBytes (data u).2.root

/-- **The verdict**: one read-only verifier call for the selected user's forgery, on the joint
memory. Independent of the private bases. -/
noncomputable def verdictₙ (data : Fin n → Table × @PublicData p.params) (o : Multi.Output n) :
    QComp (@Circuitₙ p.params n) U U (Multi.Output n × Bool) :=
  letI := p.params
  QuantumComp₂.map (fun r ↦ (o, r)) (readLiftQ _ (Qrpm.Core.compile (hcall (M := Fin n → Selector.Memory) U)
    (Gen.verify (progHashes (A o.1.1) (data o.1.1).1 zeroBases) (vkₙ p A data o.1.1)
      o.1.2.1.toList o.1.2.2)))

/-- **The joint staged program.** -/
noncomputable def programmedₙ (R : Fin n → Bases)
    (a : Multi.TaggedAdversary n (wiresOf Address DigestResponse)) :
    QComp (@Circuitₙ p.params n) U U (Multi.Output n × Bool) :=
  letI := p.params
  (setupₙ p A).bind fun data ↦
    (templateH (issueₙ p A data R) (Multi.logged (a (keyₙ p A data)))).bind fun o ↦
      verdictₙ p A data o

theorem verdictₙ_legal (data : Fin n → Table × @PublicData p.params) (o : Multi.Output n) :
    Legal (verdictₙ p A data o) := by
  let _ := p.params
  unfold verdictₙ
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Legal.bind ⟨disc_readLift _ _, keepsLab_readLift _⟩ fun _ ↦ legal_pure _

theorem programmedₙ_legal (R : Fin n → Bases)
    (a : Multi.TaggedAdversary n (wiresOf Address DigestResponse)) :
    Legal (programmedₙ p A R a) := by
  let _ := p.params
  exact (setupₙ_legal p A).bind fun data ↦
    (Multi.legal_template _ (issueₙ_legal p A data R) _).bind fun o ↦ verdictₙ_legal p A data o

/-- **The verdict erases** on any hardwiring to the plain verifier call of the selected user. -/
theorem verdictₙ_erases (data : Fin n → Table × @PublicData p.params) (o : Multi.Output n)
    (L : Hw DigestResponse Address) (w : @Worldₙ p.params n) :
    letI := p.params
    Erases L w (verdictₙ p A data o) (QuantumComp₂.map (fun r ↦ (o, r))
      (Qrpm.Core.compile (hcall (M := Unit) U)
        (Gen.verify (progHashes (A o.1.1) (data o.1.1).1 zeroBases) (vkₙ p A data o.1.1)
          o.1.2.1.toList o.1.2.2))) := by
  let _ := p.params
  let keep : Update (Fin n → Selector.Memory) := fun x ↦ keepUpd (address x)
  exact (Erases.read (compileH_erases w U keep _)).map _

section charge

variable (κ : (recHwSpec DigestResponse Address (@Coordₙ p.params n)
  (Fin n → @Selector.Memory p.params)).Port → ℕ) {d r : ℕ}

/-- **The verdict makes at most `920` reads.** -/
theorem verdictₙ_cost (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r)
    (data : Fin n → Table × @PublicData p.params) (o : Multi.Output n) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (verdictₙ p A data o)) (portCharge κ) (r * 920) := by
  let _ := p.params
  unfold verdictₙ
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (charge_readLift w κ
    (isChargeBound_compile _ _ (hcall_charge' κ hr U) _ _
      (within_verify _ _ _ _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono (Nat.add_zero _).le

/-- **No quantum call in the verdict.** -/
theorem verdictₙ_scalar (data : Fin n → Table × @PublicData p.params) (o : Multi.Output n)
    (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (verdictₙ p A data o))
      (portCharge (QuantumGame.Qrom.Parallel.scalarClock (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M := Fin n → @Selector.Memory p.params))) 0 := by
  simpa using verdictₙ_cost p A _ (r := 0) (fun _ ↦ le_rfl) data o w

variable {a : Multi.TaggedAdversary n (wiresOf Address DigestResponse)} {q B : ℕ}

/-- **The joint program on every path**: `d` per direct call, `r` per read. -/
theorem programmedₙ_charge (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0)
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (hd : κ (.inl (.inl (.inl .h))) ≤ d)
    (hq : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.direct) q)
    (hB : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.signing) B)
    (R : Fin n → Bases) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (programmedₙ p A R a)) (portCharge κ)
      (d * q + r * (scanCutoff p + @numLayers p.params * 2 ^ 19) * B + r * 920) := by
  let _ := p.params
  unfold programmedₙ
  rw [realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (setupₙ_cost p A κ hz hp w) fun data ↦ ?_).mono
    (Nat.zero_add _).le
  rw [realizeT_bind₂]
  exact FreeM₂.isChargeBound_bind
    (Keyed.cost_template _ (issueₙ p A data R) w κ (fun _ ↦ hd)
      (fun u m B ↦ issueₙ_cost p A data R κ hz hp hr w u m B) _
      (Multi.charge_logSigns _ [] (hq _)) (Multi.charge_logSigns _ [] (hB _)))
    fun o ↦ verdictₙ_cost p A κ hr data o w

/-- **At most `q` quantum calls** on every path. -/
theorem programmedₙ_sponge (hq : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.direct) q)
    (hB : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.signing) B)
    (R : Fin n → Bases) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (programmedₙ p A R a))
      (portCharge (QuantumGame.Qrom.Parallel.scalarClock (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M := Fin n → @Selector.Memory p.params))) q := by
  simpa using programmedₙ_charge p A _ (d := 1) (r := 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) le_rfl hq hB R w

/-- **At most `B (L + 3J) + 920` reads** on every path, for `B` signing requests in total. -/
theorem programmedₙ_reads (hq : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.direct) q)
    (hB : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.signing) B)
    (R : Fin n → Bases) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (programmedₙ p A R a))
      (portCharge fun i ↦ if QuantumGame.Qrom.Mass.readPort (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M' := Fin n → @Selector.Memory p.params) i then 1 else 0)
      (B * (limit p + 3 * 2 ^ 19) + 920) := by
  exact (programmedₙ_charge p A _ (d := 0) (r := 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) le_rfl hq hB R w).mono (le_of_eq (by
      rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.one_mul, issue_reads_eq, Nat.mul_comm]))

/-- **At most `readCount p n B` reads** on every path, for `B` requests in total and `p.limit`
requests at each user: the total is capped by `attempts p n B = min B (n p.limit)`. -/
theorem programmedₙ_readCount
    (hq : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.direct) q)
    (hB : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.signing) B)
    (hs : ∀ pk u, IFreeM.IsChargeBound (a pk) (Multi.charge (Multi.atUser u)) p.limit)
    (R : Fin n → Bases) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (programmedₙ p A R a))
      (portCharge fun i ↦ if QuantumGame.Qrom.Mass.readPort (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M' := Fin n → @Selector.Memory p.params) i then 1 else 0)
      (readCount p n B) := by
  have ht : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge Multi.signing) (attempts p n B) :=
    fun pk ↦ Multi.charge_min (hB pk) (by simpa using Multi.signing_of_users (fun _ ↦ p.limit) (hs pk))
  exact programmedₙ_reads p A hq ht R w

end charge

end leanSphincs.QuantumGame.Multi.Shared
