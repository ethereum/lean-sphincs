module

public import Quantum.SqueezeCells
public import Quantum.GameSupport

@[expose] public section

/-!
# The hardwired game programs its batches only

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the free-key route at the
game. The program calls of the hardwired game are the program calls of the disclosure batches
of its data; every other call is a sponge or a read call. So the game calls only the ports of a
predicate holding on the sponge and read ports and on the batch ports
(`callsOnly_hardwiredGame`), through a charge of zero budget; in particular, it never programs a
`capacityKeyIn` cell that no ideal record of the Keccak-256 pool names
(`callsOnly_keyFree_hardwiredGame_coinData`), which is what the averaging of a squeeze key asks
(`KeyFree`, `Quantum/KeyAveraging.lean`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

variable [Params]

/-! ## Zero budgets -/

section charge

variable (charge : HardwiredSpec.Port → ℕ)

/-- The program calls of ports of charge zero have budget zero. -/
theorem isChargeBound_programCalls_zero {B : QReg} :
    ∀ ports : List (ProgramPort RateBits CapacityBits), (∀ port ∈ ports, charge (.inr port) = 0) →
      IFreeM.IsChargeBound (programCalls (B := B) ports) (portCharge charge) 0
  | [], _ => IFreeM.isChargeBound_pure _ _
  | port :: rest, h => by
    rw [programCalls]
    refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
      isChargeBound_programCalls_zero rest fun p hp ↦ h p (List.mem_cons_of_mem port hp)).mono
      le_rfl
    have hport := isChargeBound_programCall (B := B) charge port
    rw [h port (List.mem_cons_self ..)] at hport
    exact hport

/-- A permutation call of the adversary makes sponge calls only. -/
theorem isChargeBound_hardwiredPermutationCall_zero
    (hsponge : ∀ port : SpongeKeyPort, charge (.inl (.inl port)) = 0)
    (π : Equiv.Perm SpongeState) (p : PermutationPort) (E : QReg) {A : QReg}
    (ℓ : A ≃ LoggedSpec.In (.permutation p) × E) :
    IFreeM.IsChargeBound (hardwiredPermutationCall π p E ℓ) (portCharge charge) 0 :=
  IFreeM.IsChargeBound.mapLens keyLens
    (isChargeBound_of_charge_eq_zero
      (c := fun s a ↦ portCharge charge s (keyLens.toFunA s a))
      (fun _ c ↦ by
        rcases c with o | ⟨port, remainder, split⟩
        · rfl
        · exact hsponge port) _)

/-- A signing answer makes the signer's reads and the program calls of its batch. -/
theorem isChargeBound_hardwiredSigningAnswer_zero (Δ : HardwiredData)
    (hread : ∀ port : ReadPort RateBits CapacityBits Unit, charge (.inl (.inr port)) = 0)
    (hbatch : ∀ log message answer, ∀ port ∈ Δ.batch log message answer, charge (.inr port) = 0)
    (lr : LoggedRequest) (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    IFreeM.IsChargeBound (hardwiredSigningAnswer Δ lr E ℓ) (portCharge charge) 0 := by
  rw [hardwiredSigningAnswer, QComp.act_bind]
  refine (isChargeBound_portCharge_primBind_iff _ _ _ 0).2 fun _ ↦ ?_
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun digest ↦ ?_).mono le_rfl
  · exact isChargeBound_map _ _ (isChargeBound_readEval_zero Δ.inner _ hread true _
      (digestComputation Δ.secretKey lr.2))
  · refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
      IFreeM.isChargeBound_pure _ _).mono le_rfl
    exact isChargeBound_programCalls_zero charge _ (hbatch lr.1 lr.2 _)

/-- The hardwired challenger makes the adversary's permutation calls as sponge calls and the
signing answers. -/
theorem isChargeBound_hardwiredChallenged_zero (Δ : HardwiredData)
    (hsponge : ∀ port : SpongeKeyPort, charge (.inl (.inl port)) = 0)
    (hread : ∀ port : ReadPort RateBits CapacityBits Unit, charge (.inl (.inr port)) = 0)
    (hbatch : ∀ log message answer, ∀ port ∈ Δ.batch log message answer, charge (.inr port) = 0)
    {A B : QReg} {α : Type} {x : QComp LoggedSpec A B α} {num_signatures : ℕ}
    (hsign : IFreeM.IsChargeBound x (cmdCharge (loggedCharge signingCharge)) num_signatures) :
    IFreeM.IsChargeBound (hardwiredChallenged Δ x) (portCharge charge) 0 := by
  have h := IFreeM.IsChargeBound.substitute_mul (c' := portCharge charge) (hardwiredChallenge Δ) 0
    (fun A c ↦ ?_) hsign
  · rw [Nat.zero_mul] at h
    exact h
  rcases c with o | ⟨p | lr, E, ℓ⟩
  · exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  · exact (isChargeBound_hardwiredPermutationCall_zero charge hsponge Δ.inner p E ℓ).mono
      (Nat.zero_le _)
  · exact (IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_hardwiredSigningAnswer_zero charge Δ hread hbatch lr E ℓ) fun _ _ ↦
        IFreeM.isChargeBound_pure _ _).mono (Nat.zero_le _)

/-- **The hardwired game has budget zero for a charge vanishing on the sponge ports, the read
ports and the ports of its batches.** -/
theorem isChargeBound_hardwiredGame_zero (Δ : HardwiredData) (A : SchemeAdversary)
    (hsponge : ∀ port : SpongeKeyPort, charge (.inl (.inl port)) = 0)
    (hread : ∀ port : ReadPort RateBits CapacityBits Unit, charge (.inl (.inr port)) = 0)
    (hbatch : ∀ log message answer, ∀ port ∈ Δ.batch log message answer, charge (.inr port) = 0)
    {num_signatures : ℕ} (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    IFreeM.IsChargeBound (hardwiredGame Δ A) (portCharge charge) 0 := by
  let _ : ShakeTable := shakeTableOfView Δ.inner
  rw [hardwiredGame]
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun run ↦ ?_).mono le_rfl
  · exact isChargeBound_hardwiredChallenged_zero charge Δ hsponge hread hbatch
      (isChargeBound_logRequests signingCharge _ [] (isChargeBound_withSigningLog (hsign _)))
  · exact (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
      (isChargeBound_readEval_zero Δ.inner _ hread _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _).mono le_rfl

end charge

/-! ## The ports the game calls -/

/-- **The hardwired game calls only the ports of a predicate holding on the sponge ports, the
read ports and the ports of its batches.** -/
theorem callsOnly_hardwiredGame (Δ : HardwiredData) (A : SchemeAdversary)
    (Allowed : HardwiredSpec.Port → Prop) [DecidablePred Allowed]
    (hsponge : ∀ port : SpongeKeyPort, Allowed (.inl (.inl port)))
    (hread : ∀ port : ReadPort RateBits CapacityBits Unit, Allowed (.inl (.inr port)))
    (hbatch : ∀ log message answer, ∀ port ∈ Δ.batch log message answer, Allowed (.inr port))
    {num_signatures : ℕ} (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    CallsOnly Allowed (hardwiredGame Δ A) := by
  refine (callsOnly_iff_isChargeBound Allowed (hardwiredGame Δ A)).2 ?_
  exact isChargeBound_hardwiredGame_zero _ Δ A (fun port ↦ ite_eq_left (hsponge port))
    (fun port ↦ ite_eq_left (hread port))
    (fun log message answer port hport ↦ ite_eq_left (hbatch log message answer port hport)) hsign

/-- The hardwired game is free of the key of a `capacityKeyIn` cell none of its batches
programs. -/
theorem callsOnly_keyFree_hardwiredGame (Δ : HardwiredData) (A : SchemeAdversary)
    (block₀ : RateBits)
    (hbatch : ∀ log message answer, ∀ port ∈ Δ.batch log message answer, ∀ value,
      port ≠ .programCapacityKeyIn block₀ value)
    {num_signatures : ℕ} (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    CallsOnly (KeyFree RateBits CapacityBits Unit block₀) (hardwiredGame Δ A) := by
  refine callsOnly_hardwiredGame Δ A _ (fun _ ↦ trivial) (fun _ ↦ trivial) ?_ hsign
  intro log message answer port hport
  cases port with
  | programCapacityKeyIn block value =>
    exact fun h ↦ hbatch log message answer _ hport value (by rw [h])
  | programCapacityKeyOut _ _ => trivial
  | programRateKey _ _ => trivial

/-! ## The `capacityKeyIn` cells of the Keccak-256 pool -/

/-- The `capacityKeyIn` cell of a record, if it is one. -/
def keyInCellOf : Record CoinIndex SpongeKind.Cell SpongeKind.Val → Option RateBits
  | ⟨⟨.capacityKeyIn, (_, cell)⟩, _⟩ => some cell
  | ⟨⟨.capacityKeyOut, _⟩, _⟩ => none
  | ⟨⟨.rateKey, _⟩, _⟩ => none

/-- A record whose port programs a `capacityKeyIn` cell is a `capacityKeyIn` record of it. -/
theorem keyInCellOf_eq_of_recordPort {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    {block : RateBits} {value : CapacityBits}
    (h : recordPort record = .programCapacityKeyIn block value) :
    keyInCellOf record = some block := by
  obtain ⟨⟨kind, index, cell⟩, encoding, v⟩ := record
  cases kind with
  | capacityKeyIn =>
    simp only [recordPort, ProgramPort.programCapacityKeyIn.injEq] at h
    rw [keyInCellOf, h.1]
  | capacityKeyOut => exact absurd h (by simp [recordPort])
  | rateKey => exact absurd h (by simp [recordPort])

/-- **The `capacityKeyIn` cells of the ideal records of the Keccak-256 pool.** -/
noncomputable def keccakKeyInCells (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) : Finset RateBits :=
  ((honestPool (coinSeeded seed coins)).flatMap fun input ↦
    (idealRecords π coins (.inl input)).filterMap keyInCellOf).toFinset

/-- **The hardwired game of the ideal data is free of the key of a `capacityKeyIn` cell outside
the cells of the Keccak-256 pool.** -/
theorem callsOnly_keyFree_hardwiredGame_coinData (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) (A : SchemeAdversary) {block₀ : RateBits}
    (hblock : block₀ ∉ keccakKeyInCells π seed coins) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    CallsOnly (KeyFree RateBits CapacityBits Unit block₀)
      (hardwiredGame (coinData π seed coins) A) := by
  refine callsOnly_keyFree_hardwiredGame _ A block₀ (fun log message answer port hport value h ↦
    hblock ?_) hsign
  obtain ⟨input, hin, hport⟩ := List.mem_flatMap.1 hport
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hport
  refine List.mem_toFinset.2 (List.mem_flatMap.2 ⟨input, ?_, List.mem_filterMap.2
    ⟨record, hrecord, keyInCellOf_eq_of_recordPort h⟩⟩)
  rw [← honestPool_honestSeeded]
  exact batchInputs_subset_honestPool _ _ _ hin

end leanSphincs.Quantum
