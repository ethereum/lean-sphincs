import leanSphincs

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of one of the two keys is not the
one written here. `#check` and `#print` do not show instance arguments (the key): the `example`s write it.
-/

/-! ## The headline theorems -/

/--
info: leanSphincs.unforgeabilityStandardUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 1 [({leanSphincs.Model.QueryKind.signTarget}, 130687)]
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityStandardUsers

/--
info: leanSphincs.unforgeabilityAutomatedUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 1 [({leanSphincs.Model.QueryKind.signTarget}, 33981680)]
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityAutomatedUsers

/--
info: leanSphincs.multiUserUnforgeabilityStandardUsers : ∀ (k : ℕ),
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ k)
    [({leanSphincs.Model.QueryKind.signTarget}, 130687)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.keygen, leanSphincs.Model.QueryKind.signer,
      leanSphincs.Model.QueryKind.verifier}
    (159 - k)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityStandardUsers

/--
info: leanSphincs.multiUserUnforgeabilityAutomatedUsers : ∀ (k : ℕ),
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ k)
    [({leanSphincs.Model.QueryKind.signTarget}, 33981680)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.keygen, leanSphincs.Model.QueryKind.signer,
      leanSphincs.Model.QueryKind.verifier}
    (159 - k)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityAutomatedUsers

/--
info: leanSphincs.multiUserUnforgeabilityStandardSignMode : leanSphincs.Model.StronglyUnforgeable
    (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 10)
    [({leanSphincs.Model.QueryKind.signTarget}, 130687)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 154 ∧
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 20)
      [({leanSphincs.Model.QueryKind.signTarget}, 130687)]
      {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 148 ∧
    leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 30)
        [({leanSphincs.Model.QueryKind.signTarget}, 130687)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier}
        144 ∧
      leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 40)
        [({leanSphincs.Model.QueryKind.signTarget}, 130687)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 140
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityStandardSignMode

/--
info: leanSphincs.multiUserUnforgeabilityAutomatedSignMode : leanSphincs.Model.StronglyUnforgeable
    (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 10)
    [({leanSphincs.Model.QueryKind.signTarget}, 33981680)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 155 ∧
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 20)
      [({leanSphincs.Model.QueryKind.signTarget}, 33981680)]
      {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 151 ∧
    leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 30)
        [({leanSphincs.Model.QueryKind.signTarget}, 33981680)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier}
        147 ∧
      leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 40)
        [({leanSphincs.Model.QueryKind.signTarget}, 33981680)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 144
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/--
info: leanSphincs.fixedCostsStandardUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 628748 920
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsStandardUsers

/--
info: leanSphincs.fixedCostsAutomatedUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 643825664 920
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsAutomatedUsers

/--
info: leanSphincs.signingCostStandardUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 130687 355857 fun q => (↑q + 1) * 2⁻¹ ^ 160
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostStandardUsers

/--
info: leanSphincs.signingCostAutomatedUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 33981680 365904 fun q => (↑q + 1) * 2⁻¹ ^ 160
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostAutomatedUsers

/--
info: leanSphincs.correctness : ∀ (profile : leanSphincs.Spec.Profile),
  leanSphincs.Model.Correct (leanSphincs.Spec.scheme profile) fun q => ↑q ^ 2 / 2 ^ 436
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.correctness

/--
info: @leanSphincs.randomPermutationModelEquiv : ∀ {α : Type}
  (game : OracleComp leanSphincs.Model.RandomPermutationOracles α),
  leanSphincs.Model.runWithRandomPermutation game =ᵈ do
    let σ ← leanSphincs.Model.uniformPermutation
    simulateQ (leanSphincs.Model.permutationImpl σ) game
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.randomPermutationModelEquiv

/--
info: @leanSphincs.randomPermutationModelEquiv_prEvent : ∀ {α : Type}
  (game : OracleComp leanSphincs.Model.RandomPermutationOracles α) (p : α → Prop),
  Pr{let x ← leanSphincs.Model.runWithRandomPermutation game}[p x] =
    Pr{let x ←
          do
            let σ ← leanSphincs.Model.uniformPermutation
            simulateQ (leanSphincs.Model.permutationImpl σ) game}[p x]
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.randomPermutationModelEquiv_prEvent

/--
info: leanSphincs.seedRecoveryStandardUsers : leanSphincs.Model.SeedRecoveryResistant
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signer, leanSphincs.Model.QueryKind.verifier} 236
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.seedRecoveryStandardUsers

/--
info: leanSphincs.seedRecoveryAutomatedUsers : leanSphincs.Model.SeedRecoveryResistant
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signer, leanSphincs.Model.QueryKind.verifier} 236
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.seedRecoveryAutomatedUsers

/-! ## Quantum security -/

/--
info: leanSphincs.qromUnforgeabilityStandard : ∀ (P q : ℕ),
  leanSphincs.QuantumGame.QromSecure leanSphincs.Spec.Profile.standard P q 130687
      ((73 * ↑P * ↑q ^ 2 + 3 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 84) ∧
    (q ≤ 2 ^ 40 →
      P * q ≤ 2 ^ 114 → leanSphincs.QuantumGame.QromSecure leanSphincs.Spec.Profile.standard P q 130687 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromUnforgeabilityStandard

/--
info: leanSphincs.qromUnforgeabilityAutomated : ∀ (P q : ℕ),
  leanSphincs.QuantumGame.QromSecure leanSphincs.Spec.Profile.automated P q 33981680
      ((106 * ↑P * ↑q ^ 2 + 3 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 84) ∧
    (q ≤ 2 ^ 40 →
      P * q ≤ 2 ^ 113 → leanSphincs.QuantumGame.QromSecure leanSphincs.Spec.Profile.automated P q 33981680 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromUnforgeabilityAutomated

/--
info: leanSphincs.qrpmUnforgeabilityStandard : ∀ (P q : ℕ),
  leanSphincs.QuantumGame.QrpmDirectSecure leanSphincs.Spec.Profile.standard P q 130687
      ((2700 * ↑P * ↑q ^ 2 + 1728 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    leanSphincs.QuantumGame.QrpmCoherentSecure leanSphincs.Spec.Profile.standard P q 130687
        ((5400 * ↑P * ↑q ^ 2 + 3456 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 3 / 2 ^ 56) ∧
      (q ≤ 2 ^ 40 →
          P * q ≤ 2 ^ 109 →
            leanSphincs.QuantumGame.QrpmDirectSecure leanSphincs.Spec.Profile.standard P q 130687 (1 / 2)) ∧
        (q ≤ 2 ^ 40 →
          P * q ≤ 2 ^ 108 →
            leanSphincs.QuantumGame.QrpmCoherentSecure leanSphincs.Spec.Profile.standard P q 130687 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmUnforgeabilityStandard

/--
info: leanSphincs.qrpmUnforgeabilityAutomated : ∀ (P q : ℕ),
  leanSphincs.QuantumGame.QrpmDirectSecure leanSphincs.Spec.Profile.automated P q 33981680
      ((3888 * ↑P * ↑q ^ 2 + 1728 * ↑P * ↑q) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    leanSphincs.QuantumGame.QrpmCoherentSecure leanSphincs.Spec.Profile.automated P q 33981680
        ((7776 * ↑P * ↑q ^ 2 + 3456 * ↑P * ↑q) / 2 ^ 160 + 3 / 2 ^ 56) ∧
      (q ≤ 2 ^ 40 →
          P * q ≤ 2 ^ 108 →
            leanSphincs.QuantumGame.QrpmDirectSecure leanSphincs.Spec.Profile.automated P q 33981680 (1 / 2)) ∧
        (q ≤ 2 ^ 40 →
          P * q ≤ 2 ^ 107 →
            leanSphincs.QuantumGame.QrpmCoherentSecure leanSphincs.Spec.Profile.automated P q 33981680 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmUnforgeabilityAutomated

/--
info: leanSphincs.rpmMeasuredUnforgeabilityStandard : leanSphincs.QuantumGame.MeasuredRpmSecure
  leanSphincs.Spec.Profile.standard 130687 fun q => ↑(q + 920) * 2⁻¹ ^ 159
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmMeasuredUnforgeabilityStandard

/--
info: leanSphincs.rpmMeasuredUnforgeabilityAutomated : leanSphincs.QuantumGame.MeasuredRpmSecure
  leanSphincs.Spec.Profile.automated 33981680 fun q => ↑(q + 920) * 2⁻¹ ^ 159
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmMeasuredUnforgeabilityAutomated

/--
info: @leanSphincs.parallelSecure_one : ∀ {I Ω : Type} {R : I → Quantum.QReg} (μ : leanSphincs.QuantumGame.Distribution Ω)
  (A : Ω → leanSphincs.QuantumGame.Action R) (h : Ω → leanSphincs.QuantumGame.Honest) (limit : ℕ) (bound : ℕ → ENNReal),
  leanSphincs.QuantumGame.Parallel.Secure 1 R μ (leanSphincs.QuantumGame.Parallel.oracle 1 ∘ A) h limit bound ↔
    leanSphincs.QuantumGame.Secure μ (leanSphincs.QuantumGame.unitaryOracle ∘ A) h limit bound
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelSecure_one

/-! The scheme of the security and correctness theorems is the one of `Scheme/Spec.lean`. -/

example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).generateKeys = fun seed ↦ leanSphincs.Spec.keygen seed.toList p.b := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).sign = fun sk m ↦ leanSphincs.Spec.sign sk m.toList := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).verify = fun pk m signature ↦ leanSphincs.Spec.verify pk m.toList signature := rfl
example : leanSphincs.Spec.Profile.standard.b = 10 ∧ leanSphincs.Spec.Profile.automated.b = 20 := ⟨rfl, rfl⟩

/-- Signing: for a message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and at most
the signature limit of signing requests, the signer returns a signature within that many permutation
calls, except with probability `(q + 1) · 2^-160`. -/
example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
    (maxSignings := 130687) (calls := 355857) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 160) :=
  leanSphincs.signingCostStandardUsers

example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
    (maxSignings := 33981680) (calls := 365904) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 160) :=
  leanSphincs.signingCostAutomatedUsers

/-! ## The scheme over the permutation

`Proof/Generic/OverPermutation.lean`: each Keccak-256 call is Keccak-256 over `π` and each SHAKE256 call is SHAKE256
over `π` read to the length of the call (52, 800, 20,480 or 200 bytes for the standard users' key). -/

/--
info: def leanSphincs.Rpm.rpmScheme : [inst : leanSphincs.Params] →
  leanSphincs.Model.SignatureScheme leanSphincs.MasterSeed leanSphincs.PublicKey leanSphincs.Seeded.SecretKey
    leanSphincs.Message leanSphincs.Signature :=
fun [leanSphincs.Params] =>
  { sampleSeed := leanSphincs.sampleMasterSeed, generateKeys := fun seed => leanSphincs.Seeded.keygenFromSeed seed,
    sign := fun secretKey message => leanSphincs.Seeded.sign secretKey message,
    verify := fun publicKey message signature => leanSphincs.Concrete.verify publicKey message signature }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Rpm.rpmScheme

/-- The same with the hashes written: the algorithms run over the model's oracles, Keccak-256 and SHAKE256 being
the sponges over `π`. -/
example (P : leanSphincs.Params) :
    @leanSphincs.Rpm.rpmScheme P =
      { sampleSeed := leanSphincs.sampleMasterSeed
        generateKeys := fun seed ↦ @leanSphincs.Seeded.keygenFromSeed P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation (@leanSphincs.Rpm.shakeOverPermutation P) seed
        sign := fun secretKey message ↦ @leanSphincs.Seeded.sign P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation (@leanSphincs.Rpm.shakeOverPermutation P) secretKey message
        verify := fun publicKey message signature ↦ @leanSphincs.Concrete.verify P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation publicKey message signature } :=
  rfl

/--
info: inductive leanSphincs.ShakeRead : Type
number of parameters: 0
constructors:
leanSphincs.ShakeRead.keys : leanSphincs.ShakeRead
leanSphincs.ShakeRead.chains : leanSphincs.ShakeRead
leanSphincs.ShakeRead.leaves : leanSphincs.ShakeRead
leanSphincs.ShakeRead.surrogates : leanSphincs.ShakeRead
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead

/--
info: def leanSphincs.ShakeRead.bytes : [leanSphincs.Params] → leanSphincs.ShakeRead → ℕ :=
fun [leanSphincs.Params] x =>
  match x with
  | leanSphincs.ShakeRead.keys => leanSphincs.hashBytes + 32
  | leanSphincs.ShakeRead.chains => leanSphincs.hashBytes * leanSphincs.numChains
  | leanSphincs.ShakeRead.leaves => leanSphincs.hashBytes * 2 ^ leanSphincs.forsHeight
  | leanSphincs.ShakeRead.surrogates => leanSphincs.hashBytes * (leanSphincs.totalHeight - leanSphincs.subtreeHeight)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead.bytes

example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .keys = 52 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .chains = 800 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .leaves = 20480 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .surrogates = 200 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .keys = 52 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .chains = 800 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .leaves = 20480 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .surrogates = 0 := rfl

/-! ## The model

Every definition of `Model/`, first the random permutation model (`Model/RandomPermutationModel.lean`). -/

/--
info: @[reducible] def leanSphincs.Model.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.KeccakState

/--
info: inductive leanSphincs.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanSphincs.Model.PermutationQuery.forward : {S : Type} → S → leanSphincs.Model.PermutationQuery S
leanSphincs.Model.PermutationQuery.inverse : {S : Type} → S → leanSphincs.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationQuery

/--
info: @[reducible] def leanSphincs.Model.permutationOracleSpec : (S : Type) →
  OracleSpec (leanSphincs.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationOracleSpec

/--
info: @[reducible] def leanSphincs.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationEdges

/--
info: @leanSphincs.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.forwardLookup

example {S : Type} [DecidableEq S] (x : S) : leanSphincs.Model.forwardLookup ([] : leanSphincs.Model.PermutationEdges S) x = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (x : S) :
    leanSphincs.Model.forwardLookup ((a, b) :: E) x = if a = x then some b else leanSphincs.Model.forwardLookup E x := rfl

/--
info: @leanSphincs.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.inverseLookup

example {S : Type} [DecidableEq S] (y : S) : leanSphincs.Model.inverseLookup ([] : leanSphincs.Model.PermutationEdges S) y = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (y : S) :
    leanSphincs.Model.inverseLookup ((a, b) :: E) y = if b = y then some a else leanSphincs.Model.inverseLookup E y := rfl

/--
info: def leanSphincs.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformAvoiding

/--
info: def leanSphincs.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanSphincs.Model.permutationOracleSpec S)
          (StateT (leanSphincs.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanSphincs.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanSphincs.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.snd E)
  | leanSphincs.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanSphincs.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutation

/--
info: def leanSphincs.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCostAtMost

/--
info: @[reducible] def leanSphincs.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanSphincs.Model.PermutationQuery leanSphincs.Model.KeccakState) :=
unifSpec + leanSphincs.Model.permutationOracleSpec leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.RandomPermutationOracles

/--
info: def leanSphincs.Model.permutationCallCost : leanSphincs.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationCallCost

/--
info: def leanSphincs.Model.queryPermutation : leanSphincs.Model.KeccakState →
  OracleComp leanSphincs.Model.RandomPermutationOracles leanSphincs.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanSphincs.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.queryPermutation

/--
info: def leanSphincs.Model.lazyRandomPermutationOracles : QueryImpl leanSphincs.Model.RandomPermutationOracles
  (StateT (leanSphincs.Model.PermutationEdges leanSphincs.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanSphincs.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutationOracles

/--
info: def leanSphincs.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanSphincs.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanSphincs.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.runWithRandomPermutation

/--
info: def leanSphincs.Model.permutationImpl : Equiv.Perm leanSphincs.Model.KeccakState →
  QueryImpl leanSphincs.Model.RandomPermutationOracles ProbComp :=
fun σ x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr (leanSphincs.Model.PermutationQuery.forward x) => pure (σ x)
  | Sum.inr (leanSphincs.Model.PermutationQuery.inverse y) => pure ((Equiv.symm σ) y)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationImpl

/--
info: def leanSphincs.Model.uniformPermutation : ProbComp (Equiv.Perm leanSphincs.Model.KeccakState) :=
$ᵗ Equiv.Perm leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformPermutation

/-! A signature scheme over the model's oracles (`Model/SignatureScheme.lean`). -/

/--
info: structure leanSphincs.Model.SignatureScheme (Seed PublicKey SecretKey Message Signature : Type) : Type
number of parameters: 5
fields:
  leanSphincs.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanSphincs.Model.SignatureScheme.generateKeys : Seed →
      OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanSphincs.Model.SignatureScheme.sign : SecretKey →
      Message → OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature)
  leanSphincs.Model.SignatureScheme.verify : PublicKey →
      Message → Signature → OracleComp leanSphincs.Model.RandomPermutationOracles Bool
constructor:
  leanSphincs.Model.SignatureScheme.mk {Seed PublicKey SecretKey Message Signature : Type} (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Message → OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Message → Signature → OracleComp leanSphincs.Model.RandomPermutationOracles Bool) :
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignatureScheme

/-! Correctness (`Model/Correctness.lean`). -/

/--
info: def leanSphincs.Model.correctnessGame : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    OracleComp leanSphincs.Model.RandomPermutationOracles (Seed × Message) →
      OracleComp leanSphincs.Model.RandomPermutationOracles Bool :=
fun {Seed PublicKey SecretKey Message Signature} scheme adversary => do
  let __x ← adversary
  match __x with
    | (seed, message) => do
      let __x ← scheme.generateKeys seed
      match __x with
        | (publicKey, secretKey) => do
          let response ← scheme.sign secretKey message
          match response with
            | some signature => scheme.verify publicKey message signature
            | none => pure false
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.correctnessGame

/--
info: def leanSphincs.Model.Correct : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Message Signature} scheme failure =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : OracleComp leanSphincs.Model.RandomPermutationOracles (Seed × Message)),
        leanSphincs.Model.QueryCostAtMost adversary leanSphincs.Model.permutationCallCost q →
          Pr{let accepted ←
                  leanSphincs.Model.runWithRandomPermutation
                      (leanSphincs.Model.correctnessGame scheme adversary)}[accepted = false] ≤
            failure q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Correct

/-! Strong unforgeability with up to `maxUsers` users (`Model/SufCma.lean`). -/

/--
info: inductive leanSphincs.Model.QueryKind : Type
number of parameters: 0
constructors:
leanSphincs.Model.QueryKind.sign : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.signTarget : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.direct : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.keygen : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.signer : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.verifier : leanSphincs.Model.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryKind

/--
info: @[reducible] def leanSphincs.Model.QueryCounts : Type :=
leanSphincs.Model.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts

/--
info: def leanSphincs.Model.QueryCounts.single : leanSphincs.Model.QueryKind → ℕ → leanSphincs.Model.QueryCounts :=
fun kind n => Pi.single kind n
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts.single

/--
info: def leanSphincs.Model.QueryCounts.work : leanSphincs.Model.QueryCounts → Finset leanSphincs.Model.QueryKind → ℕ :=
fun counts mode => ∑ kind ∈ mode, counts kind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts.work

/--
info: @[reducible] def leanSphincs.Model.SigningOracle : (numUsers : ℕ) →
  (Message : Type) → Type → OracleSpec (Fin numUsers × Message) :=
fun numUsers Message Signature => OracleSpec.ofFn fun x => Option Signature
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SigningOracle

/--
info: @[reducible] def leanSphincs.Model.Adversary : ℕ → Type → Type → Type → Type :=
fun numUsers PublicKey Message Signature =>
  (Fin numUsers → PublicKey) →
    OracleComp (leanSphincs.Model.RandomPermutationOracles + leanSphincs.Model.SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Adversary

/--
info: structure leanSphincs.Model.GameResult : Type
number of parameters: 0
fields:
  leanSphincs.Model.GameResult.won : Bool
  leanSphincs.Model.GameResult.counts : leanSphincs.Model.QueryCounts
constructor:
  leanSphincs.Model.GameResult.mk (won : Bool) (counts : leanSphincs.Model.QueryCounts) : leanSphincs.Model.GameResult
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.GameResult

/--
info: def leanSphincs.Model.countedOracles : {Seed PublicKey SecretKey Message Signature : Type} →
  {numUsers : ℕ} →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      (Fin numUsers → SecretKey) →
        QueryImpl
          (leanSphincs.Model.RandomPermutationOracles + leanSphincs.Model.SigningOracle numUsers Message Signature)
          (StateT
            ((leanSphincs.Model.SigningOracle numUsers Message Signature).QueryLog × leanSphincs.Model.QueryCounts)
            (OracleComp leanSphincs.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Message Signature} {numUsers} scheme secretKeys x =>
  match x with
  | Sum.inl t => do
    modify fun state =>
        (state.1,
          state.2 +
            leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.direct
              (leanSphincs.Model.permutationCallCost t))
    liftM (OracleSpec.query t)
  | Sum.inr (user, message) => do
    let __x ←
      liftM
          (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
            (scheme.sign (secretKeys user) message))
    match __x with
      | (answer, calls) => do
        modify fun state =>
            (state.1 ++ [⟨(user, message), answer⟩],
              state.2 + leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.sign 1 +
                leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.signer calls)
        pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.countedOracles

/--
info: def leanSphincs.Model.forgeryGame : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      {numUsers : ℕ} →
        leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
          leanSphincs.Model.Adversary numUsers PublicKey Message Signature →
            OracleComp leanSphincs.Model.RandomPermutationOracles leanSphincs.Model.GameResult :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] {numUsers} scheme
    adversary =>
  do
  let keys ←
    Fin.mOfFn numUsers fun x => do
        let seed ← liftM scheme.sampleSeed
        leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys seed)
  have publicKeys : Fin numUsers → PublicKey := fun user => (keys user).1.1
  have secretKeys : Fin numUsers → SecretKey := fun user => (keys user).1.2
  let __x ← (simulateQ (leanSphincs.Model.countedOracles scheme secretKeys) (adversary publicKeys)).run ([], 0)
  match __x with
    | ((user, message, signature), log, counts) => do
      let __x ←
        leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
            (scheme.verify (publicKeys user) message signature)
      match __x with
        | (verified, verifierCalls) =>
          pure
            { won := verified && decide ¬∃ entry ∈ log, entry.fst = (user, message) ∧ entry.snd = some signature,
              counts :=
                counts +
                      leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.keygen (∑ user, (keys user).2) +
                    leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.signTarget
                      (List.countP (fun entry => decide (entry.fst.1 = user)) log) +
                  leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.verifier verifierCalls }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.forgeryGame

/--
info: def leanSphincs.Model.advantage : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      {numUsers : ℕ} →
        leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
          List (Finset leanSphincs.Model.QueryKind × ℕ) →
            Finset leanSphincs.Model.QueryKind →
              ℕ → leanSphincs.Model.Adversary numUsers PublicKey Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] {numUsers} scheme bounds
    mode q adversary =>
  Pr{let result ←
        leanSphincs.Model.runWithRandomPermutation
            (leanSphincs.Model.forgeryGame scheme
              adversary)}[result.won = true ∧
      result.counts.work mode ≤ q ∧ ∀ bound ∈ bounds, result.counts.work bound.1 ≤ bound.2]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.advantage

/--
info: def leanSphincs.Model.StronglyUnforgeable : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        ℕ → List (Finset leanSphincs.Model.QueryKind × ℕ) → Finset leanSphincs.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme maxUsers bounds
    mode securityBits =>
  ∀ (numUsers : ℕ),
    1 ≤ numUsers →
      numUsers ≤ maxUsers →
        ∀ (q : ℕ),
          1 ≤ q →
            ∀ (adversary : leanSphincs.Model.Adversary numUsers PublicKey Message Signature),
              leanSphincs.Model.advantage scheme bounds mode q adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.StronglyUnforgeable

/-! Seed-recovery resistance (`Model/SeedRecovery.lean`). -/

/--
info: @[reducible] def leanSphincs.Model.SeedAdversary : Type → Type → Type → Type → Type :=
fun Seed PublicKey Message Signature =>
  PublicKey →
    OracleComp (leanSphincs.Model.RandomPermutationOracles + leanSphincs.Model.SigningOracle 1 Message Signature) Seed
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SeedAdversary

/--
info: def leanSphincs.Model.seedRecoveryGame : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq PublicKey] →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      leanSphincs.Model.SeedAdversary Seed PublicKey Message Signature →
        OracleComp leanSphincs.Model.RandomPermutationOracles (Bool × leanSphincs.Model.QueryCounts) :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq PublicKey] scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys seed)
  match __x with
    | ((publicKey, secretKey), keygenCalls) => do
      let __x ←
        (simulateQ (leanSphincs.Model.countedOracles scheme fun x => secretKey) (adversary publicKey)).run ([], 0)
      match __x with
        | (candidate, _log, counts) => do
          let __x ←
            leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys candidate)
          match __x with
            | ((derivedKey, snd), verifyCalls) =>
              pure
                (decide (derivedKey = publicKey),
                  counts + leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.keygen keygenCalls +
                    leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.verifier verifyCalls)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.seedRecoveryGame

/--
info: def leanSphincs.Model.seedRecoveryAdvantage : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq PublicKey] →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      Finset leanSphincs.Model.QueryKind →
        ℕ → leanSphincs.Model.SeedAdversary Seed PublicKey Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq PublicKey] scheme mode q adversary =>
  Pr{let result ←
        leanSphincs.Model.runWithRandomPermutation
            (leanSphincs.Model.seedRecoveryGame scheme adversary)}[result.1 = true ∧ result.2.work mode ≤ q]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.seedRecoveryAdvantage

/--
info: def leanSphincs.Model.SeedRecoveryResistant : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq PublicKey] →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      Finset leanSphincs.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq PublicKey] scheme mode securityBits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : leanSphincs.Model.SeedAdversary Seed PublicKey Message Signature),
        leanSphincs.Model.seedRecoveryAdvantage scheme mode q adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SeedRecoveryResistant

/-! The costs of the honest parties (`Model/Costs.lean`). -/

/--
info: def leanSphincs.Model.withQueryCost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → (ι → ℕ) → OracleComp spec α → OracleComp spec (α × ℕ) :=
fun {ι} {spec} {α} cost oa =>
  OracleComp.construct (fun a => pure (a, 0))
    (fun t x next => do
      let u ← liftM (OracleSpec.query t)
      let r ← next u
      pure (r.1, cost t + r.2))
    oa
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.withQueryCost

/--
info: def leanSphincs.Model.ownCalls : {Message : Type} → leanSphincs.Model.RandomPermutationOracles.Domain ⊕ Message → ℕ :=
fun {Message} x =>
  match x with
  | Sum.inl t => leanSphincs.Model.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.ownCalls

/--
info: def leanSphincs.Model.signingRequests : {Message : Type} →
  leanSphincs.Model.RandomPermutationOracles.Domain ⊕ Message → ℕ :=
fun {Message} x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingRequests

/--
info: def leanSphincs.Model.signingCostGame : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    (PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature) Message) →
      OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let message ←
        simulateQ
            (QueryImpl.ofLift leanSphincs.Model.RandomPermutationOracles
                (OracleComp leanSphincs.Model.RandomPermutationOracles) +
              scheme.sign secretKey)
            (adversary publicKey)
      leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.sign secretKey message)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingCostGame

/--
info: def leanSphincs.Model.SignsWithin : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature → ℕ → ℕ → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Message Signature} scheme maxSignings calls failure =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature) Message),
    (∀ (publicKey : PublicKey), leanSphincs.Model.QueryCostAtMost (adversary publicKey) leanSphincs.Model.ownCalls q) →
      (∀ (publicKey : PublicKey),
          leanSphincs.Model.QueryCostAtMost (adversary publicKey) leanSphincs.Model.signingRequests maxSignings) →
        Pr{let out ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.signingCostGame scheme adversary)}[out.1 = none ∨ calls < out.2] ≤
          failure q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignsWithin

/--
info: structure leanSphincs.Model.CostsAtMost {Seed PublicKey SecretKey Message Signature : Type}
  (scheme : leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
  (keygenCalls verifyCalls : ℕ) : Prop
number of parameters: 8
fields:
  leanSphincs.Model.CostsAtMost.keygen : ∀ (seed : Seed),
      Pr{let out ←
              leanSphincs.Model.runWithRandomPermutation
                  (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                    (scheme.generateKeys seed))}[keygenCalls < out.2] =
        0
  leanSphincs.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
      Pr{let out ←
              leanSphincs.Model.runWithRandomPermutation
                  (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                    (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
        0
constructor:
  leanSphincs.Model.CostsAtMost.mk {Seed PublicKey SecretKey Message Signature : Type}
    {scheme : leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed),
        Pr{let out ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                      (scheme.generateKeys seed))}[keygenCalls < out.2] =
          0)
    (verify :
      ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
        Pr{let out ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                      (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
          0) :
    leanSphincs.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.CostsAtMost

/-! ## The quantum games

Response registers (`Model/Quantum/Oracles.lean`). -/

/--
info: @[reducible] def Quantum.Qrom.Bits : ℕ → Type :=
fun n => Fin n → ZMod 2
-/
#guard_msgs (whitespace := lax) in
#print Quantum.Qrom.Bits

/--
info: @[reducible] def Quantum.Qrom.DigestResponse : Type :=
Quantum.Qrom.Bits 256
-/
#guard_msgs (whitespace := lax) in
#print Quantum.Qrom.DigestResponse

/--
info: @[reducible] def Quantum.Qrom.ExpansionResponse : Type :=
Quantum.Qrom.Bits (8 * 20480)
-/
#guard_msgs (whitespace := lax) in
#print Quantum.Qrom.ExpansionResponse

/-! Bit vectors (`Model/Quantum/Oracles.lean`). -/

/--
info: def leanSphincs.QuantumBridge.bitOf : Bool → ZMod 2 :=
fun b => if b = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.bitOf

/--
info: def leanSphincs.QuantumBridge.ofBits : {n : ℕ} → (Fin n → ZMod 2) → BitVec n :=
fun {n} f => BitVec.cast ⋯ (BitVec.ofBoolListLE (List.ofFn fun i => decide (f i = 1)))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.ofBits

/--
info: def leanSphincs.QuantumBridge.bitsEquiv : (n : ℕ) → BitVec n ≃ (Fin n → ZMod 2) :=
fun n =>
  { toFun := fun v i => leanSphincs.QuantumBridge.bitOf (v.getLsbD ↑i), invFun := leanSphincs.QuantumBridge.ofBits,
    left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.bitsEquiv

/-! Classical execution counters (`Model/Quantum/SufCma.lean`). -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Cmds : Quantum.QuantumOracleSpec → IPFunctor.Endo Quantum.QReg :=
fun spec => Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments spec
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Cmds

/--
info: @[reducible] def leanSphincs.QuantumGame.Charge : Quantum.QuantumOracleSpec → Type 1 :=
fun spec => (A : Quantum.QReg) → (leanSphincs.QuantumGame.Cmds spec).A A → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Charge

/--
info: def leanSphincs.QuantumGame.countFrom : {spec : Quantum.QuantumOracleSpec} →
  leanSphincs.QuantumGame.Charge spec →
    leanSphincs.QuantumGame.Charge spec →
      {X Y : Quantum.QReg → Type} →
        ((u : Quantum.QReg) → X u → ℕ × ℕ → Y u) →
          {A : Quantum.QReg} →
            IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds spec) X A →
              ℕ × ℕ → IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds spec) Y A :=
fun {spec} c d {X Y} leaf x x_1 x_2 =>
  IPFunctor.IFreeM.brecOn (motive := fun x x_3 => ℕ × ℕ → IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds spec) Y x) x_1
    (leanSphincs.QuantumGame.countFrom._f c d leaf) x_2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.countFrom

/--
info: equations:
@[backward_defeq] theorem leanSphincs.QuantumGame.countFrom.eq_1 : ∀ {spec : Quantum.QuantumOracleSpec}
  (c d : leanSphincs.QuantumGame.Charge spec) {X Y : Quantum.QReg → Type}
  (leaf : (u : Quantum.QReg) → X u → ℕ × ℕ → Y u) (x : Quantum.QReg) (x_1 : ℕ × ℕ) (x_4 : X x),
  leanSphincs.QuantumGame.countFrom c d leaf (IPFunctor.IFreeM.pure x_4) x_1 = IPFunctor.IFreeM.pure (leaf x x_4 x_1)
@[backward_defeq] theorem leanSphincs.QuantumGame.countFrom.eq_2 : ∀ {spec : Quantum.QuantumOracleSpec}
  (c d : leanSphincs.QuantumGame.Charge spec) {X Y : Quantum.QReg → Type}
  (leaf : (u : Quantum.QReg) → X u → ℕ × ℕ → Y u) (x : Quantum.QReg) (x_1 : ℕ × ℕ)
  (a : (leanSphincs.QuantumGame.Cmds spec).A x)
  (k :
    (b : (leanSphincs.QuantumGame.Cmds spec).B x a) →
      IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds spec) X ((leanSphincs.QuantumGame.Cmds spec).src x a b)),
  leanSphincs.QuantumGame.countFrom c d leaf (IPFunctor.IFreeM.liftBind a k) x_1 =
    IPFunctor.IFreeM.liftBind a fun b => leanSphincs.QuantumGame.countFrom c d leaf (k b) (x_1.1 + c x a, x_1.2 + d x a)
-/
#guard_msgs (whitespace := lax) in
#print equations leanSphincs.QuantumGame.countFrom

/--
info: @[reducible] def leanSphincs.QuantumGame.countLeaf : {B : Quantum.QReg} →
  {α : Type} →
    (u : Quantum.QReg) → Quantum.QuantumComp₂.Leaf B α u → ℕ × ℕ → Quantum.QuantumComp₂.Leaf B (α × ℕ × ℕ) u :=
fun {B} {α} u l n => ⟨⋯, (l.snd, n)⟩
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.countLeaf

/--
info: def leanSphincs.QuantumGame.countBy : {spec : Quantum.QuantumOracleSpec} →
  leanSphincs.QuantumGame.Charge spec →
    leanSphincs.QuantumGame.Charge spec →
      {A B : Quantum.QReg} → {α : Type} → Quantum.QComp spec A B α → Quantum.QComp spec A B (α × ℕ × ℕ) :=
fun {spec} c d {A B} {α} x => leanSphincs.QuantumGame.countFrom c d leanSphincs.QuantumGame.countLeaf x (0, 0)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.countBy

/-! The signing port, runtime and in-budget winning event (`Model/Quantum/SufCma.lean`). -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Seed : Type :=
Vector UInt8 32
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Seed

/--
info: @[reducible] def leanSphincs.QuantumGame.PK : Type :=
leanSphincs.Spec.Bytes
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.PK

/--
info: @[reducible] def leanSphincs.QuantumGame.Req : Type :=
Vector UInt8 leanSphincs.Spec.MSG_LEN
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Req

/--
info: @[reducible] def leanSphincs.QuantumGame.Resp : Type :=
Option leanSphincs.Spec.Bytes
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Resp

/--
info: @[reducible] def leanSphincs.QuantumGame.Forgery : Type :=
leanSphincs.QuantumGame.Req × leanSphincs.Spec.Bytes
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Forgery

/--
info: @[reducible] def leanSphincs.QuantumGame.F : Type :=
leanSphincs.QuantumGame.Forgery
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.F

/--
info: @[reducible] def leanSphincs.QuantumGame.Log : Type :=
List (leanSphincs.QuantumGame.Req × leanSphincs.QuantumGame.Resp)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Log

/--
info: @[reducible] def leanSphincs.QuantumGame.Output : Type :=
leanSphincs.QuantumGame.Forgery × leanSphincs.QuantumGame.Log
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Output

/--
info: @[reducible] def leanSphincs.QuantumGame.UnitRegister : Quantum.QReg :=
Quantum.QReg.of Unit
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.UnitRegister

/--
info: @[reducible] def leanSphincs.QuantumGame.U : Quantum.QReg :=
leanSphincs.QuantumGame.UnitRegister
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.U

/--
info: inductive leanSphincs.QuantumGame.Port : Type → Type
number of parameters: 1
constructors:
leanSphincs.QuantumGame.Port.direct : {I : Type} → I → leanSphincs.QuantumGame.Port I
leanSphincs.QuantumGame.Port.sign : {I : Type} → leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Port I
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Port

/--
info: @[reducible] def leanSphincs.QuantumGame.directSpec : {I : Type} → (I → Quantum.QReg) → Quantum.QuantumOracleSpec :=
fun {I} R => { Port := I, In := R, Out := R, Result := fun x => Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.directSpec

/--
info: @[reducible] def leanSphincs.QuantumGame.spec : {I : Type} → (I → Quantum.QReg) → Quantum.QuantumOracleSpec :=
fun {I} R =>
  { Port := leanSphincs.QuantumGame.Port I,
    In := fun x =>
      match x with
      | leanSphincs.QuantumGame.Port.direct i => R i
      | leanSphincs.QuantumGame.Port.sign m => leanSphincs.QuantumGame.UnitRegister,
    Out := fun x =>
      match x with
      | leanSphincs.QuantumGame.Port.direct i => R i
      | leanSphincs.QuantumGame.Port.sign m => leanSphincs.QuantumGame.UnitRegister,
    Result := fun x =>
      match x with
      | leanSphincs.QuantumGame.Port.direct i => Unit
      | leanSphincs.QuantumGame.Port.sign m => leanSphincs.QuantumGame.Resp }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.spec

/--
info: @[reducible] def leanSphincs.QuantumGame.Adversary : {I : Type} → (I → Quantum.QReg) → Type 1 :=
fun {I} R =>
  leanSphincs.QuantumGame.PK →
    Quantum.QComp (leanSphincs.QuantumGame.spec R) leanSphincs.QuantumGame.UnitRegister
      leanSphincs.QuantumGame.UnitRegister leanSphincs.QuantumGame.Forgery
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Adversary

/--
info: @[reducible] def leanSphincs.QuantumGame.Action : {I : Type} → (I → Quantum.QReg) → Type :=
fun {I} R => (i : I) → Equiv.Perm (R i).carrier
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Action

/--
info: def leanSphincs.QuantumGame.direct : {I : Type} → leanSphincs.QuantumGame.Port I → ℕ :=
fun {I} x =>
  match x with
  | leanSphincs.QuantumGame.Port.direct i => 1
  | leanSphincs.QuantumGame.Port.sign m => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.direct

/--
info: def leanSphincs.QuantumGame.signing : {I : Type} → leanSphincs.QuantumGame.Port I → ℕ :=
fun {I} x =>
  match x with
  | leanSphincs.QuantumGame.Port.direct i => 0
  | leanSphincs.QuantumGame.Port.sign m => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.signing

/--
info: def leanSphincs.QuantumGame.charge.{u_1} : {I : Type} →
  {R : I → Quantum.QReg} →
    (leanSphincs.QuantumGame.Port I → ℕ) →
      (A : Quantum.QReg) →
        Quantum.QuantumComp.Cmd Quantum.LocalSig.instruments (leanSphincs.QuantumGame.spec R) A → ℕ :=
fun {I} {R} cost A x =>
  match x with
  | Quantum.QuantumComp.Cmd.prim o => 0
  | Quantum.QuantumComp.Cmd.query i E ℓ => cost i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.charge

/--
info: def leanSphincs.QuantumGame.Bounded : {I : Type} →
  {R : I → Quantum.QReg} → leanSphincs.QuantumGame.Adversary R → ℕ → ℕ → Prop :=
fun {I} {R} a q s =>
  ∀ (pk : leanSphincs.QuantumGame.PK),
    IPFunctor.IFreeM.IsChargeBound (a pk) (leanSphincs.QuantumGame.charge leanSphincs.QuantumGame.direct) q ∧
      IPFunctor.IFreeM.IsChargeBound (a pk) (leanSphincs.QuantumGame.charge leanSphincs.QuantumGame.signing) s
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Bounded

/--
info: def leanSphincs.QuantumGame.logAfter.{u_1} : {I : Type} →
  {R : I → Quantum.QReg} →
    {A : Quantum.QReg} →
      (c : Quantum.QuantumComp.Cmd Quantum.LocalSig.instruments (leanSphincs.QuantumGame.spec R) A) →
        c.Resp → leanSphincs.QuantumGame.Log → leanSphincs.QuantumGame.Log :=
fun {I} {R} {A} x x_1 x_2 =>
  match x, x_1, x_2 with
  | Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.sign m) E ℓ, b, log => log ++ [(m, b.down)]
  | x, x_3, log => log
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.logAfter

/--
info: def leanSphincs.QuantumGame.logSigns.{u_1} : {I : Type} →
  {R : I → Quantum.QReg} →
    {X Y : Quantum.QReg → Type} →
      ((u : Quantum.QReg) → X u → leanSphincs.QuantumGame.Log → Y u) →
        {A : Quantum.QReg} →
          IPFunctor.IFreeM
              (Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments (leanSphincs.QuantumGame.spec R)) X A →
            leanSphincs.QuantumGame.Log →
              IPFunctor.IFreeM
                (Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments (leanSphincs.QuantumGame.spec R)) Y A :=
fun {I} {R} {X Y} leaf x x_1 x_2 =>
  IPFunctor.IFreeM.brecOn (motive := fun x x_3 =>
    leanSphincs.QuantumGame.Log →
      IPFunctor.IFreeM (Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments (leanSphincs.QuantumGame.spec R)) Y
        x)
    x_1 (leanSphincs.QuantumGame.logSigns._f leaf) x_2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.logSigns

example {I : Type} {R : I → Quantum.QReg} {X Y : Quantum.QReg → Type}
    (leaf : ∀ u, X u → leanSphincs.QuantumGame.Log → Y u) {A : Quantum.QReg} (x : X A)
    (log : leanSphincs.QuantumGame.Log) :
    leanSphincs.QuantumGame.logSigns (R := R) leaf (.pure x) log = .pure (leaf A x log) := rfl
example {I : Type} {R : I → Quantum.QReg} {X Y : Quantum.QReg → Type}
    (leaf : ∀ u, X u → leanSphincs.QuantumGame.Log → Y u) {A : Quantum.QReg}
    (c : Quantum.QuantumComp.Cmd .instruments (leanSphincs.QuantumGame.spec R) A)
    (k : ∀ b, IPFunctor.IFreeM (Quantum.QuantumComp.toIPFunctor .instruments (leanSphincs.QuantumGame.spec R)) X
      (Quantum.QuantumComp.Cmd.next c b))
    (log : leanSphincs.QuantumGame.Log) :
    leanSphincs.QuantumGame.logSigns leaf (.liftBind c k) log =
      .liftBind c fun b ↦ leanSphincs.QuantumGame.logSigns leaf (k b) (leanSphincs.QuantumGame.logAfter c b log) := rfl

/--
info: def leanSphincs.QuantumGame.logged : {I : Type} →
  {R : I → Quantum.QReg} →
    {A B : Quantum.QReg} →
      {α : Type} →
        Quantum.QComp (leanSphincs.QuantumGame.spec R) A B α →
          Quantum.QComp (leanSphincs.QuantumGame.spec R) A B (α × leanSphincs.QuantumGame.Log) :=
fun {I} {R} {A B} {α} x => leanSphincs.QuantumGame.logSigns (fun x l log => ⟨⋯, (l.snd, log)⟩) x []
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.logged

/--
info: def leanSphincs.QuantumGame.counted : {I : Type} →
  {R : I → Quantum.QReg} →
    {A B : Quantum.QReg} →
      {α : Type} →
        Quantum.QComp (leanSphincs.QuantumGame.spec R) A B α →
          Quantum.QComp (leanSphincs.QuantumGame.spec R) A B (α × ℕ × ℕ) :=
fun {I} {R} {A B} {α} x =>
  leanSphincs.QuantumGame.countBy (leanSphincs.QuantumGame.charge leanSphincs.QuantumGame.direct)
    (leanSphincs.QuantumGame.charge leanSphincs.QuantumGame.signing) x
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.counted

/--
info: structure leanSphincs.QuantumGame.Honest : Type
number of parameters: 0
fields:
  leanSphincs.QuantumGame.Honest.pk : leanSphincs.QuantumGame.PK
  leanSphincs.QuantumGame.Honest.sign : leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp
  leanSphincs.QuantumGame.Honest.verify : leanSphincs.QuantumGame.Forgery → Bool
constructor:
  leanSphincs.QuantumGame.Honest.mk (pk : leanSphincs.QuantumGame.PK)
    (sign : leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp)
    (verify : leanSphincs.QuantumGame.Forgery → Bool) : leanSphincs.QuantumGame.Honest
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Honest

/--
info: def leanSphincs.QuantumGame.fresh : leanSphincs.QuantumGame.Output → Prop :=
fun o =>
  have message := o.1.1;
  have signature := o.1.2;
  have transcript := o.2;
  (message, some signature) ∉ transcript
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.fresh

/--
info: def leanSphincs.QuantumGame.wins : leanSphincs.QuantumGame.Honest → leanSphincs.QuantumGame.Output → Prop :=
fun h o =>
  have forgery := o.1;
  h.verify forgery = true ∧ leanSphincs.QuantumGame.fresh o
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.wins

/--
info: def leanSphincs.QuantumGame.runtimeOf : {I : Type} →
  {R : I → Quantum.QReg} →
    Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) →
      (leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp) →
        Quantum.QuantumRuntime (leanSphincs.QuantumGame.spec R) :=
fun {I} {R} O sign =>
  { D := O.D, init := O.init,
    step := fun x =>
      match x with
      | leanSphincs.QuantumGame.Port.direct i => O.step i
      | leanSphincs.QuantumGame.Port.sign m => (Quantum.SubInstrument.pure (sign m)).frame O.D.carrier }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.runtimeOf

/--
info: def leanSphincs.QuantumGame.lawOf : {I : Type} →
  {R : I → Quantum.QReg} →
    Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) →
      leanSphincs.QuantumGame.Honest →
        leanSphincs.QuantumGame.Adversary R → MeasureTheory.Measure leanSphincs.QuantumGame.Output :=
fun {I} {R} O h a =>
  (leanSphincs.QuantumGame.runtimeOf O h.sign).evalDist₂ Quantum.LocalSig.Interp.instruments
    (leanSphincs.QuantumGame.logged (a h.pk)) (Quantum.SubState.basis ())
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.lawOf

/--
info: def leanSphincs.QuantumGame.winOf : {I : Type} →
  {R : I → Quantum.QReg} →
    Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) →
      leanSphincs.QuantumGame.Honest → leanSphincs.QuantumGame.Adversary R → ENNReal :=
fun {I} {R} O h a => (leanSphincs.QuantumGame.lawOf O h a) {o | leanSphincs.QuantumGame.wins h o}
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.winOf

/--
info: @[reducible] def leanSphincs.QuantumGame.GameResult : Type :=
leanSphincs.QuantumGame.Output × ℕ × ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.GameResult

/--
info: @[reducible] def leanSphincs.QuantumGame.CountedOutput : Type :=
leanSphincs.QuantumGame.GameResult
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.CountedOutput

/--
info: def leanSphincs.QuantumGame.resultOutput : leanSphincs.QuantumGame.GameResult → leanSphincs.QuantumGame.Output :=
fun result => result.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.resultOutput

/--
info: def leanSphincs.QuantumGame.directCount : leanSphincs.QuantumGame.GameResult → ℕ :=
fun result => result.2.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.directCount

/--
info: def leanSphincs.QuantumGame.signCount : leanSphincs.QuantumGame.GameResult → ℕ :=
fun result => result.2.2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.signCount

/--
info: def leanSphincs.QuantumGame.countLawOf : {I : Type} →
  {R : I → Quantum.QReg} →
    Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) →
      leanSphincs.QuantumGame.Honest →
        leanSphincs.QuantumGame.Adversary R → MeasureTheory.Measure leanSphincs.QuantumGame.GameResult :=
fun {I} {R} O h a =>
  (leanSphincs.QuantumGame.runtimeOf O h.sign).evalDist₂ Quantum.LocalSig.Interp.instruments
    (leanSphincs.QuantumGame.counted (leanSphincs.QuantumGame.logged (a h.pk))) (Quantum.SubState.basis ())
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.countLawOf

/--
info: def leanSphincs.QuantumGame.winsWithin : leanSphincs.QuantumGame.Honest →
  ℕ → ℕ → leanSphincs.QuantumGame.GameResult → Prop :=
fun h q s result =>
  leanSphincs.QuantumGame.wins h (leanSphincs.QuantumGame.resultOutput result) ∧
    leanSphincs.QuantumGame.directCount result ≤ q ∧ leanSphincs.QuantumGame.signCount result ≤ s
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.winsWithin

/--
info: def leanSphincs.QuantumGame.winWithin : {I : Type} →
  {R : I → Quantum.QReg} →
    Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) →
      leanSphincs.QuantumGame.Honest → ℕ → ℕ → leanSphincs.QuantumGame.Adversary R → ENNReal :=
fun {I} {R} O h q s a => (leanSphincs.QuantumGame.countLawOf O h a) {o | leanSphincs.QuantumGame.winsWithin h q s o}
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.winWithin

/--
info: @[reducible] def leanSphincs.QuantumGame.Distribution : Type → Type :=
fun Ω => { w // ∑' (ω : Ω), w ω = 1 }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Distribution

/--
info: def leanSphincs.QuantumGame.sampledWin : {I : Type} →
  {R : I → Quantum.QReg} →
    {Ω : Type} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R)) →
          (Ω → leanSphincs.QuantumGame.Honest) → leanSphincs.QuantumGame.Adversary R → ENNReal :=
fun {I} {R} {Ω} μ O h a => ∑' (ω : Ω), ↑μ ω * leanSphincs.QuantumGame.winOf (O ω) (h ω) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.sampledWin

/--
info: def leanSphincs.QuantumGame.sampledWinWithin : {I : Type} →
  {R : I → Quantum.QReg} →
    {Ω : Type} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R)) →
          (Ω → leanSphincs.QuantumGame.Honest) → ℕ → ℕ → leanSphincs.QuantumGame.Adversary R → ENNReal :=
fun {I} {R} {Ω} μ O h q s a => ∑' (ω : Ω), ↑μ ω * leanSphincs.QuantumGame.winWithin (O ω) (h ω) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.sampledWinWithin

/--
info: def leanSphincs.QuantumGame.Secure : {I : Type} →
  {R : I → Quantum.QReg} →
    {Ω : Type} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R)) →
          (Ω → leanSphincs.QuantumGame.Honest) → ℕ → (ℕ → ENNReal) → Prop :=
fun {I} {R} {Ω} μ O h limit bound =>
  ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Adversary R),
    leanSphincs.QuantumGame.sampledWinWithin μ O h q limit a ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Secure

/--
info: def leanSphincs.QuantumGame.unitaryOracle : {I : Type} →
  {R : I → Quantum.QReg} →
    leanSphincs.QuantumGame.Action R → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) :=
fun {I} {R} act =>
  { D := leanSphincs.QuantumGame.UnitRegister, init := Quantum.SubState.basis (),
    step := fun i => (Quantum.SubInstrument.relabel (act i)).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.unitaryOracle

/--
info: def leanSphincs.QuantumGame.runtime : {I : Type} →
  {R : I → Quantum.QReg} →
    leanSphincs.QuantumGame.Action R →
      (leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp) →
        Quantum.QuantumRuntime (leanSphincs.QuantumGame.spec R) :=
fun {I} {R} act => leanSphincs.QuantumGame.runtimeOf (leanSphincs.QuantumGame.unitaryOracle act)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.runtime

/--
info: def leanSphincs.QuantumGame.law : {I : Type} →
  {R : I → Quantum.QReg} →
    leanSphincs.QuantumGame.Action R →
      leanSphincs.QuantumGame.Honest →
        leanSphincs.QuantumGame.Adversary R → MeasureTheory.Measure leanSphincs.QuantumGame.Output :=
fun {I} {R} act => leanSphincs.QuantumGame.lawOf (leanSphincs.QuantumGame.unitaryOracle act)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.law

/--
info: def leanSphincs.QuantumGame.win : {I : Type} →
  {R : I → Quantum.QReg} →
    leanSphincs.QuantumGame.Action R → leanSphincs.QuantumGame.Honest → leanSphincs.QuantumGame.Adversary R → ENNReal :=
fun {I} {R} act => leanSphincs.QuantumGame.winOf (leanSphincs.QuantumGame.unitaryOracle act)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.win

/--
info: def leanSphincs.QuantumGame.countLaw : {I : Type} →
  {R : I → Quantum.QReg} →
    leanSphincs.QuantumGame.Action R →
      leanSphincs.QuantumGame.Honest →
        leanSphincs.QuantumGame.Adversary R → MeasureTheory.Measure leanSphincs.QuantumGame.GameResult :=
fun {I} {R} act => leanSphincs.QuantumGame.countLawOf (leanSphincs.QuantumGame.unitaryOracle act)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.countLaw

/--
info: def leanSphincs.QuantumGame.avg : {T : Type} → [Fintype T] → (T → ENNReal) → ENNReal :=
fun {T} [Fintype T] f => (↑(Fintype.card T))⁻¹ * ∑ t, f t
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.avg

/-! Direct and measured oracle actions (`Model/Quantum/Oracles.lean`). -/

/--
info: @[reducible] def leanSphincs.QuantumGame.pair : Quantum.QReg → Quantum.QReg → Bool → Quantum.QReg :=
fun A B b => if b = true then B else A
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.pair

/--
info: @[reducible] def leanSphincs.QuantumGame.rpmReg : (S : Type) → [Fintype S] → [DecidableEq S] → Bool → Quantum.QReg :=
fun S [Fintype S] [DecidableEq S] => leanSphincs.QuantumGame.pair (Quantum.QReg.of (S × S)) (Quantum.QReg.of (S × S))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmReg

/--
info: @[reducible] def leanSphincs.QuantumGame.romReg : (D : Type) → [Fintype D] → [DecidableEq D] → Bool → Quantum.QReg :=
fun D [Fintype D] [DecidableEq D] =>
  leanSphincs.QuantumGame.pair (Quantum.QReg.of (D × Quantum.Qrom.DigestResponse))
    (Quantum.QReg.of (D × Quantum.Qrom.ExpansionResponse))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romReg

/--
info: def leanSphincs.QuantumGame.romAct : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (D → Quantum.Qrom.DigestResponse) →
        (D → Quantum.Qrom.ExpansionResponse) → leanSphincs.QuantumGame.Action (leanSphincs.QuantumGame.romReg D) :=
fun {D} [Fintype D] [DecidableEq D] H X x =>
  match x with
  | false => Quantum.oracleEquiv H
  | true => Quantum.oracleEquiv X
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romAct

/--
info: def leanSphincs.QuantumGame.rpmAct : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      [AddCommGroup S] → Equiv.Perm S → leanSphincs.QuantumGame.Action (leanSphincs.QuantumGame.rpmReg S) :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] π x =>
  match x with
  | false => Quantum.oracleEquiv ⇑π
  | true => Quantum.oracleEquiv ⇑(Equiv.symm π)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmAct

/--
info: def leanSphincs.QuantumGame.measureAndAnswer : {D Y : Type} →
  [inst : Fintype D] →
    [DecidableEq D] →
      [inst_2 : Fintype Y] →
        [DecidableEq Y] → [AddCommGroup Y] → (D → Y) → Quantum.SubInstrument (D × Y) (D × Y) Unit :=
fun {D Y} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] f =>
  ((Quantum.DSubInstrument.classical (fun x => ()) id).frame Y).bind fun x =>
    Quantum.SubInstrument.relabel (Quantum.oracleEquiv f)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.measureAndAnswer

/--
info: def leanSphincs.QuantumGame.classicalRpmOracle : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      [AddCommGroup S] →
        Equiv.Perm S → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.rpmReg S)) :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] π =>
  { D := leanSphincs.QuantumGame.UnitRegister, init := Quantum.SubState.basis (),
    step := fun x =>
      match x with
      | false => (leanSphincs.QuantumGame.measureAndAnswer ⇑π).frame Unit
      | true => (leanSphincs.QuantumGame.measureAndAnswer ⇑(Equiv.symm π)).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.classicalRpmOracle

/--
info: def leanSphincs.QuantumGame.classicalRomOracle : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (D → Quantum.Qrom.DigestResponse) →
        (D → Quantum.Qrom.ExpansionResponse) →
          Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.romReg D)) :=
fun {D} [Fintype D] [DecidableEq D] H X =>
  { D := leanSphincs.QuantumGame.UnitRegister, init := Quantum.SubState.basis (),
    step := fun x =>
      match x with
      | false => (leanSphincs.QuantumGame.measureAndAnswer H).frame Unit
      | true => (leanSphincs.QuantumGame.measureAndAnswer X).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.classicalRomOracle

/-! The game at a sampled permutation of the Keccak state (`Model/Quantum/Oracles.lean`). -/

/--
info: def leanSphincs.QuantumGame.deterministic : {α : Type} →
  Equiv.Perm leanSphincs.Model.KeccakState → leanSphincs.Spec.Perm α → α :=
fun {α} σ x => evalWithAnswerFn (fun x => 0) (simulateQ (leanSphincs.Model.permutationImpl σ) x)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.deterministic

/--
info: def leanSphincs.QuantumGame.schemeAt : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Seed → Equiv.Perm leanSphincs.Model.KeccakState → leanSphincs.QuantumGame.Honest :=
fun p s σ =>
  have alg := leanSphincs.Spec.scheme p;
  have k := leanSphincs.QuantumGame.deterministic σ (alg.generateKeys s);
  { pk := k.1, sign := fun m => leanSphincs.QuantumGame.deterministic σ (alg.sign k.2 m),
    verify := fun f => leanSphincs.QuantumGame.deterministic σ (alg.verify k.1 f.1 f.2) }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.schemeAt

/--
info: def leanSphincs.QuantumGame.permutationWin : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      [AddCommGroup S] →
        leanSphincs.Model.KeccakState ≃ S →
          leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.rpmReg S) → ENNReal :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] e p a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun s =>
      leanSphincs.QuantumGame.win (leanSphincs.QuantumGame.rpmAct (e.symm.trans (Equiv.trans σ e)))
        (leanSphincs.QuantumGame.schemeAt p s σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.permutationWin

/--
info: def leanSphincs.QuantumGame.permutationWinWithin : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      [AddCommGroup S] →
        leanSphincs.Model.KeccakState ≃ S →
          leanSphincs.Spec.Profile →
            ℕ → ℕ → leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.rpmReg S) → ENNReal :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] e p q s a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun seed =>
      leanSphincs.QuantumGame.winWithin
        (leanSphincs.QuantumGame.unitaryOracle (leanSphincs.QuantumGame.rpmAct (e.symm.trans (Equiv.trans σ e))))
        (leanSphincs.QuantumGame.schemeAt p seed σ) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.permutationWinWithin

/-! Rate and capacity encoding (`Model/Quantum/Oracles.lean`). -/

/--
info: @[reducible] def Quantum.Sponge.KeccakRate : Type :=
Fin 1088 → ZMod 2
-/
#guard_msgs (whitespace := lax) in
#print Quantum.Sponge.KeccakRate

/--
info: @[reducible] def Quantum.Sponge.KeccakCapacity : Type :=
Fin 512 → ZMod 2
-/
#guard_msgs (whitespace := lax) in
#print Quantum.Sponge.KeccakCapacity

/--
info: @[reducible] def leanSphincs.QuantumBridge.X : Type :=
Quantum.Sponge.KeccakRate
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.X

/--
info: @[reducible] def leanSphincs.QuantumBridge.Z : Type :=
Quantum.Sponge.KeccakCapacity
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.Z

/--
info: def leanSphincs.QuantumBridge.laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2) :=
{ toFun := UInt64.toBitVec, invFun := UInt64.ofBitVec, left_inv := leanSphincs.QuantumBridge.laneEquiv._proof_1,
      right_inv := leanSphincs.QuantumBridge.laneEquiv._proof_2 }.trans
  (leanSphincs.QuantumBridge.bitsEquiv 64)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.laneEquiv

example (w : UInt64) (b : Fin 64) :
    leanSphincs.QuantumBridge.laneEquiv w b = leanSphincs.QuantumBridge.bitOf (w.toBitVec.getLsbD b) := rfl

/--
info: def leanSphincs.QuantumBridge.keccakStateEquiv : leanSphincs.Model.KeccakState ≃
  leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z :=
{
  toFun := fun s =>
    (fun j => leanSphincs.QuantumBridge.laneEquiv (leanSphincs.Keccak.lane s (↑j / 64)) ⟨↑j % 64, ⋯⟩, fun j =>
      leanSphincs.QuantumBridge.laneEquiv (leanSphincs.Keccak.lane s (17 + ↑j / 64)) ⟨↑j % 64, ⋯⟩),
  invFun := fun p =>
    Vector.ofFn fun i =>
      leanSphincs.QuantumBridge.laneEquiv.symm fun b =>
        if h : ↑i < 17 then p.1 ⟨64 * ↑i + ↑b, ⋯⟩ else p.2 ⟨64 * (↑i - 17) + ↑b, ⋯⟩,
  left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.keccakStateEquiv

/-! The honest algorithms at fixed hash functions (`Model/Quantum/HashScheme.lean`). -/

/--
info: structure leanSphincs.QuantumGame.HashScheme.Functions : Type
number of parameters: 0
fields:
  leanSphincs.QuantumGame.HashScheme.Functions.keccak256 : leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes
  leanSphincs.QuantumGame.HashScheme.Functions.shake256 : leanSphincs.Spec.Bytes → ℕ → leanSphincs.Spec.Bytes
constructor:
  leanSphincs.QuantumGame.HashScheme.Functions.mk (keccak256 : leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes)
    (shake256 : leanSphincs.Spec.Bytes → ℕ → leanSphincs.Spec.Bytes) : leanSphincs.QuantumGame.HashScheme.Functions
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.Functions

/--
info: def leanSphincs.QuantumGame.HashScheme.merkle : (ℕ → ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes) →
  ℕ → List leanSphincs.Spec.Bytes → Id (List (List leanSphincs.Spec.Bytes)) :=
fun node x x_1 =>
  Nat.brecOn (motive := fun x => List leanSphincs.Spec.Bytes → Id (List (List leanSphincs.Spec.Bytes))) x
    (leanSphincs.QuantumGame.HashScheme.merkle._f node) x_1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.merkle

/--
info: equations:
@[backward_defeq] theorem leanSphincs.QuantumGame.HashScheme.merkle.eq_1 : ∀
  (node : ℕ → ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes) (x : List leanSphincs.Spec.Bytes),
  leanSphincs.QuantumGame.HashScheme.merkle node 0 x = pure [x]
@[backward_defeq] theorem leanSphincs.QuantumGame.HashScheme.merkle.eq_2 : ∀
  (node : ℕ → ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes) (x : List leanSphincs.Spec.Bytes) (height : ℕ),
  leanSphincs.QuantumGame.HashScheme.merkle node height.succ x = do
    let levels ← leanSphincs.QuantumGame.HashScheme.merkle node height x
    have low : List leanSphincs.Spec.Bytes := levels.getLastD []
    let high ←
      List.mapM (fun i => node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) []))
          (List.range (low.length / 2))
    pure (levels ++ [high])
-/
#guard_msgs (whitespace := lax) in
#print equations leanSphincs.QuantumGame.HashScheme.merkle

/--
info: def leanSphincs.QuantumGame.HashScheme.climb : (ℕ → ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes) →
  leanSphincs.Spec.Bytes → ℕ → List leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes :=
fun node value index path =>
  List.foldlM
    (fun value x =>
      match x with
      | (sibling, z) =>
        node (z + 1) (index / 2 ^ (z + 1)) (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value))
    value path.zipIdx
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.climb

/--
info: def leanSphincs.QuantumGame.HashScheme.th : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes :=
fun H P address x => pure (List.take leanSphincs.Spec.N (H.keccak256 (P ++ address ++ x)))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.th

/--
info: def leanSphincs.QuantumGame.HashScheme.secrets : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → ℕ → leanSphincs.Spec.Bytes → Id (List leanSphincs.Spec.Bytes) :=
fun H P S count address =>
  pure (leanSphincs.Spec.chunks (H.shake256 (P ++ address ++ S) (count * leanSphincs.Spec.N)) leanSphincs.Spec.N)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.secrets

/--
info: def leanSphincs.QuantumGame.HashScheme.chain : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → ℕ → ℕ → Id leanSphincs.Spec.Bytes :=
fun H P layer tree leaf i value start stop =>
  List.foldlM
    (fun value j =>
      leanSphincs.QuantumGame.HashScheme.th H P (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.CHAIN leaf i j)
        value)
    value (List.range' start (stop - start))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.chain

/--
info: def leanSphincs.QuantumGame.HashScheme.digits : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → Id (List ℕ) :=
fun H P layer tree leaf M counter =>
  have h :=
    leanSphincs.Spec.toNat
      (H.keccak256 (P ++ leanSphincs.Spec.adrs layer tree leanSphincs.Spec.ENCODING leaf ++ M ++ counter));
  pure (List.map (fun i => h / 2 ^ (256 - 4 * (i + 1)) % 16) (List.range leanSphincs.Spec.V))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.digits

/--
info: def leanSphincs.QuantumGame.HashScheme.wotsSecrets : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → Id (List leanSphincs.Spec.Bytes) :=
fun H P S layer tree leaf =>
  leanSphincs.QuantumGame.HashScheme.secrets H P S leanSphincs.Spec.V
    (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.WOTS_PRF leaf)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.wotsSecrets

/--
info: def leanSphincs.QuantumGame.HashScheme.wotsPk : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → Id leanSphincs.Spec.Bytes :=
fun H P S layer tree leaf => do
  let starts ← leanSphincs.QuantumGame.HashScheme.wotsSecrets H P S layer tree leaf
  let ends ←
    List.mapM
        (fun x =>
          match x with
          | (x, i) => leanSphincs.QuantumGame.HashScheme.chain H P layer tree leaf i x 0 (leanSphincs.Spec.W - 1))
        starts.zipIdx
  leanSphincs.QuantumGame.HashScheme.th H P (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.WOTS_PK leaf)
      ends.flatten
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.wotsPk

/--
info: def leanSphincs.QuantumGame.HashScheme.wotsCounter : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → ℕ → ℕ → Id (Option (ℕ × List ℕ)) :=
fun H P layer tree leaf M x x_1 =>
  Nat.brecOn (motive := fun x => ℕ → Id (Option (ℕ × List ℕ))) x
    (leanSphincs.QuantumGame.HashScheme.wotsCounter._f H P layer tree leaf M) x_1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.wotsCounter

/--
info: equations:
@[backward_defeq] theorem leanSphincs.QuantumGame.HashScheme.wotsCounter.eq_1 : ∀
  (H : leanSphincs.QuantumGame.HashScheme.Functions) (P : leanSphincs.Spec.Bytes) (layer tree leaf : ℕ)
  (M : leanSphincs.Spec.Bytes) (x : ℕ),
  leanSphincs.QuantumGame.HashScheme.wotsCounter H P layer tree leaf M 0 x = pure none
@[backward_defeq] theorem leanSphincs.QuantumGame.HashScheme.wotsCounter.eq_2 : ∀
  (H : leanSphincs.QuantumGame.HashScheme.Functions) (P : leanSphincs.Spec.Bytes) (layer tree leaf : ℕ)
  (M : leanSphincs.Spec.Bytes) (x attempts : ℕ),
  leanSphincs.QuantumGame.HashScheme.wotsCounter H P layer tree leaf M attempts.succ x = do
    let x_1 ← leanSphincs.QuantumGame.HashScheme.digits H P layer tree leaf M (leanSphincs.Spec.be 4 x)
    if x_1.sum = leanSphincs.Spec.T then pure (some (x, x_1))
      else leanSphincs.QuantumGame.HashScheme.wotsCounter H P layer tree leaf M attempts (x + 1)
-/
#guard_msgs (whitespace := lax) in
#print equations leanSphincs.QuantumGame.HashScheme.wotsCounter

/--
info: def leanSphincs.QuantumGame.HashScheme.wotsSign : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes →
    leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → Id (Option leanSphincs.Spec.Bytes) :=
fun H P S layer tree leaf M => do
  let __x ← leanSphincs.QuantumGame.HashScheme.wotsCounter H P layer tree leaf M leanSphincs.Spec.ATTEMPTS 0
  match __x with
    | some (c, x) => do
      let starts ← leanSphincs.QuantumGame.HashScheme.wotsSecrets H P S layer tree leaf
      let values ←
        List.mapM
            (fun x_1 =>
              match x_1 with
              | (start, i) => leanSphincs.QuantumGame.HashScheme.chain H P layer tree leaf i start 0 (x.getD i 0))
            starts.zipIdx
      pure (some (leanSphincs.Spec.be 4 c ++ values.flatten))
    | x => pure none
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.wotsSign

/--
info: def leanSphincs.QuantumGame.HashScheme.wotsPkFromSig : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes →
    ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → Id (Option leanSphincs.Spec.Bytes) :=
fun H P layer tree leaf M sig => do
  let x ← leanSphincs.QuantumGame.HashScheme.digits H P layer tree leaf M (List.take 4 sig)
  if x.sum ≠ leanSphincs.Spec.T then pure none
    else do
      let ends ←
        List.mapM
            (fun x_1 =>
              match x_1 with
              | (value, i) =>
                leanSphincs.QuantumGame.HashScheme.chain H P layer tree leaf i value (x.getD i 0)
                  (leanSphincs.Spec.W - 1))
            (leanSphincs.Spec.chunks (List.drop 4 sig) leanSphincs.Spec.N).zipIdx
      some <$>
          leanSphincs.QuantumGame.HashScheme.th H P (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.WOTS_PK leaf)
            ends.flatten
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.wotsPkFromSig

/--
info: def leanSphincs.QuantumGame.HashScheme.treeNode : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes :=
fun H P layer tree z i x =>
  leanSphincs.QuantumGame.HashScheme.th H P (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.TREE 0 z i) x
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.treeNode

/--
info: def leanSphincs.QuantumGame.HashScheme.forsNode : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → ℕ → ℕ → ℕ → ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes :=
fun H P tree leaf c z i x =>
  leanSphincs.QuantumGame.HashScheme.th H P
    (leanSphincs.Spec.adrs 0 tree leanSphincs.Spec.FORS_TREE leaf z (c * 2 ^ (leanSphincs.Spec.A - z) + i)) x
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.forsNode

/--
info: def leanSphincs.QuantumGame.HashScheme.forsSign : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes →
    leanSphincs.Spec.Bytes → ℕ → ℕ → List ℕ → Id (leanSphincs.Spec.Bytes × leanSphincs.Spec.Bytes) :=
fun H P S tree leaf indices => do
  let __x ←
    List.foldlM
        (fun x x_1 =>
          match x with
          | (roots, sig) =>
            match x_1 with
            | (s, c) =>
              have node := leanSphincs.QuantumGame.HashScheme.forsNode H P tree leaf c;
              do
              let sk ←
                leanSphincs.QuantumGame.HashScheme.secrets H P S (2 ^ leanSphincs.Spec.A)
                    (leanSphincs.Spec.adrs 0 tree leanSphincs.Spec.FORS_PRF leaf 0 (c * 2 ^ leanSphincs.Spec.A))
              let leaves ←
                List.mapM
                    (fun x =>
                      match x with
                      | (x, j) => node 0 j x)
                    sk.zipIdx
              let levels ← leanSphincs.QuantumGame.HashScheme.merkle node leanSphincs.Spec.A leaves
              have path : List leanSphincs.Spec.Bytes :=
                List.map (fun z => (levels.getD z []).getD ((s / 2 ^ z).xor 1) []) (List.range leanSphincs.Spec.A)
              pure (roots ++ (levels.getD leanSphincs.Spec.A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten))
        ([], []) indices.zipIdx
  match __x with
    | (roots, sig) => do
      let key ←
        leanSphincs.QuantumGame.HashScheme.th H P (leanSphincs.Spec.adrs 0 tree leanSphincs.Spec.FORS_ROOTS leaf) roots
      pure (key, sig)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.forsSign

/--
info: def leanSphincs.QuantumGame.HashScheme.forsPkFromSig : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → ℕ → List ℕ → leanSphincs.Spec.Bytes → Id leanSphincs.Spec.Bytes :=
fun H P tree leaf indices sig => do
  let roots ←
    List.mapM
        (fun x =>
          match x with
          | ((s, opening), c) =>
            have node := leanSphincs.QuantumGame.HashScheme.forsNode H P tree leaf c;
            do
            let leafHash ← node 0 s (List.take leanSphincs.Spec.N opening)
            leanSphincs.QuantumGame.HashScheme.climb node leafHash s
                (leanSphincs.Spec.chunks (List.drop leanSphincs.Spec.N opening) leanSphincs.Spec.N))
        (indices.zip (leanSphincs.Spec.chunks sig ((leanSphincs.Spec.A + 1) * leanSphincs.Spec.N))).zipIdx
  leanSphincs.QuantumGame.HashScheme.th H P (leanSphincs.Spec.adrs 0 tree leanSphincs.Spec.FORS_ROOTS leaf)
      roots.flatten
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.forsPkFromSig

/--
info: def leanSphincs.QuantumGame.HashScheme.digest : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → Id (ℕ × List ℕ) :=
fun H R P root m =>
  have d := H.keccak256 (R ++ P ++ root ++ leanSphincs.Spec.FRAME ++ m);
  have bits := leanSphincs.Spec.toNat (List.take 22 d);
  have index :=
    leanSphincs.Spec.toNat (List.take 4 (List.drop 22 d)) % 2 ^ 25 * 2 ^ 5 + (List.getD d 26 0).toNat % 2 ^ 5;
  pure
    (index,
      List.map (fun c => bits / 2 ^ (176 - leanSphincs.Spec.A * (c + 1)) % 2 ^ leanSphincs.Spec.A)
        (List.range leanSphincs.Spec.K))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.digest

/--
info: def leanSphincs.QuantumGame.HashScheme.keygen : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → ℕ → Id (leanSphincs.Spec.Bytes × leanSphincs.Spec.SecretKey) :=
fun H S b =>
  have o :=
    H.shake256
      (leanSphincs.Spec.TAG ++ List.replicate 8 0 ++ leanSphincs.Spec.be 1 b ++
          leanSphincs.Spec.adrs 0 0 leanSphincs.Spec.KEYS ++
        S)
      (leanSphincs.Spec.N + 32);
  have P := List.take leanSphincs.Spec.N o;
  have prf := List.drop leanSphincs.Spec.N o;
  have node := leanSphincs.QuantumGame.HashScheme.treeNode H P 2 0;
  do
  let leaves ← List.mapM (fun j => leanSphincs.QuantumGame.HashScheme.wotsPk H P S 2 0 j) (List.range (2 ^ b))
  let kept ← leanSphincs.QuantumGame.HashScheme.merkle node b leaves
  have __do_jp : List leanSphincs.Spec.Bytes → Id (leanSphincs.Spec.Bytes × leanSphincs.Spec.SecretKey) :=
    fun surrogates => do
    let root ←
      List.foldlM
          (fun root x =>
            match x with
            | (surrogate, j) => node (b + j + 1) 0 (root ++ surrogate))
          ((kept.getD b []).getD 0 []) surrogates.zipIdx
    pure (P ++ root, { S := S, P := P, prf := prf, root := root, b := b, kept := kept, surrogates := surrogates })
  if b < 20 then do
      let surrogates ←
        leanSphincs.QuantumGame.HashScheme.secrets H P S (20 - b) (leanSphincs.Spec.adrs 2 0 leanSphincs.Spec.SURROGATE)
      __do_jp surrogates
    else do
      let surrogates ← pure []
      __do_jp surrogates
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.keygen

/--
info: def leanSphincs.QuantumGame.HashScheme.randomizer : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.SecretKey → leanSphincs.Spec.Bytes → ℕ → ℕ → Id (Option (leanSphincs.Spec.Bytes × ℕ × List ℕ)) :=
fun H sk m x x_1 =>
  Nat.brecOn (motive := fun x => ℕ → Id (Option (leanSphincs.Spec.Bytes × ℕ × List ℕ))) x
    (leanSphincs.QuantumGame.HashScheme.randomizer._f H sk m) x_1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.randomizer

/--
info: equations:
@[backward_defeq] theorem leanSphincs.QuantumGame.HashScheme.randomizer.eq_1 : ∀
  (H : leanSphincs.QuantumGame.HashScheme.Functions) (sk : leanSphincs.Spec.SecretKey) (m : leanSphincs.Spec.Bytes)
  (x : ℕ), leanSphincs.QuantumGame.HashScheme.randomizer H sk m 0 x = pure none
@[backward_defeq] theorem leanSphincs.QuantumGame.HashScheme.randomizer.eq_2 : ∀
  (H : leanSphincs.QuantumGame.HashScheme.Functions) (sk : leanSphincs.Spec.SecretKey) (m : leanSphincs.Spec.Bytes)
  (x attempts : ℕ),
  leanSphincs.QuantumGame.HashScheme.randomizer H sk m attempts.succ x = do
    let __x ← leanSphincs.QuantumGame.HashScheme.digest H (leanSphincs.Spec.be leanSphincs.Spec.N x) sk.P sk.root m
    match __x with
      | (index, indices) =>
        if (leanSphincs.Spec.position index 2).2 < 2 ^ sk.b then
          pure (some (leanSphincs.Spec.be leanSphincs.Spec.N x, index, indices))
        else leanSphincs.QuantumGame.HashScheme.randomizer H sk m attempts ((x + 1) % 2 ^ (8 * leanSphincs.Spec.N))
-/
#guard_msgs (whitespace := lax) in
#print equations leanSphincs.QuantumGame.HashScheme.randomizer

/--
info: def leanSphincs.QuantumGame.HashScheme.signLayer : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.SecretKey →
    ℕ → ℕ → leanSphincs.Spec.Bytes → Id (Option (leanSphincs.Spec.Bytes × leanSphincs.Spec.Bytes)) :=
fun H sk index layer M =>
  match leanSphincs.Spec.position index layer with
  | (tree, leaf) => do
    let __x ← leanSphincs.QuantumGame.HashScheme.wotsSign H sk.P sk.S layer tree leaf M
    match __x with
      | some wots =>
        if layer < 2 then
          have height := leanSphincs.Spec.LAYERS.getD layer 0;
          do
          let leaves ←
            List.mapM (fun j => leanSphincs.QuantumGame.HashScheme.wotsPk H sk.P sk.S layer tree j)
                (List.range (2 ^ height))
          let levels ←
            leanSphincs.QuantumGame.HashScheme.merkle (leanSphincs.QuantumGame.HashScheme.treeNode H sk.P layer tree)
                height leaves
          have path : List leanSphincs.Spec.Bytes :=
            List.map (fun z => (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []) (List.range height)
          pure (some (wots ++ path.flatten, (levels.getD height []).getD 0 []))
        else
          have path := List.map (fun z => (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []) (List.range sk.b);
          pure (some (wots ++ path.flatten ++ sk.surrogates.flatten, sk.root))
      | x => pure none
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.signLayer

/--
info: def leanSphincs.QuantumGame.HashScheme.sign : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.SecretKey → leanSphincs.Spec.Bytes → Id (Option leanSphincs.Spec.Bytes) :=
fun H sk m =>
  if List.length m ≠ leanSphincs.Spec.MSG_LEN then pure none
  else
    have o := H.keccak256 (sk.prf ++ sk.P ++ leanSphincs.Spec.FRAME ++ m);
    do
    let __x ←
      leanSphincs.QuantumGame.HashScheme.randomizer H sk m leanSphincs.Spec.ATTEMPTS
          (leanSphincs.Spec.toNat (List.take leanSphincs.Spec.N o))
    match __x with
      | some (R, index, indices) =>
        match leanSphincs.Spec.position index 0 with
        | (tree, leaf) => do
          let __x ← leanSphincs.QuantumGame.HashScheme.forsSign H sk.P sk.S tree leaf indices
          match __x with
            | (M, fors) => do
              let __x ← leanSphincs.QuantumGame.HashScheme.signLayer H sk index 0 M
              match __x with
                | some (sig0, M) => do
                  let __x ← leanSphincs.QuantumGame.HashScheme.signLayer H sk index 1 M
                  match __x with
                    | some (sig1, M) => do
                      let __x ← leanSphincs.QuantumGame.HashScheme.signLayer H sk index 2 M
                      match __x with
                        | some (sig2, snd) => pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))
                        | x => pure none
                    | x => pure none
                | x => pure none
      | x => pure none
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.sign

/--
info: def leanSphincs.QuantumGame.HashScheme.verifyLayer : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes →
    ℕ → ℕ → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → Id (Option leanSphincs.Spec.Bytes) :=
fun H P index layer M sig =>
  match leanSphincs.Spec.position index layer with
  | (tree, leaf) => do
    let __x ←
      leanSphincs.QuantumGame.HashScheme.wotsPkFromSig H P layer tree leaf M
          (List.take (4 + leanSphincs.Spec.V * leanSphincs.Spec.N) sig)
    match __x with
      | some pk =>
        some <$>
          leanSphincs.QuantumGame.HashScheme.climb (leanSphincs.QuantumGame.HashScheme.treeNode H P layer tree) pk leaf
            (leanSphincs.Spec.chunks (List.drop (4 + leanSphincs.Spec.V * leanSphincs.Spec.N) sig) leanSphincs.Spec.N)
      | x => pure none
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.verifyLayer

/--
info: def leanSphincs.QuantumGame.HashScheme.verify : leanSphincs.QuantumGame.HashScheme.Functions →
  leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → leanSphincs.Spec.Bytes → Id Bool :=
fun H pk m sig =>
  if
      List.length pk ≠ 2 * leanSphincs.Spec.N ∨
        List.length m ≠ leanSphincs.Spec.MSG_LEN ∨ List.length sig ≠ leanSphincs.Spec.SIG then
    pure false
  else
    have P := List.take leanSphincs.Spec.N pk;
    have root := List.drop leanSphincs.Spec.N pk;
    do
    let __x ← leanSphincs.QuantumGame.HashScheme.digest H (List.take leanSphincs.Spec.N sig) P root m
    match __x with
      | (index, indices) =>
        match leanSphincs.Spec.position index 0 with
        | (tree, leaf) => do
          let M ←
            leanSphincs.QuantumGame.HashScheme.forsPkFromSig H P tree leaf indices
                (List.take (leanSphincs.Spec.K * (leanSphincs.Spec.A + 1) * leanSphincs.Spec.N)
                  (List.drop leanSphincs.Spec.N sig))
          have s0 : List UInt8 :=
            List.drop (leanSphincs.Spec.N + leanSphincs.Spec.K * (leanSphincs.Spec.A + 1) * leanSphincs.Spec.N) sig
          let __x ←
            leanSphincs.QuantumGame.HashScheme.verifyLayer H P index 0 M
                (List.take (4 + leanSphincs.Spec.V * leanSphincs.Spec.N + 5 * leanSphincs.Spec.N) s0)
          match __x with
            | some M =>
              have s1 := List.drop (4 + leanSphincs.Spec.V * leanSphincs.Spec.N + 5 * leanSphincs.Spec.N) s0;
              do
              let __x ←
                leanSphincs.QuantumGame.HashScheme.verifyLayer H P index 1 M
                    (List.take (4 + leanSphincs.Spec.V * leanSphincs.Spec.N + 5 * leanSphincs.Spec.N) s1)
              match __x with
                | some M =>
                  have s2 := List.drop (4 + leanSphincs.Spec.V * leanSphincs.Spec.N + 5 * leanSphincs.Spec.N) s1;
                  do
                  let __x ← leanSphincs.QuantumGame.HashScheme.verifyLayer H P index 2 M s2
                  match __x with
                    | some M => pure (M == root)
                    | x => pure false
                | x => pure false
            | x => pure false
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.verify

/--
info: def leanSphincs.QuantumGame.HashScheme.honest : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Seed → leanSphincs.QuantumGame.HashScheme.Functions → leanSphincs.QuantumGame.Honest :=
fun p s H =>
  have k := (leanSphincs.QuantumGame.HashScheme.keygen H (Vector.toList s) p.b).run;
  { pk := k.1, sign := fun m => (leanSphincs.QuantumGame.HashScheme.sign H k.2 (Vector.toList m)).run,
    verify := fun f => (leanSphincs.QuantumGame.HashScheme.verify H k.1 (Vector.toList f.1) f.2).run }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.honest

/--
info: def leanSphincs.QuantumGame.HashScheme.bytes : (count : ℕ) → BitVec (8 * count) → leanSphincs.Spec.Bytes :=
fun count value => List.ofFn fun index => { toBitVec := BitVec.extractLsb' (8 * ↑index) 8 value }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.bytes

/--
info: def leanSphincs.QuantumGame.HashScheme.romHashes : {D : Type} →
  (leanSphincs.Spec.Bytes → D) →
    (D → Quantum.Qrom.DigestResponse) →
      (D → Quantum.Qrom.ExpansionResponse) → leanSphincs.QuantumGame.HashScheme.Functions :=
fun {D} enc H X =>
  {
    keccak256 := fun m =>
      leanSphincs.QuantumGame.HashScheme.bytes 32 ((leanSphincs.QuantumBridge.bitsEquiv 256).symm (H (enc m))),
    shake256 := fun m l =>
      List.take l
        (leanSphincs.QuantumGame.HashScheme.bytes 20480
          ((leanSphincs.QuantumBridge.bitsEquiv (8 * 20480)).symm (X (enc m)))) }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashScheme.romHashes

/-! Sampled worlds, honest schemes and oracle instances (`Model/Quantum/Security.lean`). -/

/--
info: def leanSphincs.QuantumGame.uniform : (Ω : Type) →
  [Fintype Ω] → [Nonempty Ω] → leanSphincs.QuantumGame.Distribution Ω :=
fun Ω [Fintype Ω] [Nonempty Ω] => ⟨fun x => (↑(Fintype.card Ω))⁻¹, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.uniform

/--
info: def leanSphincs.QuantumGame.rpmAction : Equiv.Perm leanSphincs.Model.KeccakState →
  leanSphincs.QuantumGame.Action
    (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)) :=
fun σ =>
  leanSphincs.QuantumGame.rpmAct
    (leanSphincs.QuantumBridge.keccakStateEquiv.symm.trans (Equiv.trans σ leanSphincs.QuantumBridge.keccakStateEquiv))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmAction

/--
info: @[reducible] def leanSphincs.QuantumGame.PermWorld : Type :=
Equiv.Perm leanSphincs.Model.KeccakState × leanSphincs.QuantumGame.Seed
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.PermWorld

/--
info: @[reducible] def leanSphincs.QuantumGame.HashWorld : Type → Type :=
fun D => (D → Quantum.Qrom.DigestResponse) × (D → Quantum.Qrom.ExpansionResponse) × leanSphincs.QuantumGame.Seed
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.HashWorld

/--
info: def leanSphincs.QuantumGame.permHonest : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.PermWorld → leanSphincs.QuantumGame.Honest :=
fun p w => leanSphincs.QuantumGame.schemeAt p w.2 w.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.permHonest

/--
info: def leanSphincs.QuantumGame.hashHonest : {D : Type} →
  (leanSphincs.Spec.Bytes → D) →
    leanSphincs.Spec.Profile → leanSphincs.QuantumGame.HashWorld D → leanSphincs.QuantumGame.Honest :=
fun {D} enc p w =>
  leanSphincs.QuantumGame.HashScheme.honest p w.2.2 (leanSphincs.QuantumGame.HashScheme.romHashes enc w.1 w.2.1)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.hashHonest

/--
info: def leanSphincs.QuantumGame.classicalPermutation : leanSphincs.QuantumGame.PermWorld →
  Quantum.QuantumRuntime
    (leanSphincs.QuantumGame.directSpec
      (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))) :=
fun w =>
  leanSphincs.QuantumGame.classicalRpmOracle
    (leanSphincs.QuantumBridge.keccakStateEquiv.symm.trans (Equiv.trans w.1 leanSphincs.QuantumBridge.keccakStateEquiv))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.classicalPermutation

/--
info: def leanSphincs.QuantumGame.quantumPermutation : leanSphincs.QuantumGame.PermWorld →
  Quantum.QuantumRuntime
    (leanSphincs.QuantumGame.directSpec
      (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))) :=
fun w => leanSphincs.QuantumGame.unitaryOracle (leanSphincs.QuantumGame.rpmAction w.1)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.quantumPermutation

/--
info: def leanSphincs.QuantumGame.classicalHashes : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      leanSphincs.QuantumGame.HashWorld D →
        Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.romReg D)) :=
fun {D} [Fintype D] [DecidableEq D] w => leanSphincs.QuantumGame.classicalRomOracle w.1 w.2.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.classicalHashes

/--
info: def leanSphincs.QuantumGame.quantumHashes : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      leanSphincs.QuantumGame.HashWorld D →
        Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.romReg D)) :=
fun {D} [Fintype D] [DecidableEq D] w =>
  leanSphincs.QuantumGame.unitaryOracle (leanSphincs.QuantumGame.romAct w.1 w.2.1)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.quantumHashes

/--
info: def leanSphincs.QuantumGame.romAt : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (leanSphincs.Spec.Bytes → D) →
        leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] enc p a =>
  leanSphincs.QuantumGame.avg fun H =>
    leanSphincs.QuantumGame.avg fun X =>
      leanSphincs.QuantumGame.avg fun s =>
        leanSphincs.QuantumGame.win (leanSphincs.QuantumGame.romAct H X)
          (leanSphincs.QuantumGame.HashScheme.honest p s (leanSphincs.QuantumGame.HashScheme.romHashes enc H X)) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romAt

/--
info: def leanSphincs.QuantumGame.rpmWin : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Adversary
      (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)) →
    ENNReal :=
fun p a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun s =>
      leanSphincs.QuantumGame.win (leanSphincs.QuantumGame.rpmAction σ) (leanSphincs.QuantumGame.schemeAt p s σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmWin

/--
info: def leanSphincs.QuantumGame.romAtWithin : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (leanSphincs.Spec.Bytes → D) →
        leanSphincs.Spec.Profile →
          ℕ → ℕ → leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] enc p q s a =>
  leanSphincs.QuantumGame.sampledWinWithin (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
    leanSphincs.QuantumGame.quantumHashes (leanSphincs.QuantumGame.hashHonest enc p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romAtWithin

/--
info: def leanSphincs.QuantumGame.rpmWinWithin : leanSphincs.Spec.Profile →
  ℕ →
    ℕ →
      leanSphincs.QuantumGame.Adversary
          (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)) →
        ENNReal :=
fun p q s a =>
  leanSphincs.QuantumGame.sampledWinWithin (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    leanSphincs.QuantumGame.quantumPermutation (leanSphincs.QuantumGame.permHonest p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmWinWithin

/-! Coherent choice of port (`Model/Quantum/Security.lean`). -/

/--
info: def leanSphincs.QuantumGame.Choice.perm : {R : Bool → Quantum.QReg} →
  {C : Quantum.QReg} →
    C.carrier ≃ (R false).carrier ⊕ (R true).carrier → leanSphincs.QuantumGame.Action R → Equiv.Perm C.carrier :=
fun {R} {C} e act => (e.trans (Equiv.sumCongr (act false) (act true))).trans e.symm
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.perm

/--
info: def leanSphincs.QuantumGame.Choice.choiceAct : {R : Bool → Quantum.QReg} →
  {C : Quantum.QReg} →
    C.carrier ≃ (R false).carrier ⊕ (R true).carrier →
      leanSphincs.QuantumGame.Action R → leanSphincs.QuantumGame.Action fun x => C :=
fun {R} {C} e act x => leanSphincs.QuantumGame.Choice.perm e act
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.choiceAct

/--
info: @[reducible] def leanSphincs.QuantumGame.Choice.rpmChoiceReg : (S : Type) →
  [Fintype S] → [DecidableEq S] → Quantum.QReg :=
fun S [Fintype S] [DecidableEq S] => Quantum.QReg.of (Bool × S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.rpmChoiceReg

/--
info: def leanSphincs.QuantumGame.Choice.rpmSplit : (S : Type) →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      (leanSphincs.QuantumGame.Choice.rpmChoiceReg S).carrier ≃
        (leanSphincs.QuantumGame.rpmReg S false).carrier ⊕ (leanSphincs.QuantumGame.rpmReg S true).carrier :=
fun S [Fintype S] [DecidableEq S] => Equiv.boolProdEquivSum (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.rpmSplit

/--
info: def leanSphincs.QuantumGame.Choice.rpmChoiceWin : leanSphincs.Spec.Profile →
  (leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)) →
    ENNReal :=
fun p a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun s =>
      leanSphincs.QuantumGame.win
        (leanSphincs.QuantumGame.Choice.choiceAct
          (leanSphincs.QuantumGame.Choice.rpmSplit (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))
          (leanSphincs.QuantumGame.rpmAction σ))
        (leanSphincs.QuantumGame.schemeAt p s σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.rpmChoiceWin

/--
info: def leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin : leanSphincs.Spec.Profile →
  ℕ →
    ℕ →
      (leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)) →
        ENNReal :=
fun p q s a =>
  leanSphincs.QuantumGame.sampledWinWithin (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (fun w =>
      leanSphincs.QuantumGame.unitaryOracle
        (leanSphincs.QuantumGame.Choice.choiceAct
          (leanSphincs.QuantumGame.Choice.rpmSplit (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))
          (leanSphincs.QuantumGame.rpmAction w.1)))
    (leanSphincs.QuantumGame.permHonest p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin

/--
info: @[reducible] def leanSphincs.QuantumGame.Choice.romChoiceReg : (D : Type) →
  [Fintype D] → [DecidableEq D] → Quantum.QReg :=
fun D [Fintype D] [DecidableEq D] =>
  Quantum.QReg.of (D × Quantum.Qrom.DigestResponse ⊕ D × Quantum.Qrom.ExpansionResponse)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceReg

/--
info: def leanSphincs.QuantumGame.Choice.romSplit : (D : Type) →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (leanSphincs.QuantumGame.Choice.romChoiceReg D).carrier ≃
        (leanSphincs.QuantumGame.romReg D false).carrier ⊕ (leanSphincs.QuantumGame.romReg D true).carrier :=
fun D [Fintype D] [DecidableEq D] => Equiv.refl (leanSphincs.QuantumGame.Choice.romChoiceReg D).carrier
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romSplit

/--
info: def leanSphincs.QuantumGame.Choice.romChoiceAt : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (leanSphincs.Spec.Bytes → D) →
        leanSphincs.Spec.Profile →
          (leanSphincs.QuantumGame.Adversary fun x => leanSphincs.QuantumGame.Choice.romChoiceReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] enc p a =>
  leanSphincs.QuantumGame.avg fun H =>
    leanSphincs.QuantumGame.avg fun Xp =>
      leanSphincs.QuantumGame.avg fun s =>
        leanSphincs.QuantumGame.win
          (leanSphincs.QuantumGame.Choice.choiceAct (leanSphincs.QuantumGame.Choice.romSplit D)
            (leanSphincs.QuantumGame.romAct H Xp))
          (leanSphincs.QuantumGame.HashScheme.honest p s (leanSphincs.QuantumGame.HashScheme.romHashes enc H Xp)) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceAt

/--
info: def leanSphincs.QuantumGame.Choice.romChoiceAtWithin : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (leanSphincs.Spec.Bytes → D) →
        leanSphincs.Spec.Profile →
          ℕ →
            ℕ → (leanSphincs.QuantumGame.Adversary fun x => leanSphincs.QuantumGame.Choice.romChoiceReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] enc p q s a =>
  leanSphincs.QuantumGame.sampledWinWithin (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
    (fun w =>
      leanSphincs.QuantumGame.unitaryOracle
        (leanSphincs.QuantumGame.Choice.choiceAct (leanSphincs.QuantumGame.Choice.romSplit D)
          (leanSphincs.QuantumGame.romAct w.1 w.2.1)))
    (leanSphincs.QuantumGame.hashHonest enc p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceAtWithin

/-! Parallel query layers (`Model/Quantum/SufCma.lean`). -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.Port : ℕ → Type → Type :=
fun P I => leanSphincs.QuantumGame.Port (Fin P → I)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Port

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.reg : {I : Type} →
  (P : ℕ) → (I → Quantum.QReg) → (Fin P → I) → Quantum.QReg :=
fun {I} P R b => Quantum.QReg.of ((j : Fin P) → (R (b j)).carrier)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.reg

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.spec : {I : Type} →
  ℕ → (I → Quantum.QReg) → Quantum.QuantumOracleSpec :=
fun {I} P R => leanSphincs.QuantumGame.spec (leanSphincs.QuantumGame.Parallel.reg P R)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.spec

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.Adversary : {I : Type} → ℕ → (I → Quantum.QReg) → Type 1 :=
fun {I} P R => leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.Parallel.reg P R)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Adversary

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.Honest : Type :=
leanSphincs.QuantumGame.Honest
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Honest

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.Bounded : {I : Type} →
  {P : ℕ} → {R : I → Quantum.QReg} → leanSphincs.QuantumGame.Parallel.Adversary P R → ℕ → ℕ → Prop :=
fun {I} {P} {R} a q s => leanSphincs.QuantumGame.Bounded a q s
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Bounded

/--
info: def leanSphincs.QuantumGame.Parallel.act : {I : Type} →
  {R : I → Quantum.QReg} →
    (P : ℕ) →
      leanSphincs.QuantumGame.Action R → leanSphincs.QuantumGame.Action (leanSphincs.QuantumGame.Parallel.reg P R) :=
fun {I} {R} P A b => Equiv.piCongrRight fun j => A (b j)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.act

/--
info: def leanSphincs.QuantumGame.Parallel.oracle : {I : Type} →
  {R : I → Quantum.QReg} →
    (P : ℕ) →
      leanSphincs.QuantumGame.Action R →
        Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R)) :=
fun {I} {R} P A => leanSphincs.QuantumGame.unitaryOracle (leanSphincs.QuantumGame.Parallel.act P A)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.oracle

/--
info: def leanSphincs.QuantumGame.Parallel.sampledWin : {I Ω : Type} →
  {P : ℕ} →
    {R : I → Quantum.QReg} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Parallel.Honest) → leanSphincs.QuantumGame.Parallel.Adversary P R → ENNReal :=
fun {I Ω} {P} {R} μ O h a => leanSphincs.QuantumGame.sampledWin μ O h a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.sampledWin

/--
info: def leanSphincs.QuantumGame.Parallel.sampledWinWithin : {I Ω : Type} →
  {P : ℕ} →
    {R : I → Quantum.QReg} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Parallel.Honest) →
            ℕ → ℕ → leanSphincs.QuantumGame.Parallel.Adversary P R → ENNReal :=
fun {I Ω} {P} {R} μ O h q s a => leanSphincs.QuantumGame.sampledWinWithin μ O h q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.sampledWinWithin

/--
info: def leanSphincs.QuantumGame.Parallel.Secure : {I Ω : Type} →
  (P : ℕ) →
    (R : I → Quantum.QReg) →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Parallel.Honest) → ℕ → (ℕ → ENNReal) → Prop :=
fun {I Ω} P R μ O h s bound => leanSphincs.QuantumGame.Secure μ O h s bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Secure

/-! Direct and coherent parallel games (`Model/Quantum/Security.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.hashes : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (P : ℕ) →
        leanSphincs.QuantumGame.HashWorld D →
          Quantum.QuantumRuntime
            (leanSphincs.QuantumGame.directSpec
              (leanSphincs.QuantumGame.Parallel.reg P (leanSphincs.QuantumGame.romReg D))) :=
fun {D} [Fintype D] [DecidableEq D] P w =>
  leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.romAct w.1 w.2.1)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.hashes

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.choiceReg : (D : Type) →
  [Fintype D] → [DecidableEq D] → Unit → Quantum.QReg :=
fun D [Fintype D] [DecidableEq D] x => leanSphincs.QuantumGame.Choice.romChoiceReg D
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.choiceReg

/--
info: def leanSphincs.QuantumGame.Parallel.choiceHashes : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      (P : ℕ) →
        leanSphincs.QuantumGame.HashWorld D →
          Quantum.QuantumRuntime
            (leanSphincs.QuantumGame.directSpec
              (leanSphincs.QuantumGame.Parallel.reg P fun x => leanSphincs.QuantumGame.Choice.romChoiceReg D)) :=
fun {D} [Fintype D] [DecidableEq D] P w =>
  leanSphincs.QuantumGame.Parallel.oracle P
    (leanSphincs.QuantumGame.Choice.choiceAct (leanSphincs.QuantumGame.Choice.romSplit D)
      (leanSphincs.QuantumGame.romAct w.1 w.2.1))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.choiceHashes

/--
info: def leanSphincs.QuantumGame.Parallel.romAt : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      {P : ℕ} →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] {P} enc p a =>
  leanSphincs.QuantumGame.Parallel.sampledWin (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
    (leanSphincs.QuantumGame.Parallel.hashes P) (leanSphincs.QuantumGame.hashHonest enc p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romAt

/--
info: def leanSphincs.QuantumGame.Parallel.romChoiceAt : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      {P : ℕ} →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] {P} enc p a =>
  leanSphincs.QuantumGame.Parallel.sampledWin (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
    (leanSphincs.QuantumGame.Parallel.choiceHashes P) (leanSphincs.QuantumGame.hashHonest enc p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romChoiceAt

/--
info: def leanSphincs.QuantumGame.Parallel.romAtWithin : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      {P : ℕ} →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            ℕ → ℕ → leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] {P} enc p q s a =>
  leanSphincs.QuantumGame.Parallel.sampledWinWithin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D)) (leanSphincs.QuantumGame.Parallel.hashes P)
    (leanSphincs.QuantumGame.hashHonest enc p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romAtWithin

/--
info: def leanSphincs.QuantumGame.Parallel.romChoiceAtWithin : {D : Type} →
  [inst : Fintype D] →
    [inst_1 : DecidableEq D] →
      {P : ℕ} →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            ℕ →
              ℕ →
                leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D) → ENNReal :=
fun {D} [Fintype D] [DecidableEq D] {P} enc p q s a =>
  leanSphincs.QuantumGame.Parallel.sampledWinWithin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
    (leanSphincs.QuantumGame.Parallel.choiceHashes P) (leanSphincs.QuantumGame.hashHonest enc p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romChoiceAtWithin

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.Rpm : Bool → Quantum.QReg :=
leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Rpm

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts : Unit → Quantum.QReg :=
fun x => leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.RpmC : Unit → Quantum.QReg :=
leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.RpmC

/--
info: def leanSphincs.QuantumGame.Parallel.permutations : (P : ℕ) →
  leanSphincs.QuantumGame.PermWorld →
    Quantum.QuantumRuntime
      (leanSphincs.QuantumGame.directSpec
        (leanSphincs.QuantumGame.Parallel.reg P
          (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)))) :=
fun P w => leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.rpmAction w.1)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.permutations

/--
info: def leanSphincs.QuantumGame.Parallel.choicePermutations : (P : ℕ) →
  leanSphincs.QuantumGame.PermWorld →
    Quantum.QuantumRuntime
      (leanSphincs.QuantumGame.directSpec
        (leanSphincs.QuantumGame.Parallel.reg P fun x =>
          leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))) :=
fun P w =>
  leanSphincs.QuantumGame.Parallel.oracle P
    (leanSphincs.QuantumGame.Choice.choiceAct
      (leanSphincs.QuantumGame.Choice.rpmSplit (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))
      (leanSphincs.QuantumGame.rpmAction w.1))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.choicePermutations

/--
info: def leanSphincs.QuantumGame.Parallel.rpmWin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm → ENNReal :=
fun {P} p a =>
  leanSphincs.QuantumGame.Parallel.sampledWin (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P) (leanSphincs.QuantumGame.permHonest p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.rpmWin

/--
info: def leanSphincs.QuantumGame.Parallel.rpmChoiceWin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts → ENNReal :=
fun {P} p a =>
  leanSphincs.QuantumGame.Parallel.sampledWin (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P) (leanSphincs.QuantumGame.permHonest p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.rpmChoiceWin

/--
info: def leanSphincs.QuantumGame.Parallel.permutationWin : {P : ℕ} →
  {S : Type} →
    [inst : Fintype S] →
      [inst_1 : DecidableEq S] →
        [AddCommGroup S] →
          leanSphincs.Model.KeccakState ≃ S →
            leanSphincs.Spec.Profile →
              leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.rpmReg S) → ENNReal :=
fun {P} {S} [Fintype S] [DecidableEq S] [AddCommGroup S] e p a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun s =>
      leanSphincs.QuantumGame.win
        (leanSphincs.QuantumGame.Parallel.act P (leanSphincs.QuantumGame.rpmAct (e.symm.trans (Equiv.trans σ e))))
        (leanSphincs.QuantumGame.schemeAt p s σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.permutationWin

/--
info: def leanSphincs.QuantumGame.Parallel.rpmWinWithin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ → ℕ → leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm → ENNReal :=
fun {P} p q s a =>
  leanSphincs.QuantumGame.Parallel.sampledWinWithin (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P) (leanSphincs.QuantumGame.permHonest p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.rpmWinWithin

/--
info: def leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ →
      ℕ →
        leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts →
          ENNReal :=
fun {P} p q s a =>
  leanSphincs.QuantumGame.Parallel.sampledWinWithin (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P) (leanSphincs.QuantumGame.permHonest p) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin

/--
info: def leanSphincs.QuantumGame.Parallel.permutationWinWithin : {P : ℕ} →
  {S : Type} →
    [inst : Fintype S] →
      [inst_1 : DecidableEq S] →
        [AddCommGroup S] →
          leanSphincs.Model.KeccakState ≃ S →
            leanSphincs.Spec.Profile →
              ℕ → ℕ → leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.rpmReg S) → ENNReal :=
fun {P} {S} [Fintype S] [DecidableEq S] [AddCommGroup S] e p q s a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun seed =>
      leanSphincs.QuantumGame.winWithin
        (leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.rpmAct (e.symm.trans (Equiv.trans σ e))))
        (leanSphincs.QuantumGame.schemeAt p seed σ) q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.permutationWinWithin

/-! Security predicates (`Model/Quantum/Security.lean`). -/

/--
info: def leanSphincs.QuantumGame.QromSecure : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ENNReal → Prop :=
fun p P q limit bound =>
  ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D] (enc : leanSphincs.Spec.Bytes → D),
    Set.InjOn enc {m | List.length m ≤ 842} →
      (∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
          leanSphincs.QuantumGame.Parallel.romAtWithin enc p q limit a ≤ bound) ∧
        ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
          leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q limit a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.QromSecure

/--
info: def leanSphincs.QuantumGame.QrpmDirectSecure : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ENNReal → Prop :=
fun p P q limit bound =>
  ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
    leanSphincs.QuantumGame.Parallel.rpmWinWithin p q limit a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.QrpmDirectSecure

/--
info: def leanSphincs.QuantumGame.QrpmCoherentSecure : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ENNReal → Prop :=
fun p P q limit bound =>
  ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
    leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q limit a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.QrpmCoherentSecure

/--
info: def leanSphincs.QuantumGame.MeasuredRpmSecure : leanSphincs.Spec.Profile → ℕ → (ℕ → ENNReal) → Prop :=
fun p limit bound =>
  leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    leanSphincs.QuantumGame.classicalPermutation (leanSphincs.QuantumGame.permHonest p) limit bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.MeasuredRpmSecure

/-! ## Quantum proof regressions

The following checks preserve the sharper estimates and numerical certificates independently of
the seven guarantees in `Statements/QuantumSecurity.lean`. -/

/-! The quantum random-permutation model (`Proof/Quantum/Model.lean`). -/

/--
info: inductive Quantum.PermutationPort : Type
number of parameters: 0
constructors:
Quantum.PermutationPort.forward : Quantum.PermutationPort
Quantum.PermutationPort.inverse : Quantum.PermutationPort
-/
#guard_msgs (whitespace := lax) in
#print Quantum.PermutationPort

/--
info: @[reducible] def Quantum.qrpmSpec : (S : Type) → [Fintype S] → [DecidableEq S] → Quantum.QuantumOracleSpec :=
fun S [Fintype S] [DecidableEq S] =>
  { Port := Quantum.PermutationPort, In := fun x => Quantum.QReg.of (S × S), Out := fun x => Quantum.QReg.of (S × S),
    Result := fun x => Unit }
-/
#guard_msgs (whitespace := lax) in
#print Quantum.qrpmSpec

/--
info: def Quantum.permutationRuntime : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] → [AddCommGroup S] → Equiv.Perm S → Quantum.QuantumRuntime (Quantum.qrpmSpec S) :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] φ =>
  { D := Quantum.QReg.of Unit, init := Quantum.SubState.basis (),
    step := fun x =>
      match x with
      | Quantum.PermutationPort.forward => (Quantum.oracleQuery ⇑φ).frame Unit
      | Quantum.PermutationPort.inverse => (Quantum.oracleQuery ⇑(Equiv.symm φ)).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print Quantum.permutationRuntime

/--
info: def Quantum.qrpmEvalDistMap.{u, v, w, u_1} : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      [AddCommGroup S] →
        {L : Quantum.LocalSig} →
          {W : Quantum.QReg → Type w} →
            {A : Quantum.QReg} →
              {β : Type u_1} →
                [inst_3 : MeasurableSpace β] →
                  L.Interp →
                    Quantum.QuantumComp L (Quantum.qrpmSpec S) W A →
                      Quantum.SubState A.carrier →
                        (Equiv.Perm S → (u : Quantum.QReg) × W u → β) → MeasureTheory.Measure β :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] {L} {W} {A} {β} [MeasurableSpace β] I x ρ f =>
  Quantum.sampledEvalDistMap Quantum.permutationRuntime I x ρ f
-/
#guard_msgs (whitespace := lax) in
#print Quantum.qrpmEvalDistMap

/--
info: def Quantum.qrpmEvalDist.{u, v, w} : {S : Type} →
  [inst : Fintype S] →
    [inst_1 : DecidableEq S] →
      [AddCommGroup S] →
        {L : Quantum.LocalSig} →
          {W : Quantum.QReg → Type w} →
            {A : Quantum.QReg} →
              [inst_3 : MeasurableSpace ((u : Quantum.QReg) × W u)] →
                L.Interp →
                  Quantum.QuantumComp L (Quantum.qrpmSpec S) W A →
                    Quantum.SubState A.carrier → MeasureTheory.Measure ((u : Quantum.QReg) × W u) :=
fun {S} [Fintype S] [DecidableEq S] [AddCommGroup S] {L} {W} {A} [MeasurableSpace ((u : Quantum.QReg) × W u)] I x ρ =>
  Quantum.sampledEvalDist Quantum.permutationRuntime I x ρ
-/
#guard_msgs (whitespace := lax) in
#print Quantum.qrpmEvalDist

/-! Width-one register transport (`Proof/Quantum/Parallel/OneDef.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.portOne : {I : Type} → (Fin 1 → I) ≃ I :=
fun {I} => { toFun := fun b => b default, invFun := fun i x => i, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.portOne

/--
info: def leanSphincs.QuantumGame.Parallel.regOne : {I : Type} →
  {R : I → Quantum.QReg} →
    (b : Fin 1 → I) → (leanSphincs.QuantumGame.Parallel.reg 1 R b).carrier ≃ (R (b default)).carrier :=
fun {I} {R} b => Equiv.piUnique fun j => (R (b j)).carrier
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.regOne

/--
info: def leanSphincs.QuantumGame.Parallel.regConst : {I : Type} →
  {R : I → Quantum.QReg} →
    (i : I) →
      (R i).carrier ≃
        (leanSphincs.QuantumGame.Parallel.reg 1 R (leanSphincs.QuantumGame.Parallel.portOne.symm i)).carrier :=
fun {I} {R} i => { toFun := fun x x_1 => x, invFun := fun v => v default, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.regConst

/--
info: def leanSphincs.QuantumGame.Parallel.restore : {A B : Quantum.QReg} →
  A.carrier ≃ B.carrier →
    (E : Quantum.QReg) → Quantum.LocalSig.instruments.Op (Quantum.QReg.of (B.carrier × E.carrier)) :=
fun {A B} e E =>
  ⟨Unit,
    ⟨fun x => Quantum.QReg.of (A.carrier × E.carrier),
      Quantum.SubInstrument.relabel (e.symm.prodCongr (Equiv.refl E.carrier))⟩⟩
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.restore

/--
info: def leanSphincs.QuantumGame.Parallel.reindex : {I J : Type} →
  {R : I → Quantum.QReg} →
    {R' : J → Quantum.QReg} →
      (j : I → J) →
        ((i : I) → (R i).carrier ≃ (R' (j i)).carrier) →
          {X : Quantum.QReg → Type} →
            {A : Quantum.QReg} →
              IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)) X A →
                IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R')) X A :=
fun {I J} {R} {R'} j e {X} x x_1 => IPFunctor.IFreeM.brecOn x_1 (leanSphincs.QuantumGame.Parallel.reindex._f j e)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.reindex

/--
info: equations:
@[backward_defeq] theorem leanSphincs.QuantumGame.Parallel.reindex.eq_1 : ∀ {I J : Type} {R : I → Quantum.QReg}
  {R' : J → Quantum.QReg} (j : I → J) (e : (i : I) → (R i).carrier ≃ (R' (j i)).carrier) {X : Quantum.QReg → Type}
  (x : Quantum.QReg) (x_3 : X x),
  leanSphincs.QuantumGame.Parallel.reindex j e (IPFunctor.IFreeM.pure x_3) = IPFunctor.IFreeM.pure x_3
@[backward_defeq] theorem leanSphincs.QuantumGame.Parallel.reindex.eq_2 : ∀ {I J : Type} {R : I → Quantum.QReg}
  {R' : J → Quantum.QReg} (j : I → J) (e : (i : I) → (R i).carrier ≃ (R' (j i)).carrier) {X : Quantum.QReg → Type}
  (x : Quantum.QReg) (o : Quantum.LocalSig.instruments.Op x)
  (k :
    (b : (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)).B x (Quantum.QuantumComp.Cmd.prim o)) →
      IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)) X
        ((leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)).src x (Quantum.QuantumComp.Cmd.prim o) b)),
  leanSphincs.QuantumGame.Parallel.reindex j e (IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim o) k) =
    IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim o) fun b =>
      leanSphincs.QuantumGame.Parallel.reindex j e (k b)
@[backward_defeq] theorem leanSphincs.QuantumGame.Parallel.reindex.eq_3 : ∀ {I J : Type} {R : I → Quantum.QReg}
  {R' : J → Quantum.QReg} (j : I → J) (e : (i : I) → (R i).carrier ≃ (R' (j i)).carrier) {X : Quantum.QReg → Type}
  (x : Quantum.QReg) (m : leanSphincs.QuantumGame.Req) (E : Quantum.QReg)
  (ℓ : x.carrier ≃ ((leanSphincs.QuantumGame.spec R).In (leanSphincs.QuantumGame.Port.sign m)).carrier × E.carrier)
  (k :
    (b :
        (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)).B x
          (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.sign m) E ℓ)) →
      IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)) X
        ((leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)).src x
          (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.sign m) E ℓ) b)),
  leanSphincs.QuantumGame.Parallel.reindex j e
      (IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.sign m) E ℓ) k) =
    IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.sign m) E ℓ) fun b =>
      leanSphincs.QuantumGame.Parallel.reindex j e (k b)
@[backward_defeq] theorem leanSphincs.QuantumGame.Parallel.reindex.eq_4 : ∀ {I J : Type} {R : I → Quantum.QReg}
  {R' : J → Quantum.QReg} (j : I → J) (e : (i : I) → (R i).carrier ≃ (R' (j i)).carrier) {X : Quantum.QReg → Type}
  (x : Quantum.QReg) (i : I) (E : Quantum.QReg)
  (ℓ : x.carrier ≃ ((leanSphincs.QuantumGame.spec R).In (leanSphincs.QuantumGame.Port.direct i)).carrier × E.carrier)
  (k :
    (b :
        (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)).B x
          (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.direct i) E ℓ)) →
      IPFunctor.IFreeM (leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)) X
        ((leanSphincs.QuantumGame.Cmds (leanSphincs.QuantumGame.spec R)).src x
          (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.direct i) E ℓ) b)),
  leanSphincs.QuantumGame.Parallel.reindex j e
      (IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.direct i) E ℓ) k) =
    IPFunctor.IFreeM.liftBind
      (Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Port.direct (j i)) E
        (ℓ.trans ((e i).prodCongr (Equiv.refl E.carrier))))
      fun b =>
      IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim (leanSphincs.QuantumGame.Parallel.restore (e i) E))
        fun x_1 => leanSphincs.QuantumGame.Parallel.reindex j e (k b)
-/
#guard_msgs (whitespace := lax) in
#print equations leanSphincs.QuantumGame.Parallel.reindex

/--
info: def leanSphincs.QuantumGame.Parallel.toScalar : {I : Type} →
  {R : I → Quantum.QReg} → leanSphincs.QuantumGame.Parallel.Adversary 1 R → leanSphincs.QuantumGame.Adversary R :=
fun {I} {R} a pk =>
  leanSphincs.QuantumGame.Parallel.reindex (fun b => b default) leanSphincs.QuantumGame.Parallel.regOne (a pk)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.toScalar

/--
info: def leanSphincs.QuantumGame.Parallel.ofScalar : {I : Type} →
  {R : I → Quantum.QReg} → leanSphincs.QuantumGame.Adversary R → leanSphincs.QuantumGame.Parallel.Adversary 1 R :=
fun {I} {R} a pk =>
  leanSphincs.QuantumGame.Parallel.reindex (⇑leanSphincs.QuantumGame.Parallel.portOne.symm)
    leanSphincs.QuantumGame.Parallel.regConst (a pk)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.ofScalar

/-! Finite addresses and the games at this encoding (`Proof/Quantum/Games/Encoding.lean`). -/

/--
info: @[reducible] def leanSphincs.QuantumBridge.Address : Type :=
ZMod 843 × (Fin 842 → ZMod 256)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.Address

/--
info: def leanSphincs.QuantumBridge.address : List UInt8 → leanSphincs.QuantumBridge.Address :=
fun s => (↑s.length, fun i => ↑(s.getD (↑i) 0).toNat)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.address

/--
info: def leanSphincs.QuantumGame.romWin : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) → ENNReal :=
fun p a => leanSphincs.QuantumGame.romAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romWin

/--
info: def leanSphincs.QuantumGame.romWinWithin : leanSphincs.Spec.Profile →
  ℕ →
    ℕ →
      leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) → ENNReal :=
fun p q s a => leanSphincs.QuantumGame.romAtWithin leanSphincs.QuantumBridge.address p q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romWinWithin

/--
info: def leanSphincs.QuantumGame.Choice.romChoiceWin : leanSphincs.Spec.Profile →
  (leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address) →
    ENNReal :=
fun p a => leanSphincs.QuantumGame.Choice.romChoiceAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceWin

/--
info: def leanSphincs.QuantumGame.Choice.romChoiceWinWithin : leanSphincs.Spec.Profile →
  ℕ →
    ℕ →
      (leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address) →
        ENNReal :=
fun p q s a => leanSphincs.QuantumGame.Choice.romChoiceAtWithin leanSphincs.QuantumBridge.address p q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceWinWithin

/--
info: def leanSphincs.QuantumGame.Parallel.romWin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) →
      ENNReal :=
fun {P} p a => leanSphincs.QuantumGame.Parallel.romAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romWin

/--
info: def leanSphincs.QuantumGame.Parallel.romChoiceWin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Parallel.Adversary P
        (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address) →
      ENNReal :=
fun {P} p a => leanSphincs.QuantumGame.Parallel.romChoiceAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romChoiceWin

/--
info: def leanSphincs.QuantumGame.Parallel.romWinWithin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ →
      ℕ →
        leanSphincs.QuantumGame.Parallel.Adversary P
            (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) →
          ENNReal :=
fun {P} p q s a => leanSphincs.QuantumGame.Parallel.romAtWithin leanSphincs.QuantumBridge.address p q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romWinWithin

/--
info: def leanSphincs.QuantumGame.Parallel.romChoiceWinWithin : {P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ →
      ℕ →
        leanSphincs.QuantumGame.Parallel.Adversary P
            (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address) →
          ENNReal :=
fun {P} p q s a => leanSphincs.QuantumGame.Parallel.romChoiceAtWithin leanSphincs.QuantumBridge.address p q s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.romChoiceWinWithin

/-! `Proof/Quantum/Results/Scalar.lean` -/

/--
info: @leanSphincs.QuantumEstimates.qromUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
      leanSphincs.QuantumGame.quantumHashes (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.standard)
      130687 (leanSphincs.QuantumGame.Curves.Qrom.curve leanSphincs.Spec.Profile.standard)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromUnforgeabilityStandard

/--
info: @leanSphincs.QuantumEstimates.qromUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
      leanSphincs.QuantumGame.quantumHashes (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.automated)
      33981680 (leanSphincs.QuantumGame.Curves.Qrom.curve leanSphincs.Spec.Profile.automated)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromUnforgeabilityAutomated

/--
info: leanSphincs.QuantumEstimates.romWin_le : ∀ (p : leanSphincs.Spec.Profile) (q : ℕ)
  (a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)),
  leanSphincs.QuantumGame.romWinWithin p q p.limit a ≤ leanSphincs.QuantumGame.Curves.Qrom.curve p q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romWin_le

/--
info: leanSphincs.QuantumEstimates.romWin_half : ∀ (p : leanSphincs.Spec.Profile),
  ∀ q ≤ 2 ^ 64,
    ∀ (a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)),
      leanSphincs.QuantumGame.romWinWithin p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romWin_half

/--
info: leanSphincs.QuantumEstimates.romChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) (q : ℕ)
  (a :
    leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address),
  leanSphincs.QuantumGame.Choice.romChoiceWinWithin p q p.limit a ≤ leanSphincs.QuantumGame.Curves.Qrom.curve p (2 * q)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romChoiceWin_le

/--
info: leanSphincs.QuantumEstimates.romChoiceWin_half : ∀ (p : leanSphincs.Spec.Profile),
  ∀ q ≤ 2 ^ 64,
    ∀
      (a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address),
      leanSphincs.QuantumGame.Choice.romChoiceWinWithin p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romChoiceWin_half

/--
info: leanSphincs.QuantumEstimates.qrpmUnforgeabilityStandard : leanSphincs.QuantumGame.Secure
  (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld) leanSphincs.QuantumGame.quantumPermutation
  (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 130687
  (leanSphincs.QuantumGame.Curves.Qrpm.curve leanSphincs.Spec.Profile.standard)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmUnforgeabilityStandard

/--
info: leanSphincs.QuantumEstimates.qrpmUnforgeabilityAutomated : leanSphincs.QuantumGame.Secure
  (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld) leanSphincs.QuantumGame.quantumPermutation
  (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 33981680
  (leanSphincs.QuantumGame.Curves.Qrpm.curve leanSphincs.Spec.Profile.automated)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmUnforgeabilityAutomated

/--
info: leanSphincs.QuantumEstimates.permutationWin_le : ∀ (p : leanSphincs.Spec.Profile) (q : ℕ)
  (a :
    leanSphincs.QuantumGame.Adversary
      (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))),
  leanSphincs.QuantumGame.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q p.limit a ≤
    leanSphincs.QuantumGame.Curves.Qrpm.curve p q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.permutationWin_le

/--
info: leanSphincs.QuantumEstimates.permutationWin_half : ∀ (p : leanSphincs.Spec.Profile),
  ∀ q ≤ 2 ^ 64,
    ∀
      (a :
        leanSphincs.QuantumGame.Adversary
          (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))),
      leanSphincs.QuantumGame.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.permutationWin_half

/--
info: leanSphincs.QuantumEstimates.rpmChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) (q : ℕ)
  (a :
    leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)),
  leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin p q p.limit a ≤ leanSphincs.QuantumGame.Curves.Qrpm.curve p (2 * q)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.rpmChoiceWin_le

/--
info: leanSphincs.QuantumEstimates.rpmChoiceWin_half : ∀ (p : leanSphincs.Spec.Profile),
  ∀ q ≤ 2 ^ 64,
    ∀
      (a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)),
      leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.rpmChoiceWin_half

/--
info: leanSphincs.QuantumEstimates.romWin_standard_le : ∀ q ≤ 2 ^ 64,
  ∀ (a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)),
    leanSphincs.QuantumGame.romWinWithin leanSphincs.Spec.Profile.standard q 130687 a ≤ 799 / 2 ^ 36
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romWin_standard_le

/--
info: leanSphincs.QuantumEstimates.romChoiceWin_standard_le : ∀ q ≤ 2 ^ 64,
  ∀
    (a :
      leanSphincs.QuantumGame.Adversary fun x =>
        leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address),
    leanSphincs.QuantumGame.Choice.romChoiceWinWithin leanSphincs.Spec.Profile.standard q 130687 a ≤ 794 / 2 ^ 34
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romChoiceWin_standard_le

/--
info: leanSphincs.QuantumEstimates.romWin_automated_le : ∀ q ≤ 2 ^ 64,
  ∀ (a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)),
    leanSphincs.QuantumGame.romWinWithin leanSphincs.Spec.Profile.automated q 33981680 a ≤ 788 / 2 ^ 36
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romWin_automated_le

/--
info: leanSphincs.QuantumEstimates.romChoiceWin_automated_le : ∀ q ≤ 2 ^ 64,
  ∀
    (a :
      leanSphincs.QuantumGame.Adversary fun x =>
        leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address),
    leanSphincs.QuantumGame.Choice.romChoiceWinWithin leanSphincs.Spec.Profile.automated q 33981680 a ≤ 787 / 2 ^ 34
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.romChoiceWin_automated_le

/--
info: leanSphincs.QuantumEstimates.permutationWin_standard_le : ∀ q ≤ 2 ^ 64,
  ∀
    (a :
      leanSphincs.QuantumGame.Adversary
        (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))),
    leanSphincs.QuantumGame.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv
        leanSphincs.Spec.Profile.standard q 130687 a ≤
      774 / 2 ^ 29
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.permutationWin_standard_le

/--
info: leanSphincs.QuantumEstimates.rpmChoiceWin_standard_le : ∀ q ≤ 2 ^ 64,
  ∀
    (a :
      leanSphincs.QuantumGame.Adversary fun x =>
        leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)),
    leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin leanSphincs.Spec.Profile.standard q 130687 a ≤ 770 / 2 ^ 27
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.rpmChoiceWin_standard_le

/--
info: leanSphincs.QuantumEstimates.permutationWin_automated_le : ∀ q ≤ 2 ^ 64,
  ∀
    (a :
      leanSphincs.QuantumGame.Adversary
        (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))),
    leanSphincs.QuantumGame.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv
        leanSphincs.Spec.Profile.automated q 33981680 a ≤
      950 / 2 ^ 29
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.permutationWin_automated_le

/--
info: leanSphincs.QuantumEstimates.rpmChoiceWin_automated_le : ∀ q ≤ 2 ^ 64,
  ∀
    (a :
      leanSphincs.QuantumGame.Adversary fun x =>
        leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)),
    leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin leanSphincs.Spec.Profile.automated q 33981680 a ≤ 949 / 2 ^ 27
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.rpmChoiceWin_automated_le

/-! `Proof/Quantum/Results/ParallelQrom.lean` -/

/--
info: @leanSphincs.QuantumEstimates.parallelRomAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile) (q s : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 (leanSphincs.QuantumGame.romReg D)),
  leanSphincs.QuantumGame.Parallel.romAtWithin enc p q s a =
    leanSphincs.QuantumGame.romAtWithin enc p q s (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomAt_one

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoiceAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile) (q s : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 (leanSphincs.QuantumGame.Parallel.choiceReg D)),
  leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q s a =
    leanSphincs.QuantumGame.Choice.romChoiceAtWithin enc p q s (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoiceAt_one

/--
info: @leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (P : ℕ),
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.Parallel.choiceReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.choiceHashes P) (leanSphincs.QuantumGame.hashHonest enc p) p.limit
        (leanSphincs.QuantumGame.Parallel.curve p P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeability

/--
info: @leanSphincs.QuantumEstimates.qromParallelUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (P : ℕ),
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.romReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.hashes P) (leanSphincs.QuantumGame.hashHonest enc p) p.limit
        (leanSphincs.QuantumGame.Parallel.curve p P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromParallelUnforgeability

/--
info: @leanSphincs.QuantumEstimates.qromParallelUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P : ℕ),
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.romReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.hashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.standard) 130687
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.standard P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromParallelUnforgeabilityStandard

/--
info: @leanSphincs.QuantumEstimates.qromParallelUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P : ℕ),
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.romReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.hashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.automated) 33981680
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.automated P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromParallelUnforgeabilityAutomated

/--
info: @leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P : ℕ),
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.Parallel.choiceReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.choiceHashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.standard) 130687
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.standard P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityStandard

/--
info: @leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P : ℕ),
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.Parallel.choiceReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.choiceHashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.automated) 33981680
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.automated P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromParallelChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.QuantumEstimates.parallelRomAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ)
      (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
      leanSphincs.QuantumGame.Parallel.romAtWithin enc p q p.limit a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomAt_le

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoiceAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ)
      (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
      leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q p.limit a ≤
        leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoiceAt_le

/--
info: leanSphincs.QuantumEstimates.parallelRomWin_le : ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)),
  leanSphincs.QuantumGame.Parallel.romWinWithin p q p.limit a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomWin_le

/--
info: leanSphincs.QuantumEstimates.parallelRomChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ)
  (a :
    leanSphincs.QuantumGame.Parallel.Adversary P
      (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address)),
  leanSphincs.QuantumGame.Parallel.romChoiceWinWithin p q p.limit a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoiceWin_le

/--
info: @leanSphincs.QuantumEstimates.parallelRom_standard_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P q : ℕ) (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
      leanSphincs.QuantumGame.Parallel.romAtWithin enc leanSphincs.Spec.Profile.standard q 130687 a ≤
        73 * ↑P * ↑q ^ 2 / 2 ^ 160 + 3 * ↑P * ↑q * 2 ^ 20 / 2 ^ 160 + 2⁻¹ ^ 84
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRom_standard_closed

/--
info: @leanSphincs.QuantumEstimates.parallelRom_automated_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P q : ℕ) (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
      leanSphincs.QuantumGame.Parallel.romAtWithin enc leanSphincs.Spec.Profile.automated q 33981680 a ≤
        106 * ↑P * ↑q ^ 2 / 2 ^ 160 + 3 * ↑P * ↑q / 2 ^ 160 + 2⁻¹ ^ 84
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRom_automated_closed

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoice_standard_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P q : ℕ) (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
      leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc leanSphincs.Spec.Profile.standard q 130687 a ≤
        73 * ↑P * ↑q ^ 2 / 2 ^ 160 + 3 * ↑P * ↑q * 2 ^ 20 / 2 ^ 160 + 2⁻¹ ^ 84
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoice_standard_closed

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoice_automated_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (P q : ℕ) (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
      leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc leanSphincs.Spec.Profile.automated q 33981680 a ≤
        106 * ↑P * ↑q ^ 2 / 2 ^ 160 + 3 * ↑P * ↑q / 2 ^ 160 + 2⁻¹ ^ 84
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoice_automated_closed

/--
info: @leanSphincs.QuantumEstimates.parallelRom_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ),
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Parallel.depth i →
          ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
            leanSphincs.QuantumGame.Parallel.romAtWithin enc p q p.limit a ≤
              leanSphincs.QuantumGame.Parallel.upper p i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRom_grid

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoice_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ),
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Parallel.depth i →
          ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
            leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q p.limit a ≤
              leanSphincs.QuantumGame.Parallel.upper p i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoice_grid

/--
info: @leanSphincs.QuantumEstimates.parallelRom_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (P q : ℕ),
      q ≤ leanSphincs.QuantumGame.Parallel.depth i →
        P * q ≤ leanSphincs.QuantumGame.Parallel.work p i →
          ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
            leanSphincs.QuantumGame.Parallel.romAtWithin enc p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRom_work_half

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoice_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (P q : ℕ),
      q ≤ leanSphincs.QuantumGame.Parallel.depth i →
        P * q ≤ leanSphincs.QuantumGame.Parallel.work p i →
          ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
            leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoice_work_half

/--
info: @leanSphincs.QuantumEstimates.parallelRom_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ),
      q ≤ 2 ^ 40 →
        (P * q ≤ if p = leanSphincs.Spec.Profile.standard then 2 ^ 114 else 2 ^ 113) →
          ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)),
            leanSphincs.QuantumGame.Parallel.romAtWithin enc p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRom_depth40_half

/--
info: @leanSphincs.QuantumEstimates.parallelRomChoice_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ),
      q ≤ 2 ^ 40 →
        (P * q ≤ if p = leanSphincs.Spec.Profile.standard then 2 ^ 114 else 2 ^ 113) →
          ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
            leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRomChoice_depth40_half

/--
info: leanSphincs.QuantumEstimates.parallelWidth_boundary : ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6),
  leanSphincs.QuantumGame.Parallel.raw p (leanSphincs.QuantumGame.Parallel.lastWidth p i)
        (leanSphincs.QuantumGame.Parallel.depth i) ≤
      2⁻¹ ∧
    2⁻¹ <
      leanSphincs.QuantumGame.Parallel.raw p (leanSphincs.QuantumGame.Parallel.lastWidth p i + 1)
        (leanSphincs.QuantumGame.Parallel.depth i)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelWidth_boundary

/-! `Proof/Quantum/Results/ParallelQrpm.lean` -/

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_one : ∀ (p : leanSphincs.Spec.Profile) (q s : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q s a =
    leanSphincs.QuantumGame.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q s
      (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_one

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_one : ∀ (p : leanSphincs.Spec.Profile) (q s : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q s a =
    leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin p q s (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_one

/--
info: leanSphincs.QuantumEstimates.parallelQrpmSecure_one : ∀ (p : leanSphincs.Spec.Profile) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Parallel.Secure 1 leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.permutations 1) (leanSphincs.QuantumGame.permHonest p) p.limit b ↔
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      leanSphincs.QuantumGame.quantumPermutation (leanSphincs.QuantumGame.permHonest p) p.limit b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmSecure_one

/--
info: leanSphincs.QuantumEstimates.parallelQrpmChoiceSecure_one : ∀ (p : leanSphincs.Spec.Profile) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Parallel.Secure 1 leanSphincs.QuantumGame.Parallel.RpmC
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.choicePermutations 1) (leanSphincs.QuantumGame.permHonest p) p.limit b ↔
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (fun w =>
        leanSphincs.QuantumGame.unitaryOracle
          (leanSphincs.QuantumGame.Choice.choiceAct
            (leanSphincs.QuantumGame.Choice.rpmSplit (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))
            (leanSphincs.QuantumGame.rpmAction w.1)))
      (leanSphincs.QuantumGame.permHonest p) p.limit b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmChoiceSecure_one

/--
info: leanSphincs.QuantumEstimates.parallelQrpmUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P) (leanSphincs.QuantumGame.permHonest p) p.limit
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve p P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmUnforgeability

/--
info: leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P) (leanSphincs.QuantumGame.permHonest p) p.limit
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve p (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeability

/--
info: leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityStandard : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 130687
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.standard P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityStandard

/--
info: leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityAutomated : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 33981680
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.automated P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmUnforgeabilityAutomated

/--
info: leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityStandard : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 130687
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.standard (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityStandard

/--
info: leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityAutomated : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 33981680
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.automated (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelQrpmChoiceUnforgeabilityAutomated

/--
info: leanSphincs.QuantumEstimates.parallelRpmWin_eq : ∀ (p : leanSphincs.Spec.Profile) (P q s : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.rpmWinWithin p q s a =
    leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q s a
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmWin_eq

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_le : ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q p.limit a ≤
    leanSphincs.QuantumGame.Parallel.Qrpm.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_le

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q p.limit a ≤
    leanSphincs.QuantumGame.Parallel.Qrpm.curve p (2 * P) q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_le

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_standard_closed : ∀ (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv
      leanSphincs.Spec.Profile.standard q 130687 a ≤
    (2700 * ↑P * ↑q ^ 2 + 1728 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 3 / 2 ^ 56
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_standard_closed

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_automated_closed : ∀ (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv
      leanSphincs.Spec.Profile.automated q 33981680 a ≤
    (3888 * ↑P * ↑q ^ 2 + 1728 * ↑P * ↑q) / 2 ^ 160 + 3 / 2 ^ 56
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_automated_closed

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_standard_closed : ∀ (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin leanSphincs.Spec.Profile.standard q 130687 a ≤
    (5400 * ↑P * ↑q ^ 2 + 3456 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 3 / 2 ^ 56
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_standard_closed

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_automated_closed : ∀ (P q : ℕ)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin leanSphincs.Spec.Profile.automated q 33981680 a ≤
    (7776 * ↑P * ↑q ^ 2 + 3456 * ↑P * ↑q) / 2 ^ 160 + 3 / 2 ^ 56
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_automated_closed

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_grid : ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ),
  P ≤ leanSphincs.QuantumGame.Parallel.width j →
    q ≤ leanSphincs.QuantumGame.Parallel.depth i →
      ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
        leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q p.limit a ≤
          leanSphincs.QuantumGame.Parallel.Qrpm.upper p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_grid

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_grid : ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ),
  P ≤ leanSphincs.QuantumGame.Parallel.width j →
    q ≤ leanSphincs.QuantumGame.Parallel.depth i →
      ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC),
        leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q p.limit a ≤
          leanSphincs.QuantumGame.Parallel.Qrpm.upper p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_grid

/--
info: leanSphincs.QuantumEstimates.parallelRpmWidth_boundary : ∀ (p : leanSphincs.Spec.Profile)
  (m : leanSphincs.QuantumGame.Parallel.Qrpm.Mode) (i : Fin 6),
  leanSphincs.QuantumGame.Parallel.Qrpm.raw p
        (leanSphincs.QuantumGame.Parallel.Qrpm.slots m (leanSphincs.QuantumGame.Parallel.Qrpm.lastWidth p m i))
        (leanSphincs.QuantumGame.Parallel.depth i) ≤
      2⁻¹ ∧
    2⁻¹ <
      leanSphincs.QuantumGame.Parallel.Qrpm.raw p
        (leanSphincs.QuantumGame.Parallel.Qrpm.slots m (leanSphincs.QuantumGame.Parallel.Qrpm.lastWidth p m i + 1))
        (leanSphincs.QuantumGame.Parallel.depth i)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmWidth_boundary

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_work_half : ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (P q : ℕ),
  q ≤ leanSphincs.QuantumGame.Parallel.depth i →
    P * q ≤ leanSphincs.QuantumGame.Parallel.Qrpm.work p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i →
      ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
        leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q p.limit a ≤
          2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_work_half

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_work_half : ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (P q : ℕ),
  q ≤ leanSphincs.QuantumGame.Parallel.depth i →
    P * q ≤ leanSphincs.QuantumGame.Parallel.Qrpm.work p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i →
      ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC),
        leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_work_half

/--
info: leanSphincs.QuantumEstimates.parallelPermutationWin_depth40_half : ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ),
  q ≤ 2 ^ 40 →
    (P * q ≤ if p = leanSphincs.Spec.Profile.standard then 2 ^ 109 else 2 ^ 108) →
      ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
        leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q p.limit a ≤
          2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelPermutationWin_depth40_half

/--
info: leanSphincs.QuantumEstimates.parallelRpmChoiceWin_depth40_half : ∀ (p : leanSphincs.Spec.Profile) (P q : ℕ),
  q ≤ 2 ^ 40 →
    (P * q ≤ if p = leanSphincs.Spec.Profile.standard then 2 ^ 108 else 2 ^ 107) →
      ∀ (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC),
        leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.parallelRpmChoiceWin_depth40_half

/-! ### Quantum bounds

Shared rates and losses (`Proof/Quantum/Bounds/Common.lean`). -/

/--
info: def leanSphincs.QuantumGame.Stopped.limit : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 2 ^ 20
  | leanSphincs.Spec.Profile.automated => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.limit

/--
info: def leanSphincs.QuantumGame.Stopped.Grades.priorRate : ℕ → ℕ → ENNReal :=
fun T L => ↑T * ↑L / 2 ^ 160
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.Grades.priorRate

/--
info: def leanSphincs.QuantumGame.Stopped.Grades.priorBudget : ℕ → ℕ → ℕ → ENNReal :=
fun s T L => ↑s * (4 * leanSphincs.QuantumGame.Stopped.Grades.priorRate T L) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.Grades.priorBudget

/--
info: def leanSphincs.QuantumGame.Curves.priceBound : leanSphincs.Spec.Profile → ENNReal :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.automated => ENNReal.ofReal (15668 / 10000 / 2 ^ 160)
  | leanSphincs.Spec.Profile.standard => ENNReal.ofReal (4242 / 10000 / 2 ^ 160)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.priceBound

/--
info: def leanSphincs.QuantumGame.StaticWave.Wots.qromWotsLoss : leanSphincs.Spec.Profile → ENNReal :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => (2 ^ 347)⁻¹
  | leanSphincs.Spec.Profile.automated => (2 ^ 337)⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.StaticWave.Wots.qromWotsLoss

/--
info: def leanSphincs.QuantumGame.StaticWave.windowLoss : leanSphincs.Spec.Profile → ENNReal :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => (2 ^ 800)⁻¹
  | leanSphincs.Spec.Profile.automated => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.StaticWave.windowLoss

/-! Scalar QROM and QRPM curves (`Proof/Quantum/Bounds/Scalar.lean`). -/

/--
info: structure leanSphincs.QuantumGame.Stopped.CostLedger : Type
number of parameters: 0
fields:
  leanSphincs.QuantumGame.Stopped.CostLedger.selection : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.jump : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.recorded : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.program : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.fresh : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.verifier : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.linear : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.errors : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.hidden : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.reads : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.scan : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.comparisons : ENNReal
  leanSphincs.QuantumGame.Stopped.CostLedger.bad : ENNReal
constructor:
  leanSphincs.QuantumGame.Stopped.CostLedger.mk
    (selection jump recorded program fresh verifier linear errors hidden reads scan comparisons bad : ENNReal) :
    leanSphincs.QuantumGame.Stopped.CostLedger
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.CostLedger

/--
info: def leanSphincs.QuantumGame.Stopped.CostLedger.classical : leanSphincs.QuantumGame.Stopped.CostLedger → ENNReal :=
fun l => ((l.selection + l.jump) ^ 2⁻¹ + l.recorded ^ 2⁻¹) ^ 2 + l.program
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.CostLedger.classical

/--
info: def leanSphincs.QuantumGame.Stopped.CostLedger.event : leanSphincs.QuantumGame.Stopped.CostLedger → ENNReal :=
fun l => (l.fresh + l.verifier + (l.classical + l.linear) ^ 2⁻¹) ^ 2 + l.errors
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.CostLedger.event

/--
info: def leanSphincs.QuantumGame.Stopped.CostLedger.total : leanSphincs.QuantumGame.Stopped.CostLedger → ENNReal :=
fun l => (l.event ^ 2⁻¹ + l.hidden + l.reads + l.scan + l.comparisons + l.bad ^ 2⁻¹) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.CostLedger.total

/--
info: def leanSphincs.QuantumGame.Curves.Qrpm.freshCoeff : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.automated => 34
  | leanSphincs.Spec.Profile.standard => 25
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrpm.freshCoeff

/--
info: def leanSphincs.QuantumGame.Curves.Qrpm.budget : leanSphincs.Spec.Profile →
  ℕ → leanSphincs.QuantumGame.Stopped.CostLedger :=
fun p q =>
  { selection := (2 ^ 56)⁻¹, jump := (2 ^ 96)⁻¹, recorded := (2 ^ 64)⁻¹, program := (2 ^ 180)⁻¹,
    fresh := ↑(leanSphincs.QuantumGame.Curves.Qrpm.freshCoeff p) * ↑q / 2 ^ 80, verifier := (2 ^ 50)⁻¹,
    linear := (2 ^ 120)⁻¹, errors := (2 ^ 60)⁻¹, hidden := 53 * ↑q / 2 ^ 80, reads := (2 ^ 40)⁻¹,
    scan :=
      leanSphincs.QuantumGame.Stopped.Grades.priorBudget p.limit (108 * q + 2 ^ 53)
        (leanSphincs.QuantumGame.Stopped.limit p),
    comparisons := (↑q + 2 ^ 60) / 2 ^ 124, bad := (2 ^ 46)⁻¹ }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrpm.budget

/--
info: def leanSphincs.QuantumGame.Curves.Qrpm.lossBound : ℕ → ENNReal :=
fun q => (8 * ↑q + 2 ^ 34) / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrpm.lossBound

/--
info: def leanSphincs.QuantumGame.Curves.Qrpm.raw : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p q =>
  ((leanSphincs.QuantumGame.Curves.Qrpm.budget p q).total ^ 2⁻¹ + leanSphincs.QuantumGame.Curves.Qrpm.lossBound q) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrpm.raw

/--
info: def leanSphincs.QuantumGame.Curves.Qrpm.curve : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p q => if q ≤ 2 ^ 65 then leanSphincs.QuantumGame.Curves.Qrpm.raw p q else 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrpm.curve

/--
info: def leanSphincs.QuantumGame.Curves.Qrom.budget : leanSphincs.Spec.Profile →
  ℕ → leanSphincs.QuantumGame.Stopped.CostLedger :=
fun p q =>
  { selection := (2 ^ 58)⁻¹, jump := 0, recorded := (2 ^ 70)⁻¹, program := 0, fresh := 4 * ↑q / 2 ^ 80,
    verifier := (2 ^ 52)⁻¹, linear := (2 ^ 120)⁻¹, errors := (2 ^ 70)⁻¹, hidden := 3 * ↑q / 2 ^ 80, reads := (2 ^ 42)⁻¹,
    scan :=
      leanSphincs.QuantumGame.Stopped.Grades.priorBudget p.limit (q + 2 ^ 46) (leanSphincs.QuantumGame.Stopped.limit p),
    comparisons := (↑q + 2 ^ 60) / 2 ^ 124, bad := (2 ^ 70)⁻¹ }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrom.budget

/--
info: def leanSphincs.QuantumGame.Curves.Qrom.lossBound : ℕ → ENNReal :=
fun q => 4 * ↑q / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrom.lossBound

/--
info: def leanSphincs.QuantumGame.Curves.Qrom.raw : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p q =>
  ((leanSphincs.QuantumGame.Curves.Qrom.budget p q).total ^ 2⁻¹ + leanSphincs.QuantumGame.Curves.Qrom.lossBound q) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrom.raw

/--
info: def leanSphincs.QuantumGame.Curves.Qrom.curve : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p q => if q ≤ 2 ^ 65 then leanSphincs.QuantumGame.Curves.Qrom.raw p q else 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrom.curve

/-! Parallel-depth curves (`Proof/Quantum/Bounds/Parallel.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.freshRate : leanSphincs.Spec.Profile → ENNReal :=
fun p => (6 * ((2 ^ 160)⁻¹ + leanSphincs.QuantumGame.Curves.priceBound p)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.freshRate

/--
info: def leanSphincs.QuantumGame.Parallel.reads : leanSphincs.Spec.Profile → ℕ :=
fun p => p.limit * (leanSphincs.QuantumGame.Stopped.limit p + 3 * 2 ^ 19) + 920
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.reads

/--
info: def leanSphincs.QuantumGame.Parallel.keys : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 2 ^ 20 + 2 ^ 15 + 2 ^ 10
  | leanSphincs.Spec.Profile.automated => 2 ^ 30 + 2 ^ 25 + 2 ^ 20
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.keys

/--
info: def leanSphincs.QuantumGame.Parallel.commitment : leanSphincs.Spec.Profile → ENNReal :=
fun p =>
  leanSphincs.QuantumGame.StaticWave.Wots.qromWotsLoss p +
    ↑(leanSphincs.QuantumGame.Parallel.keys p) * ((2 ^ 19) ^ 2 * (2 ^ 160)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.commitment

/--
info: def leanSphincs.QuantumGame.Parallel.truncation : leanSphincs.Spec.Profile → ENNReal :=
fun p => leanSphincs.QuantumGame.StaticWave.Wots.qromWotsLoss p + leanSphincs.QuantumGame.StaticWave.windowLoss p
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.truncation

/--
info: def leanSphincs.QuantumGame.Parallel.scan : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q => (↑(P * q) * ↑(leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 160) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.scan

/--
info: def leanSphincs.QuantumGame.Parallel.alpha : leanSphincs.Spec.Profile → ENNReal :=
fun p => leanSphincs.QuantumGame.Parallel.freshRate p + 2 / 2 ^ 80 + 4 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.alpha

/--
info: def leanSphincs.QuantumGame.Parallel.floorAmp : leanSphincs.Spec.Profile → ENNReal :=
fun p =>
  4096 * leanSphincs.QuantumGame.Parallel.freshRate p + (2 ^ 44)⁻¹ +
      (↑(leanSphincs.QuantumGame.Parallel.reads p) / 2 ^ 160) ^ 2⁻¹ +
    (leanSphincs.QuantumGame.Parallel.commitment p + leanSphincs.QuantumGame.Parallel.truncation p) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.floorAmp

/--
info: def leanSphincs.QuantumGame.Parallel.raw : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q =>
  (↑q * (↑P ^ 2⁻¹ * leanSphincs.QuantumGame.Parallel.alpha p) + leanSphincs.QuantumGame.Parallel.scan p P q +
      leanSphincs.QuantumGame.Parallel.floorAmp p) ^
    2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.raw

/--
info: def leanSphincs.QuantumGame.Parallel.curve : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q => min 1 (leanSphincs.QuantumGame.Parallel.raw p P q)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.curve

/--
info: inductive leanSphincs.QuantumGame.Parallel.Qrpm.Mode : Type
number of parameters: 0
constructors:
leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct : leanSphincs.QuantumGame.Parallel.Qrpm.Mode
leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent : leanSphincs.QuantumGame.Parallel.Qrpm.Mode
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.Mode

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.slots : leanSphincs.QuantumGame.Parallel.Qrpm.Mode → ℕ → ℕ :=
fun x x_1 =>
  match x, x_1 with
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct, P => P
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent, P => 2 * P
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.slots

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.coeff : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 30
  | leanSphincs.Spec.Profile.automated => 36
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.coeff

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.floorExp : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 28
  | leanSphincs.Spec.Profile.automated => 28
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.floorExp

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.raw : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q =>
  (↑q * (↑P * ↑(leanSphincs.QuantumGame.Parallel.Qrpm.coeff p) ^ 2 / 2 ^ 160) ^ 2⁻¹ +
        (↑(P * q * leanSphincs.QuantumGame.Stopped.limit p * 24 ^ 2) / 2 ^ 160) ^ 2⁻¹ +
      (2 ^ leanSphincs.QuantumGame.Parallel.Qrpm.floorExp p)⁻¹) ^
    2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.raw

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.curve : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q => min 1 (leanSphincs.QuantumGame.Parallel.Qrpm.raw p P q)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.curve

/-! Widths, depths and dyadic bounds (`Proof/Quantum/Bounds/Grid.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.depth : Fin 6 → ℕ :=
fun i => 2 ^ ![20, 30, 40, 50, 60, 64] i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.depth

/--
info: def leanSphincs.QuantumGame.Parallel.width : Fin 7 → ℕ :=
fun j => 2 ^ (10 * ↑j)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.width

/--
info: def leanSphincs.QuantumGame.Parallel.Certificate.dyad : ℕ → ℕ → ENNReal :=
fun n e => ↑n / 2 ^ e
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Certificate.dyad

/-! Parallel-depth QROM tables (`Proof/Quantum/Bounds/QromTables.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.lastWidth : leanSphincs.Spec.Profile → Fin 6 → ℕ :=
fun x =>
  match (motive := leanSphincs.Spec.Profile → Fin 6 → ℕ) x with
  | leanSphincs.Spec.Profile.standard =>
    ![18943234588306882827259680295154411, 25821152313115710202325545550, 24928684079549277789357, 23782983328917544, 22681492770, 88599606]
  | leanSphincs.Spec.Profile.automated =>
    ![18929525504284501941084308654271045, 18058368243043639736985298870, 17221973870681635632715, 16424159280783646, 15663299027, 61184761]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.lastWidth

/--
info: def leanSphincs.QuantumGame.Parallel.work : leanSphincs.Spec.Profile → Fin 6 → ℕ :=
fun p i => leanSphincs.QuantumGame.Parallel.lastWidth p i * leanSphincs.QuantumGame.Parallel.depth i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.work

/--
info: def leanSphincs.QuantumGame.Parallel.entries : leanSphincs.Spec.Profile → Fin 6 → Fin 7 → ℕ × ℕ :=
fun x =>
  match (motive := leanSphincs.Spec.Profile → Fin 6 → Fin 7 → ℕ × ℕ) x with
  | leanSphincs.Spec.Profile.standard =>
    ![![(521, 97), (524, 97), (621, 97), (1009, 94), (574, 84), (562, 74), (562, 64)],
      ![(604, 97), (778, 94), (806, 85), (787, 75), (786, 65), (786, 55), (786, 45)],
      ![(796, 85), (777, 75), (776, 65), (776, 55), (776, 45), (776, 35), (776, 25)],
      ![(776, 65), (776, 55), (776, 45), (776, 35), (776, 25), (776, 15), (1, 0)],
      ![(776, 45), (776, 35), (776, 25), (776, 15), (1, 0), (1, 0), (1, 0)],
      ![(776, 37), (776, 27), (776, 17), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.automated =>
    ![![(806, 97), (809, 97), (929, 97), (570, 93), (577, 84), (563, 74), (562, 64)],
      ![(929, 97), (569, 93), (577, 84), (563, 74), (562, 64), (562, 54), (562, 44)],
      ![(577, 84), (563, 74), (562, 64), (562, 54), (562, 44), (562, 34), (562, 24)],
      ![(562, 64), (562, 54), (562, 44), (562, 34), (562, 24), (562, 14), (1, 0)],
      ![(562, 44), (562, 34), (562, 24), (562, 14), (1, 0), (1, 0), (1, 0)],
      ![(562, 36), (562, 26), (562, 16), (1, 0), (1, 0), (1, 0), (1, 0)]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.entries

/--
info: def leanSphincs.QuantumGame.Parallel.upper : leanSphincs.Spec.Profile → Fin 6 → Fin 7 → ENNReal :=
fun p i j =>
  leanSphincs.QuantumGame.Parallel.Certificate.dyad (leanSphincs.QuantumGame.Parallel.entries p i j).1
    (leanSphincs.QuantumGame.Parallel.entries p i j).2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.upper

/-! Parallel-depth QRPM tables (`Proof/Quantum/Bounds/QrpmTables.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.lastWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![227919749962143889934972604255223, 670315598847966149006705695, 670577262004974176812, 640480666403118, 610838854, 2386092]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![113959874981071944967486302127611, 335157799423983074503352847, 335288631002487088406, 320240333201559, 305419427, 1193046]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![512152355290407222425051942346896, 489042827010421564980907792, 466405968228910210517, 444799940835595, 424194295, 1657008]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![256076177645203611212525971173448, 244521413505210782490453896, 233202984114455105258, 222399970417797, 212097147, 828504]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.lastWidth

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.work : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → ℕ :=
fun p m i => leanSphincs.QuantumGame.Parallel.Qrpm.lastWidth p m i * leanSphincs.QuantumGame.Parallel.depth i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.work

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.entries : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → Fin 7 → ℕ × ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → Fin 7 → ℕ × ℕ) x,
    x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![(513, 65), (513, 65), (513, 65), (513, 65), (526, 65), (518, 64), (842, 58)],
      ![(513, 65), (513, 65), (520, 65), (788, 65), (604, 59), (954, 50), (946, 40)],
      ![(520, 65), (781, 65), (579, 59), (909, 50), (902, 40), (902, 30), (902, 20)],
      ![(579, 59), (908, 50), (901, 40), (901, 30), (901, 20), (901, 10), (1, 0)],
      ![(901, 40), (901, 30), (901, 20), (901, 10), (1, 0), (1, 0), (1, 0)],
      ![(901, 32), (901, 22), (901, 12), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![(513, 65), (513, 65), (513, 65), (513, 65), (532, 65), (653, 64), (808, 57)],
      ![(513, 65), (513, 65), (523, 65), (919, 65), (564, 58), (952, 49), (946, 39)],
      ![(523, 65), (909, 65), (540, 58), (907, 49), (902, 39), (902, 29), (902, 19)],
      ![(539, 58), (906, 49), (901, 39), (901, 29), (901, 19), (1, 0), (1, 0)],
      ![(901, 39), (901, 29), (901, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(901, 31), (901, 21), (901, 11), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![(513, 65), (513, 65), (513, 65), (513, 65), (522, 65), (841, 65), (801, 59)],
      ![(513, 65), (513, 65), (522, 65), (841, 65), (801, 59), (653, 49), (649, 39)],
      ![(522, 65), (841, 65), (801, 59), (653, 49), (649, 39), (649, 29), (649, 19)],
      ![(801, 59), (653, 49), (649, 39), (649, 29), (649, 19), (1, 0), (1, 0)],
      ![(649, 39), (649, 29), (649, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(649, 31), (649, 21), (649, 11), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![(513, 65), (513, 65), (513, 65), (513, 65), (525, 65), (1001, 65), (755, 58)],
      ![(513, 65), (513, 65), (525, 65), (1001, 65), (754, 58), (652, 48), (649, 38)],
      ![(525, 65), (1001, 65), (754, 58), (652, 48), (649, 38), (649, 28), (649, 18)],
      ![(754, 58), (652, 48), (649, 38), (649, 28), (649, 18), (1, 0), (1, 0)],
      ![(649, 38), (649, 28), (649, 18), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(649, 30), (649, 20), (649, 10), (1, 0), (1, 0), (1, 0), (1, 0)]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.entries

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.upper : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → Fin 7 → ENNReal :=
fun p m i j =>
  leanSphincs.QuantumGame.Parallel.Certificate.dyad (leanSphincs.QuantumGame.Parallel.Qrpm.entries p m i j).1
    (leanSphincs.QuantumGame.Parallel.Qrpm.entries p m i j).2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.upper

/-! ## Fixed-function evaluation bridges

The generic algorithms used by the reductions (`Proof/Spec/Twin.lean`, `Proof/Spec/LiftSpec.lean`). -/

/--
info: def leanSphincs.bytesLE : (byteCount : ℕ) → BitVec (8 * byteCount) → List UInt8 :=
fun byteCount value => List.ofFn fun index => { toBitVec := BitVec.extractLsb' (8 * ↑index) 8 value }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.bytesLE

/--
info: structure leanSphincs.Spec.Hashes (m : Type → Type) : Type
number of parameters: 1
fields:
  leanSphincs.Spec.Hashes.keccak256 : leanSphincs.Spec.Bytes → m leanSphincs.Spec.Bytes
  leanSphincs.Spec.Hashes.shake256 : leanSphincs.Spec.Bytes → ℕ → m leanSphincs.Spec.Bytes
constructor:
  leanSphincs.Spec.Hashes.mk {m : Type → Type} (keccak256 : leanSphincs.Spec.Bytes → m leanSphincs.Spec.Bytes)
    (shake256 : leanSphincs.Spec.Bytes → ℕ → m leanSphincs.Spec.Bytes) : leanSphincs.Spec.Hashes m
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.Hashes

/--
info: def leanSphincs.Spec.hashesOf : Equiv.Perm leanSphincs.Model.KeccakState → leanSphincs.Spec.Hashes Id :=
fun σ =>
  {
    keccak256 := fun data =>
      leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256With (fun x => pure (σ x)) data).run,
    shake256 := fun data length => (leanSphincs.Keccak.shake256With (fun x => pure (σ x)) data length).run.toList }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.hashesOf

/--
info: def leanSphincs.Spec.Profile.limit : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 130687
  | leanSphincs.Spec.Profile.automated => 33981680
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.Profile.limit

/-- The generic verifier at the scheme hashes agrees with `Spec.verify`. -/
example (pk m sig : leanSphincs.Spec.Bytes) :
    leanSphincs.Spec.Gen.verify ⟨leanSphincs.Spec.keccak256, leanSphincs.Spec.shake256⟩ pk m sig =
      leanSphincs.Spec.verify pk m sig := rfl

/--
info: leanSphincs.Spec.simulateQ_keygen : ∀ (σ : Equiv.Perm leanSphincs.Model.KeccakState) (S : leanSphincs.Spec.Bytes)
  (b : ℕ),
  simulateQ (leanSphincs.Model.permutationImpl σ) (leanSphincs.Spec.keygen S b) =
    pure (leanSphincs.Spec.Gen.keygen (leanSphincs.Spec.hashesOf σ) S b).run
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Spec.simulateQ_keygen

/--
info: leanSphincs.Spec.simulateQ_sign : ∀ (σ : Equiv.Perm leanSphincs.Model.KeccakState) (sk : leanSphincs.Spec.SecretKey)
  (m : leanSphincs.Spec.Bytes),
  simulateQ (leanSphincs.Model.permutationImpl σ) (leanSphincs.Spec.sign sk m) =
    pure (leanSphincs.Spec.Gen.sign (leanSphincs.Spec.hashesOf σ) sk m).run
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Spec.simulateQ_sign

/--
info: leanSphincs.Spec.simulateQ_verify : ∀ (σ : Equiv.Perm leanSphincs.Model.KeccakState)
  (pk m sig : leanSphincs.Spec.Bytes),
  simulateQ (leanSphincs.Model.permutationImpl σ) (leanSphincs.Spec.verify pk m sig) =
    pure (leanSphincs.Spec.Gen.verify (leanSphincs.Spec.hashesOf σ) pk m sig).run
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Spec.simulateQ_verify

/--
info: def leanSphincs.QuantumGame.honest : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Seed → leanSphincs.Spec.Hashes Id → leanSphincs.QuantumGame.Honest :=
fun p s H =>
  have k := (leanSphincs.Spec.Gen.keygen H (Vector.toList s) p.b).run;
  { pk := k.1, sign := fun m => (leanSphincs.Spec.Gen.sign H k.2 (Vector.toList m)).run,
    verify := fun f => (leanSphincs.Spec.Gen.verify H k.1 (Vector.toList f.1) f.2).run }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.honest

/--
info: def leanSphincs.QuantumGame.romHashes : {D : Type} →
  (leanSphincs.Spec.Bytes → D) →
    (D → Quantum.Qrom.DigestResponse) → (D → Quantum.Qrom.ExpansionResponse) → leanSphincs.Spec.Hashes Id :=
fun {D} enc H X =>
  { keccak256 := fun m => leanSphincs.bytesLE 32 ((leanSphincs.QuantumBridge.bitsEquiv 256).symm (H (enc m))),
    shake256 := fun m l =>
      List.take l (leanSphincs.bytesLE 20480 ((leanSphincs.QuantumBridge.bitsEquiv (8 * 20480)).symm (X (enc m)))) }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romHashes

/--
info: def leanSphincs.QuantumGame.rpmHonest : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Seed → Equiv.Perm leanSphincs.Model.KeccakState → leanSphincs.QuantumGame.Honest :=
fun p s σ => leanSphincs.QuantumGame.honest p s (leanSphincs.Spec.hashesOf σ)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmHonest

/--
info: @[reducible] def leanSphincs.QuantumGame.Qrom.Ports : Bool → Quantum.QReg :=
leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Qrom.Ports

/--
info: @[reducible] def leanSphincs.QuantumGame.Qrpm.Ports : Bool → Quantum.QReg :=
leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Qrpm.Ports

/-! ## The parameters of the two keys -/

example : @leanSphincs.Params.signatureLimit leanSphincs.standardUsersKey = 130687 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.standardUsersKey = 30 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.standardUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.standardUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.standardUsersKey = 20 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.standardUsersKey = 17 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.standardUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.standardUsersKey = 20 := rfl
example : @leanSphincs.Params.numChains leanSphincs.standardUsersKey = 40 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.standardUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.standardUsersKey = 375 := rfl

example : @leanSphincs.Params.signatureLimit leanSphincs.automatedUsersKey = 33981680 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.automatedUsersKey = 30 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.automatedUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.automatedUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.automatedUsersKey = 30 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.automatedUsersKey = 17 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.automatedUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.automatedUsersKey = 20 := rfl
example : @leanSphincs.Params.numChains leanSphincs.automatedUsersKey = 40 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.automatedUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.automatedUsersKey = 375 := rfl

example : leanSphincs.messageBits = 320 := rfl

/-! ## Signature size, verification and key generation at the two keys

Bytes of a signature, permutations of an accepted verification, and permutations and hash calls of key
generation (`Proof/Configurations.lean`). -/

example (signature : @leanSphincs.Signature leanSphincs.standardUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.standardUsersKey signature).length = 6772 :=
  @leanSphincs.Configurations.size_h30 leanSphincs.standardUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.standardUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.standardUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.standardUsersKey f pk message signature = 920 :=
  @leanSphincs.Configurations.keccak256_h30 leanSphincs.standardUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.standardUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey)) _ _ _ seed) = 628748 :=
  @leanSphincs.Configurations.keygen_h30_b20 leanSphincs.standardUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.standardUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 617483 :=
  @leanSphincs.Configurations.keygenCalls_h30_b20 leanSphincs.standardUsersKey T rfl rfl rfl rfl f seed

example (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.automatedUsersKey signature).length = 6772 :=
  @leanSphincs.Configurations.size_h30 leanSphincs.automatedUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.automatedUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.automatedUsersKey f pk message signature = 920 :=
  @leanSphincs.Configurations.keccak256_h30 leanSphincs.automatedUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.automatedUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey)) _ _ _ seed) = 643825664 :=
  @leanSphincs.Configurations.keygen_h30_b30 leanSphincs.automatedUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.automatedUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 632291328 :=
  @leanSphincs.Configurations.keygenCalls_h30_b30 leanSphincs.automatedUsersKey T rfl rfl rfl rfl f seed

/-! ## Multi-user QROM security -/

/--
info: @leanSphincs.qromMultiSharedStandard : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.standard n P q 130687 130687
            ((73 * ↑P * ↑q ^ 2 + 3 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 60) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 114 →
              leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.standard n P q 130687 130687 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiSharedStandard

/--
info: @leanSphincs.qromMultiPerUserStandard : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.standard n P q (n * 130687) 130687
            ((10667779 * ↑P * ↑q ^ 2 + 3 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 60) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 97 →
              leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.standard n P q (n * 130687) 130687
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiPerUserStandard

/--
info: @leanSphincs.qromMultiSharedAutomated : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.automated n P q 33981680 33981680
            ((106 * ↑P * ↑q ^ 2 + 3 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 50) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 113 →
              leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.automated n P q 33981680 33981680
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiSharedAutomated

/--
info: @leanSphincs.qromMultiPerUserAutomated : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.automated n P q (n * 33981680) 33981680
            ((958766 * ↑P * ↑q ^ 2 + 3 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 50) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 100 →
              leanSphincs.QuantumGame.Multi.QromSecure leanSphincs.Spec.Profile.automated n P q (n * 33981680) 33981680
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiPerUserAutomated

/--
info: @leanSphincs.multiSecure_one : ∀ {I Ω : Type} {R : I → Quantum.QReg} (P : ℕ)
  (μ : leanSphincs.QuantumGame.Distribution Ω)
  (O : Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R)))
  (h : Ω → leanSphincs.QuantumGame.Honest) (B s : ℕ) (f : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 P R μ O (fun w x => h w) B s f ↔
    leanSphincs.QuantumGame.Parallel.Secure P R μ O h (min B s) f
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiSecure_one

/--
info: @leanSphincs.multiSecure_one_one : ∀ {I Ω : Type} {R : I → Quantum.QReg} (μ : leanSphincs.QuantumGame.Distribution Ω)
  (A : Ω → leanSphincs.QuantumGame.Action R) (h : Ω → leanSphincs.QuantumGame.Honest) (B s : ℕ) (f : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 1 R μ (leanSphincs.QuantumGame.Parallel.oracle 1 ∘ A) (fun w x => h w) B s f ↔
    leanSphincs.QuantumGame.Secure μ (leanSphincs.QuantumGame.unitaryOracle ∘ A) h (min B s) f
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiSecure_one_one

/-! ## Multi-user budget and transcript -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.World : ℕ → Type → Type :=
fun n Ω => Ω × (Fin n → leanSphincs.QuantumGame.Seed)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.World

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Honest : ℕ → Type :=
fun n => Fin n → leanSphincs.QuantumGame.Honest
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Honest

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Forgery : ℕ → Type :=
fun n => Fin n × leanSphincs.QuantumGame.Forgery
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Forgery

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Log : ℕ → Type :=
fun n => List (Fin n × leanSphincs.QuantumGame.Req × leanSphincs.QuantumGame.Resp)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Log

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Output : ℕ → Type :=
fun n => leanSphincs.QuantumGame.Multi.Forgery n × leanSphincs.QuantumGame.Multi.Log n
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Output

/--
info: inductive leanSphincs.QuantumGame.Multi.TaggedPort : ℕ → Type → Type
number of parameters: 2
constructors:
leanSphincs.QuantumGame.Multi.TaggedPort.direct : {n : ℕ} →
  {J : Type} → J → leanSphincs.QuantumGame.Multi.TaggedPort n J
leanSphincs.QuantumGame.Multi.TaggedPort.sign : {n : ℕ} →
  {J : Type} → Fin n → leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Multi.TaggedPort n J
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.TaggedPort

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Port : ℕ → ℕ → Type → Type :=
fun n P I => leanSphincs.QuantumGame.Multi.TaggedPort n (Fin P → I)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Port

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.taggedSpec : {J : Type} →
  ℕ → (J → Quantum.QReg) → Quantum.QuantumOracleSpec :=
fun {J} n T =>
  { Port := leanSphincs.QuantumGame.Multi.TaggedPort n J,
    In := fun x =>
      match x with
      | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => T b
      | leanSphincs.QuantumGame.Multi.TaggedPort.sign u m => leanSphincs.QuantumGame.U,
    Out := fun x =>
      match x with
      | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => T b
      | leanSphincs.QuantumGame.Multi.TaggedPort.sign u m => leanSphincs.QuantumGame.U,
    Result := fun x =>
      match x with
      | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => Unit
      | leanSphincs.QuantumGame.Multi.TaggedPort.sign u m => leanSphincs.QuantumGame.Resp }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.taggedSpec

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.spec : {I : Type} →
  ℕ → ℕ → (I → Quantum.QReg) → Quantum.QuantumOracleSpec :=
fun {I} n P R => leanSphincs.QuantumGame.Multi.taggedSpec n (leanSphincs.QuantumGame.Parallel.reg P R)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.spec

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.TaggedAdversary : {J : Type} → ℕ → (J → Quantum.QReg) → Type 1 :=
fun {J} n T =>
  (Fin n → leanSphincs.QuantumGame.PK) →
    Quantum.QComp (leanSphincs.QuantumGame.Multi.taggedSpec n T) leanSphincs.QuantumGame.U leanSphincs.QuantumGame.U
      (leanSphincs.QuantumGame.Multi.Forgery n)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.TaggedAdversary

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Adversary : {I : Type} → ℕ → ℕ → (I → Quantum.QReg) → Type 1 :=
fun {I} n P R => leanSphincs.QuantumGame.Multi.TaggedAdversary n (leanSphincs.QuantumGame.Parallel.reg P R)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Adversary

/--
info: def leanSphincs.QuantumGame.Multi.direct : {J : Type} → {n : ℕ} → leanSphincs.QuantumGame.Multi.TaggedPort n J → ℕ :=
fun {J} {n} x =>
  match x with
  | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => 1
  | leanSphincs.QuantumGame.Multi.TaggedPort.sign u m => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.direct

/--
info: def leanSphincs.QuantumGame.Multi.signing : {J : Type} → {n : ℕ} → leanSphincs.QuantumGame.Multi.TaggedPort n J → ℕ :=
fun {J} {n} x =>
  match x with
  | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => 0
  | leanSphincs.QuantumGame.Multi.TaggedPort.sign u m => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.signing

/--
info: def leanSphincs.QuantumGame.Multi.atUser : {J : Type} →
  {n : ℕ} → Fin n → leanSphincs.QuantumGame.Multi.TaggedPort n J → ℕ :=
fun {J} {n} u x =>
  match x with
  | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => 0
  | leanSphincs.QuantumGame.Multi.TaggedPort.sign v m => if v = u then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.atUser

/--
info: def leanSphincs.QuantumGame.Multi.charge.{u_1} : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      (leanSphincs.QuantumGame.Multi.TaggedPort n J → ℕ) →
        (A : Quantum.QReg) →
          Quantum.QuantumComp.Cmd Quantum.LocalSig.instruments (leanSphincs.QuantumGame.Multi.taggedSpec n T) A → ℕ :=
fun {J} {n} {T} cost A x =>
  match x with
  | Quantum.QuantumComp.Cmd.prim o => 0
  | Quantum.QuantumComp.Cmd.query i E ℓ => cost i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.charge

/--
info: def leanSphincs.QuantumGame.Multi.Bounded : {I : Type} →
  {n P : ℕ} → {R : I → Quantum.QReg} → leanSphincs.QuantumGame.Multi.Adversary n P R → ℕ → ℕ → ℕ → Prop :=
fun {I} {n P} {R} a q B s =>
  ∀ (pk : Fin n → leanSphincs.QuantumGame.PK),
    IPFunctor.IFreeM.IsChargeBound (a pk) (leanSphincs.QuantumGame.Multi.charge leanSphincs.QuantumGame.Multi.direct)
        q ∧
      IPFunctor.IFreeM.IsChargeBound (a pk) (leanSphincs.QuantumGame.Multi.charge leanSphincs.QuantumGame.Multi.signing)
          B ∧
        ∀ (u : Fin n),
          IPFunctor.IFreeM.IsChargeBound (a pk)
            (leanSphincs.QuantumGame.Multi.charge (leanSphincs.QuantumGame.Multi.atUser u)) s
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Bounded

/--
info: def leanSphincs.QuantumGame.Multi.logAfter.{u_1} : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      {A : Quantum.QReg} →
        (c : Quantum.QuantumComp.Cmd Quantum.LocalSig.instruments (leanSphincs.QuantumGame.Multi.taggedSpec n T) A) →
          c.Resp → leanSphincs.QuantumGame.Multi.Log n → leanSphincs.QuantumGame.Multi.Log n :=
fun {J} {n} {T} {A} x x_1 x_2 =>
  match x, x_1, x_2 with
  | Quantum.QuantumComp.Cmd.query (leanSphincs.QuantumGame.Multi.TaggedPort.sign u m) E ℓ, b, log =>
    log ++ [(u, m, b.down)]
  | x, x_3, log => log
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.logAfter

/--
info: def leanSphincs.QuantumGame.Multi.logSigns.{u_1} : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      {X Y : Quantum.QReg → Type} →
        ((u : Quantum.QReg) → X u → leanSphincs.QuantumGame.Multi.Log n → Y u) →
          {A : Quantum.QReg} →
            IPFunctor.IFreeM
                (Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments
                  (leanSphincs.QuantumGame.Multi.taggedSpec n T))
                X A →
              leanSphincs.QuantumGame.Multi.Log n →
                IPFunctor.IFreeM
                  (Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments
                    (leanSphincs.QuantumGame.Multi.taggedSpec n T))
                  Y A :=
fun {J} {n} {T} {X Y} leaf x x_1 x_2 =>
  IPFunctor.IFreeM.brecOn (motive := fun x x_3 =>
    leanSphincs.QuantumGame.Multi.Log n →
      IPFunctor.IFreeM
        (Quantum.QuantumComp.toIPFunctor Quantum.LocalSig.instruments (leanSphincs.QuantumGame.Multi.taggedSpec n T)) Y
        x)
    x_1 (leanSphincs.QuantumGame.Multi.logSigns._f leaf) x_2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.logSigns

/--
info: def leanSphincs.QuantumGame.Multi.logged : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      {A B : Quantum.QReg} →
        {α : Type} →
          Quantum.QComp (leanSphincs.QuantumGame.Multi.taggedSpec n T) A B α →
            Quantum.QComp (leanSphincs.QuantumGame.Multi.taggedSpec n T) A B
              (α × leanSphincs.QuantumGame.Multi.Log n) :=
fun {J} {n} {T} {A B} {α} x => leanSphincs.QuantumGame.Multi.logSigns (fun x l log => ⟨⋯, (l.snd, log)⟩) x []
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.logged

/--
info: def leanSphincs.QuantumGame.Multi.wins : {n : ℕ} →
  leanSphincs.QuantumGame.Multi.Honest n → leanSphincs.QuantumGame.Multi.Output n → Prop :=
fun {n} h o => (h o.1.1).verify o.1.2 = true ∧ (o.1.1, o.1.2.1, some o.1.2.2) ∉ o.2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.wins

/--
info: def leanSphincs.QuantumGame.Multi.runtimeOf : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec T) →
        (Fin n → leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp) →
          Quantum.QuantumRuntime (leanSphincs.QuantumGame.Multi.taggedSpec n T) :=
fun {J} {n} {T} O sign =>
  { D := O.D, init := O.init,
    step := fun x =>
      match x with
      | leanSphincs.QuantumGame.Multi.TaggedPort.direct b => O.step b
      | leanSphincs.QuantumGame.Multi.TaggedPort.sign u m => (Quantum.SubInstrument.pure (sign u m)).frame O.D.carrier }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.runtimeOf

/--
info: def leanSphincs.QuantumGame.Multi.lawOf : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec T) →
        leanSphincs.QuantumGame.Multi.Honest n →
          leanSphincs.QuantumGame.Multi.TaggedAdversary n T →
            MeasureTheory.Measure (leanSphincs.QuantumGame.Multi.Output n) :=
fun {J} {n} {T} O h a =>
  (leanSphincs.QuantumGame.Multi.runtimeOf O fun u => (h u).sign).evalDist₂ Quantum.LocalSig.Interp.instruments
    (leanSphincs.QuantumGame.Multi.logged (a fun u => (h u).pk)) (Quantum.SubState.basis ())
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.lawOf

/--
info: def leanSphincs.QuantumGame.Multi.winOf : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec T) →
        leanSphincs.QuantumGame.Multi.Honest n → leanSphincs.QuantumGame.Multi.TaggedAdversary n T → ENNReal :=
fun {J} {n} {T} O h a => (leanSphincs.QuantumGame.Multi.lawOf O h a) {o | leanSphincs.QuantumGame.Multi.wins h o}
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.winOf

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.GameResult : ℕ → Type :=
fun n => leanSphincs.QuantumGame.Multi.Output n × ℕ × ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.GameResult

/--
info: def leanSphincs.QuantumGame.Multi.resultOutput : {n : ℕ} →
  leanSphincs.QuantumGame.Multi.GameResult n → leanSphincs.QuantumGame.Multi.Output n :=
fun {n} z => z.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.resultOutput

/--
info: def leanSphincs.QuantumGame.Multi.directCount : {n : ℕ} → leanSphincs.QuantumGame.Multi.GameResult n → ℕ :=
fun {n} z => z.2.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.directCount

/--
info: def leanSphincs.QuantumGame.Multi.signCount : {n : ℕ} → leanSphincs.QuantumGame.Multi.GameResult n → ℕ :=
fun {n} z => z.2.2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.signCount

/--
info: def leanSphincs.QuantumGame.Multi.userCount : {n : ℕ} → Fin n → leanSphincs.QuantumGame.Multi.GameResult n → ℕ :=
fun {n} u z => (List.filter (fun e => decide (e.1 = u)) z.1.2).length
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.userCount

/--
info: def leanSphincs.QuantumGame.Multi.counted : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      {A B : Quantum.QReg} →
        {α : Type} →
          Quantum.QComp (leanSphincs.QuantumGame.Multi.taggedSpec n T) A B α →
            Quantum.QComp (leanSphincs.QuantumGame.Multi.taggedSpec n T) A B (α × ℕ × ℕ) :=
fun {J} {n} {T} {A B} {α} x =>
  leanSphincs.QuantumGame.countBy (leanSphincs.QuantumGame.Multi.charge leanSphincs.QuantumGame.Multi.direct)
    (leanSphincs.QuantumGame.Multi.charge leanSphincs.QuantumGame.Multi.signing) x
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.counted

/--
info: def leanSphincs.QuantumGame.Multi.countLawOf : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec T) →
        leanSphincs.QuantumGame.Multi.Honest n →
          leanSphincs.QuantumGame.Multi.TaggedAdversary n T →
            MeasureTheory.Measure (leanSphincs.QuantumGame.Multi.GameResult n) :=
fun {J} {n} {T} O h a =>
  (leanSphincs.QuantumGame.Multi.runtimeOf O fun u => (h u).sign).evalDist₂ Quantum.LocalSig.Interp.instruments
    (leanSphincs.QuantumGame.Multi.counted (leanSphincs.QuantumGame.Multi.logged (a fun u => (h u).pk)))
    (Quantum.SubState.basis ())
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.countLawOf

/--
info: def leanSphincs.QuantumGame.Multi.winsWithin : {n : ℕ} →
  leanSphincs.QuantumGame.Multi.Honest n → ℕ → ℕ → ℕ → leanSphincs.QuantumGame.Multi.GameResult n → Prop :=
fun {n} h q B s z =>
  leanSphincs.QuantumGame.Multi.wins h (leanSphincs.QuantumGame.Multi.resultOutput z) ∧
    leanSphincs.QuantumGame.Multi.directCount z ≤ q ∧
      leanSphincs.QuantumGame.Multi.signCount z ≤ B ∧ ∀ (u : Fin n), leanSphincs.QuantumGame.Multi.userCount u z ≤ s
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.winsWithin

/--
info: def leanSphincs.QuantumGame.Multi.winWithin : {J : Type} →
  {n : ℕ} →
    {T : J → Quantum.QReg} →
      Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec T) →
        leanSphincs.QuantumGame.Multi.Honest n →
          ℕ → ℕ → ℕ → leanSphincs.QuantumGame.Multi.TaggedAdversary n T → ENNReal :=
fun {J} {n} {T} O h q B s a =>
  (leanSphincs.QuantumGame.Multi.countLawOf O h a) {z | leanSphincs.QuantumGame.Multi.winsWithin h q B s z}
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.winWithin

/--
info: def leanSphincs.QuantumGame.Multi.sampledWin : {I Ω : Type} →
  {n P : ℕ} →
    {R : I → Quantum.QReg} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Multi.Honest n) → leanSphincs.QuantumGame.Multi.Adversary n P R → ENNReal :=
fun {I Ω} {n P} {R} μ O h a => ∑' (w : Ω), ↑μ w * leanSphincs.QuantumGame.Multi.winOf (O w) (h w) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.sampledWin

/--
info: def leanSphincs.QuantumGame.Multi.sampledWinWithin : {I Ω : Type} →
  {n P : ℕ} →
    {R : I → Quantum.QReg} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Multi.Honest n) →
            ℕ → ℕ → ℕ → leanSphincs.QuantumGame.Multi.Adversary n P R → ENNReal :=
fun {I Ω} {n P} {R} μ O h q B s a => ∑' (w : Ω), ↑μ w * leanSphincs.QuantumGame.Multi.winWithin (O w) (h w) q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.sampledWinWithin

/--
info: def leanSphincs.QuantumGame.Multi.Secure : {I Ω : Type} →
  (n P : ℕ) →
    (R : I → Quantum.QReg) →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Multi.Honest n) → ℕ → ℕ → (ℕ → ENNReal) → Prop :=
fun {I Ω} n P R μ O h B s bound =>
  ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P R),
    leanSphincs.QuantumGame.Multi.sampledWinWithin μ O h q B s a ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Secure

/-! ## Shared random functions -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Tables : Type → Type :=
fun D => (D → Quantum.Qrom.DigestResponse) × (D → Quantum.Qrom.ExpansionResponse)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Tables

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.HashWorld : ℕ → Type → Type :=
fun n D => leanSphincs.QuantumGame.Multi.World n (leanSphincs.QuantumGame.Multi.Tables D)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.HashWorld

/--
info: def leanSphincs.QuantumGame.Multi.hashHonest : {n : ℕ} →
  {D : Type} →
    (leanSphincs.Spec.Bytes → D) →
      leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.HashWorld n D → leanSphincs.QuantumGame.Multi.Honest n :=
fun {n} {D} enc p w u => leanSphincs.QuantumGame.hashHonest enc p (w.1.1, w.1.2, w.2 u)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.hashHonest

/--
info: def leanSphincs.QuantumGame.Multi.hashes : {n : ℕ} →
  {D : Type} →
    [inst : Fintype D] →
      [inst_1 : DecidableEq D] →
        (P : ℕ) →
          leanSphincs.QuantumGame.Multi.HashWorld n D →
            Quantum.QuantumRuntime
              (leanSphincs.QuantumGame.directSpec
                (leanSphincs.QuantumGame.Parallel.reg P (leanSphincs.QuantumGame.romReg D))) :=
fun {n} {D} [Fintype D] [DecidableEq D] P w =>
  leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.romAct w.1.1 w.1.2)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.hashes

/--
info: def leanSphincs.QuantumGame.Multi.choiceHashes : {n : ℕ} →
  {D : Type} →
    [inst : Fintype D] →
      [inst_1 : DecidableEq D] →
        (P : ℕ) →
          leanSphincs.QuantumGame.Multi.HashWorld n D →
            Quantum.QuantumRuntime
              (leanSphincs.QuantumGame.directSpec
                (leanSphincs.QuantumGame.Parallel.reg P fun x => leanSphincs.QuantumGame.Choice.romChoiceReg D)) :=
fun {n} {D} [Fintype D] [DecidableEq D] P w =>
  leanSphincs.QuantumGame.Parallel.oracle P
    (leanSphincs.QuantumGame.Choice.choiceAct (leanSphincs.QuantumGame.Choice.romSplit D)
      (leanSphincs.QuantumGame.romAct w.1.1 w.1.2))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.choiceHashes

/--
info: def leanSphincs.QuantumGame.Multi.romAtWithin : {n P : ℕ} →
  {D : Type} →
    [inst : Fintype D] →
      [inst_1 : DecidableEq D] →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            ℕ → ℕ → ℕ → leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D) → ENNReal :=
fun {n P} {D} [Fintype D] [DecidableEq D] enc p q B s a =>
  leanSphincs.QuantumGame.Multi.sampledWinWithin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
    (leanSphincs.QuantumGame.Multi.hashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romAtWithin

/--
info: def leanSphincs.QuantumGame.Multi.romChoiceAtWithin : {n P : ℕ} →
  {D : Type} →
    [inst : Fintype D] →
      [inst_1 : DecidableEq D] →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            ℕ →
              ℕ →
                ℕ →
                  leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D) →
                    ENNReal :=
fun {n P} {D} [Fintype D] [DecidableEq D] enc p q B s a =>
  leanSphincs.QuantumGame.Multi.sampledWinWithin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
    (leanSphincs.QuantumGame.Multi.choiceHashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romChoiceAtWithin

/--
info: def leanSphincs.QuantumGame.Multi.QromSecure : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ℕ → ENNReal → Prop :=
fun p n P q B limit bound =>
  ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D] (enc : leanSphincs.Spec.Bytes → D),
    Set.InjOn enc {m | List.length m ≤ 842} →
      (∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
          leanSphincs.QuantumGame.Multi.romAtWithin enc p q B limit a ≤ bound) ∧
        ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
          leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q B limit a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.QromSecure

/-! ## Multi-user QROM proof regressions -/

/--
info: @leanSphincs.QuantumEstimates.multiRomAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile) (q B s : ℕ) {P : ℕ}
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P (leanSphincs.QuantumGame.romReg D)),
  leanSphincs.QuantumGame.Multi.romAtWithin enc p q B s a =
    leanSphincs.QuantumGame.Parallel.romAtWithin enc p q (min B s) (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomAt_one

/--
info: @leanSphincs.QuantumEstimates.multiRomChoiceAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile) (q B s : ℕ) {P : ℕ}
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
  leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q B s a =
    leanSphincs.QuantumGame.Parallel.romChoiceAtWithin enc p q (min B s) (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoiceAt_one

/--
info: @leanSphincs.QuantumEstimates.qromMultiUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.romReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.hashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) B p.limit
            (leanSphincs.QuantumGame.Multi.curve p n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromMultiUnforgeability

/--
info: @leanSphincs.QuantumEstimates.qromMultiUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.romReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.hashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.standard) B 130687
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.standard n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromMultiUnforgeabilityStandard

/--
info: @leanSphincs.QuantumEstimates.qromMultiUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D]
  [inst_1 : DecidableEq D] (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.romReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.hashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.automated) B 33981680
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.automated n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromMultiUnforgeabilityAutomated

/--
info: @leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.choiceHashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) B p.limit
            (leanSphincs.QuantumGame.Multi.curve p n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeability

/--
info: @leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D]
  [inst_1 : DecidableEq D] (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.choiceHashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.standard) B 130687
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.standard n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityStandard

/--
info: @leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D]
  [inst_1 : DecidableEq D] (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.choiceHashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.automated) B 33981680
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.automated n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qromMultiChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.QuantumEstimates.multiRomAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) {n P : ℕ},
      0 < n →
        ∀ (q B : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
          leanSphincs.QuantumGame.Multi.romAtWithin enc p q B p.limit a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomAt_le

/--
info: @leanSphincs.QuantumEstimates.multiRomAt_forecast : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) {n P : ℕ},
      0 < n →
        ∀ (q B : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
          leanSphincs.QuantumGame.Multi.romAtWithin enc p q B p.limit a ≤
            min 1 (leanSphincs.QuantumGame.Multi.rawAt p n B P q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomAt_forecast

/--
info: leanSphincs.QuantumEstimates.multiRomWin_le : ∀ (p : leanSphincs.Spec.Profile) {n P : ℕ},
  0 < n →
    ∀ (q B : ℕ)
      (a :
        leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)),
      leanSphincs.QuantumGame.Multi.romWinWithin p q B p.limit a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomWin_le

/--
info: @leanSphincs.QuantumEstimates.multiRom_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) {n P : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
            leanSphincs.QuantumGame.Multi.romAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              min 1
                (↑(leanSphincs.QuantumGame.Multi.c1 p l k * P * q ^ 2) / 2 ^ 160 +
                    ↑(3 * P * q * leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 160 +
                  (2 ^ leanSphincs.QuantumGame.Multi.floorBits p l k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRom_closed

/--
info: @leanSphincs.QuantumEstimates.multiRom_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i j : Fin 7) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          P ≤ leanSphincs.QuantumGame.Parallel.width j →
            q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
              ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
                leanSphincs.QuantumGame.Multi.romAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
                  leanSphincs.QuantumGame.Multi.upper p l k i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRom_grid

/--
info: @leanSphincs.QuantumEstimates.multiRom_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 7) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
            P * q ≤ leanSphincs.QuantumGame.Multi.work p l k i →
              ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
                leanSphincs.QuantumGame.Multi.romAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
                  2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRom_work_half

/--
info: @leanSphincs.QuantumEstimates.multiRom_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) {n P q : ℕ},
      0 < n →
        n ≤ 2 ^ 40 →
          q ≤ 2 ^ 40 →
            P * q ≤ leanSphincs.QuantumGame.Multi.depth40Work p l →
              ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)),
                leanSphincs.QuantumGame.Multi.romAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
                  2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRom_depth40_half

/--
info: @leanSphincs.QuantumEstimates.multiRomChoiceAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) {n P : ℕ},
      0 < n →
        ∀ (q B : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
          leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q B p.limit a ≤
            leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoiceAt_le

/--
info: @leanSphincs.QuantumEstimates.multiRomChoiceAt_forecast : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) {n P : ℕ},
      0 < n →
        ∀ (q B : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
          leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q B p.limit a ≤
            min 1 (leanSphincs.QuantumGame.Multi.rawAt p n B P q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoiceAt_forecast

/--
info: leanSphincs.QuantumEstimates.multiRomChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) {n P : ℕ},
  0 < n →
    ∀ (q B : ℕ)
      (a :
        leanSphincs.QuantumGame.Multi.Adversary n P
          (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address)),
      leanSphincs.QuantumGame.Multi.romChoiceWinWithin p q B p.limit a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoiceWin_le

/--
info: @leanSphincs.QuantumEstimates.multiRomChoice_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) {n P : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
            leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit
                a ≤
              min 1
                (↑(leanSphincs.QuantumGame.Multi.c1 p l k * P * q ^ 2) / 2 ^ 160 +
                    ↑(3 * P * q * leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 160 +
                  (2 ^ leanSphincs.QuantumGame.Multi.floorBits p l k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoice_closed

/--
info: @leanSphincs.QuantumEstimates.multiRomChoice_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i j : Fin 7) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          P ≤ leanSphincs.QuantumGame.Parallel.width j →
            q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
              ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
                leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l)
                    p.limit a ≤
                  leanSphincs.QuantumGame.Multi.upper p l k i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoice_grid

/--
info: @leanSphincs.QuantumEstimates.multiRomChoice_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 7) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
            P * q ≤ leanSphincs.QuantumGame.Multi.work p l k i →
              ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
                leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l)
                    p.limit a ≤
                  2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoice_work_half

/--
info: @leanSphincs.QuantumEstimates.multiRomChoice_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 842} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) {n P q : ℕ},
      0 < n →
        n ≤ 2 ^ 40 →
          q ≤ 2 ^ 40 →
            P * q ≤ leanSphincs.QuantumGame.Multi.depth40Work p l →
              ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
                leanSphincs.QuantumGame.Multi.romChoiceAtWithin enc p q (leanSphincs.QuantumGame.Multi.cap p n l)
                    p.limit a ≤
                  2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRomChoice_depth40_half

/--
info: leanSphincs.QuantumEstimates.multiWidth_boundary : ∀ (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 7),
  have n := leanSphincs.QuantumGame.Multi.users k;
  have B := leanSphincs.QuantumGame.Multi.cap p n l;
  have w := leanSphincs.QuantumGame.Multi.lastWidth p l k i;
  leanSphincs.QuantumGame.Multi.raw p n B w (leanSphincs.QuantumGame.Multi.tableDepth i) ≤ 2⁻¹ ∧
    2⁻¹ < leanSphincs.QuantumGame.Multi.raw p n B (w + 1) (leanSphincs.QuantumGame.Multi.tableDepth i)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiWidth_boundary

/--
info: @leanSphincs.QuantumGame.Multi.secure_widen : ∀ {Ω : Type} {R : Bool → Quantum.QReg} {C : Quantum.QReg} {n P : ℕ}
  (e : C.carrier ≃ (R false).carrier ⊕ (R true).carrier) (D : leanSphincs.QuantumGame.Choice.Dummies R)
  {μ : leanSphincs.QuantumGame.Distribution Ω} {A : Ω → leanSphincs.QuantumGame.Action R},
  (∀ (w : Ω), D.Fixed (A w)) →
    ∀ {h : Ω → leanSphincs.QuantumGame.Multi.Honest n} {B s : ℕ} {bound : ℕ → ENNReal},
      leanSphincs.QuantumGame.Multi.Secure n (2 * P) R μ
          (fun w => leanSphincs.QuantumGame.Parallel.oracle (2 * P) (A w)) h B s bound →
        leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceFam C) μ
          (fun w => leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.Choice.choiceAct e (A w))) h B s
          bound
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumGame.Multi.secure_widen

/-! ## Multi-user estimates and numerical tables -/

/--
info: def leanSphincs.QuantumGame.Multi.romAt : {n P : ℕ} →
  {D : Type} →
    [inst : Fintype D] →
      [inst_1 : DecidableEq D] →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D) → ENNReal :=
fun {n P} {D} [Fintype D] [DecidableEq D] enc p a =>
  leanSphincs.QuantumGame.Multi.sampledWin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
    (leanSphincs.QuantumGame.Multi.hashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romAt

/--
info: def leanSphincs.QuantumGame.Multi.romChoiceAt : {n P : ℕ} →
  {D : Type} →
    [inst : Fintype D] →
      [inst_1 : DecidableEq D] →
        (leanSphincs.Spec.Bytes → D) →
          leanSphincs.Spec.Profile →
            leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D) → ENNReal :=
fun {n P} {D} [Fintype D] [DecidableEq D] enc p a =>
  leanSphincs.QuantumGame.Multi.sampledWin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
    (leanSphincs.QuantumGame.Multi.choiceHashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romChoiceAt

/--
info: def leanSphincs.QuantumGame.Multi.romWin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) →
      ENNReal :=
fun {n P} p a => leanSphincs.QuantumGame.Multi.romAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romWin

/--
info: def leanSphincs.QuantumGame.Multi.romChoiceWin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Multi.Adversary n P
        (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address) →
      ENNReal :=
fun {n P} p a => leanSphincs.QuantumGame.Multi.romChoiceAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romChoiceWin

/--
info: def leanSphincs.QuantumGame.Multi.romWinWithin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ →
      ℕ →
        ℕ →
          leanSphincs.QuantumGame.Multi.Adversary n P
              (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) →
            ENNReal :=
fun {n P} p q B s a => leanSphincs.QuantumGame.Multi.romAtWithin leanSphincs.QuantumBridge.address p q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romWinWithin

/--
info: def leanSphincs.QuantumGame.Multi.romChoiceWinWithin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ →
      ℕ →
        ℕ →
          leanSphincs.QuantumGame.Multi.Adversary n P
              (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address) →
            ENNReal :=
fun {n P} p q B s a => leanSphincs.QuantumGame.Multi.romChoiceAtWithin leanSphincs.QuantumBridge.address p q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.romChoiceWinWithin

/--
info: inductive leanSphincs.QuantumGame.Multi.Policy : Type
number of parameters: 0
constructors:
leanSphincs.QuantumGame.Multi.Policy.shared : leanSphincs.QuantumGame.Multi.Policy
leanSphincs.QuantumGame.Multi.Policy.perUser : leanSphincs.QuantumGame.Multi.Policy
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Policy

/--
info: def leanSphincs.QuantumGame.Multi.cap : leanSphincs.Spec.Profile → ℕ → leanSphincs.QuantumGame.Multi.Policy → ℕ :=
fun p n x =>
  match x with
  | leanSphincs.QuantumGame.Multi.Policy.shared => p.limit
  | leanSphincs.QuantumGame.Multi.Policy.perUser => n * p.limit
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.cap

/--
info: def leanSphincs.QuantumGame.Multi.users : Fin 4 → ℕ :=
fun k => 2 ^ (10 * (↑k + 1))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.users

/--
info: def leanSphincs.QuantumGame.Multi.attempts : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ :=
fun p n B => min B (n * p.limit)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.attempts

/--
info: def leanSphincs.QuantumGame.Multi.pairCount : ℕ → ℕ :=
fun n => n.choose 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.pairCount

/--
info: def leanSphincs.QuantumGame.Multi.readCount : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ :=
fun p n B => leanSphincs.QuantumGame.Multi.attempts p n B * (leanSphincs.QuantumGame.Stopped.limit p + 3 * 2 ^ 19) + 920
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.readCount

/--
info: def leanSphincs.QuantumGame.Multi.freshAmp : ENNReal → ENNReal :=
fun d => (6 * ((2 ^ 160)⁻¹ + d)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.freshAmp

/--
info: def leanSphincs.QuantumGame.Multi.keyAmp : ℕ → ℕ → ℕ → ENNReal :=
fun n P q =>
  (↑(leanSphincs.QuantumGame.Multi.pairCount n) / 2 ^ 256) ^ 2⁻¹ + 2 * ↑q * (↑P * ↑n) ^ 2⁻¹ / 2 ^ 128 +
      (↑(leanSphincs.QuantumGame.Multi.pairCount n) / 2 ^ 160) ^ 2⁻¹ +
    2 * ↑q * ↑P ^ 2⁻¹ / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.keyAmp

/--
info: def leanSphincs.QuantumGame.Multi.hiddenAmp : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal :=
fun p n B P q => 2 * ↑q * ↑P ^ 2⁻¹ / 2 ^ 80 + (↑(leanSphincs.QuantumGame.Multi.readCount p n B) / 2 ^ 160) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.hiddenAmp

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.scanAmp : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q => leanSphincs.QuantumGame.Parallel.scan p P q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.scanAmp

/--
info: def leanSphincs.QuantumGame.Multi.eventAmp : ℕ → ℕ → ENNReal → ENNReal :=
fun P q d => (↑q * ↑P ^ 2⁻¹ + 4096) * leanSphincs.QuantumGame.Multi.freshAmp d + (2 ^ 44)⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.eventAmp

/--
info: def leanSphincs.QuantumGame.Multi.staticAmp : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p n => (↑n * (leanSphincs.QuantumGame.Parallel.commitment p + leanSphincs.QuantumGame.Parallel.truncation p)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.staticAmp

/--
info: def leanSphincs.QuantumGame.Multi.rawAt : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal → ENNReal :=
fun p n B P q d =>
  (leanSphincs.QuantumGame.Multi.keyAmp n P q + leanSphincs.QuantumGame.Multi.hiddenAmp p n B P q +
          leanSphincs.QuantumGame.Multi.scanAmp p P q +
        leanSphincs.QuantumGame.Multi.eventAmp P q d +
      leanSphincs.QuantumGame.Multi.staticAmp p n) ^
    2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.rawAt

/--
info: def leanSphincs.QuantumGame.Multi.keptBits : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 20
  | leanSphincs.Spec.Profile.automated => 30
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.keptBits

/--
info: def leanSphincs.QuantumGame.Multi.poolPrice : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p n B => leanSphincs.Quantum.Expectation.streamPrice (min B (n * p.limit))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.poolPrice

/--
info: def leanSphincs.QuantumGame.Multi.sepPrice : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p n =>
  leanSphincs.MultiUser.Cover.coverMax leanSphincs.MultiUser.Fors.Covers 30 (leanSphincs.QuantumGame.Multi.keptBits p) n
    p.limit
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.sepPrice

/--
info: def leanSphincs.QuantumGame.Multi.forecastPrice : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p n B => min (leanSphincs.QuantumGame.Multi.poolPrice p n B) (leanSphincs.QuantumGame.Multi.sepPrice p n)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.forecastPrice

/--
info: def leanSphincs.QuantumGame.Multi.tierNum : leanSphincs.Spec.Profile → Fin 4 → ℕ :=
fun x =>
  match (motive := leanSphincs.Spec.Profile → Fin 4 → ℕ) x with
  | leanSphincs.Spec.Profile.standard => ![728, 622, 719, 564]
  | leanSphincs.Spec.Profile.automated => ![680, 710, 595, 807]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.tierNum

/--
info: def leanSphincs.QuantumGame.Multi.tierExp : leanSphincs.Spec.Profile → Fin 4 → ℕ :=
fun x =>
  match (motive := leanSphincs.Spec.Profile → Fin 4 → ℕ) x with
  | leanSphincs.Spec.Profile.standard => ![154, 148, 144, 140]
  | leanSphincs.Spec.Profile.automated => ![155, 151, 147, 144]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.tierExp

/--
info: def leanSphincs.QuantumGame.Multi.tierAt : ℕ → Fin 4 :=
fun n => if n ≤ 2 ^ 10 then 0 else if n ≤ 2 ^ 20 then 1 else if n ≤ 2 ^ 30 then 2 else 3
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.tierAt

/--
info: def leanSphincs.QuantumGame.Multi.tierPrice : leanSphincs.Spec.Profile → Fin 4 → ENNReal :=
fun p k => ↑(leanSphincs.QuantumGame.Multi.tierNum p k) / (1000 * 2 ^ leanSphincs.QuantumGame.Multi.tierExp p k)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.tierPrice

/--
info: def leanSphincs.QuantumGame.Multi.certPrice : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p n B =>
  if min B (n * p.limit) = 0 then 0
  else
    if min B (n * p.limit) ≤ p.limit then leanSphincs.QuantumGame.Curves.priceBound p
    else
      if n ≤ 2 ^ 40 then leanSphincs.QuantumGame.Multi.tierPrice p (leanSphincs.QuantumGame.Multi.tierAt n)
      else leanSphincs.QuantumGame.Multi.forecastPrice p n B
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.certPrice

/--
info: def leanSphincs.QuantumGame.Multi.raw : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal :=
fun p n B P q => leanSphincs.QuantumGame.Multi.rawAt p n B P q (leanSphincs.QuantumGame.Multi.certPrice p n B)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.raw

/--
info: def leanSphincs.QuantumGame.Multi.curve : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal :=
fun p n B P q => min 1 (leanSphincs.QuantumGame.Multi.raw p n B P q)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.curve

/--
info: def leanSphincs.QuantumGame.Multi.c1 : leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared => ![73, 73, 73, 73]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser => ![1072, 47373, 854578, 10667779]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared => ![106, 106, 106, 106]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser => ![562, 7135, 89819, 958766]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.c1

/--
info: def leanSphincs.QuantumGame.Multi.floorBits : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared => ![85, 80, 70, 60]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser => ![85, 80, 70, 60]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared => ![80, 70, 60, 50]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser => ![80, 70, 60, 50]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.floorBits

/--
info: def leanSphincs.QuantumGame.Multi.tableDepth : Fin 7 → ℕ :=
fun i => if h : ↑i < 6 then leanSphincs.QuantumGame.Parallel.depth ⟨↑i, h⟩ else leanSphincs.QuantumGame.Parallel.depth72
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.tableDepth

/--
info: def leanSphincs.QuantumGame.Multi.depth40Work : leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → ℕ :=
fun x x_1 =>
  match x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared => 2 ^ 114
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser => 2 ^ 97
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared => 2 ^ 113
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser => 2 ^ 100
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.depth40Work

/--
info: def leanSphincs.QuantumGame.Multi.entries : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → Fin 7 → ℕ × ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → Fin 7 → ℕ × ℕ) x,
    x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![![(806, 97), (809, 97), (929, 97), (569, 93), (577, 84), (562, 74), (562, 64)],
        ![(908, 97), (892, 94), (811, 85), (787, 75), (786, 65), (786, 55), (786, 45)],
        ![(801, 85), (777, 75), (776, 65), (776, 55), (776, 45), (776, 35), (776, 25)],
        ![(776, 65), (776, 55), (776, 45), (776, 35), (776, 25), (776, 15), (1, 0)],
        ![(776, 45), (776, 35), (776, 25), (776, 15), (1, 0), (1, 0), (1, 0)],
        ![(776, 37), (776, 27), (776, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(776, 21), (776, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(667, 91), (667, 91), (681, 91), (585, 90), (675, 84), (565, 74), (562, 64)],
        ![(678, 91), (539, 90), (977, 85), (792, 75), (786, 65), (786, 55), (786, 45)],
        ![(967, 85), (782, 75), (777, 65), (776, 55), (776, 45), (776, 35), (776, 25)],
        ![(776, 65), (776, 55), (776, 45), (776, 35), (776, 25), (776, 15), (1, 0)],
        ![(776, 45), (776, 35), (776, 25), (776, 15), (1, 0), (1, 0), (1, 0)],
        ![(776, 37), (776, 27), (776, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(776, 21), (776, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(533, 81), (533, 81), (533, 81), (545, 81), (990, 81), (663, 74), (565, 64)],
        ![(533, 81), (543, 81), (906, 81), (956, 75), (791, 65), (786, 55), (786, 45)],
        ![(903, 81), (945, 75), (781, 65), (777, 55), (776, 45), (776, 35), (776, 25)],
        ![(781, 65), (776, 55), (776, 45), (776, 35), (776, 25), (776, 15), (1, 0)],
        ![(776, 45), (776, 35), (776, 25), (776, 15), (1, 0), (1, 0), (1, 0)],
        ![(776, 37), (776, 27), (776, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(776, 21), (776, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(531, 71), (531, 71), (531, 71), (531, 71), (543, 71), (986, 71), (662, 64)],
        ![(531, 71), (531, 71), (541, 71), (902, 71), (956, 65), (791, 55), (786, 45)],
        ![(541, 71), (900, 71), (945, 65), (781, 55), (777, 45), (776, 35), (776, 25)],
        ![(945, 65), (781, 55), (776, 45), (776, 35), (776, 25), (776, 15), (1, 0)],
        ![(776, 45), (776, 35), (776, 25), (776, 15), (1, 0), (1, 0), (1, 0)],
        ![(776, 37), (776, 27), (776, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(776, 21), (776, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![![(806, 97), (819, 97), (628, 96), (1005, 91), (799, 81), (793, 71), (792, 61)],
        ![(616, 96), (920, 91), (723, 81), (717, 71), (717, 61), (717, 51), (717, 41)],
        ![(721, 81), (715, 71), (715, 61), (715, 51), (715, 41), (715, 31), (715, 21)],
        ![(715, 61), (715, 51), (715, 41), (715, 31), (715, 21), (715, 11), (1, 0)],
        ![(715, 41), (715, 31), (715, 21), (715, 11), (1, 0), (1, 0), (1, 0)],
        ![(715, 33), (715, 23), (715, 13), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(715, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(669, 91), (677, 91), (989, 91), (657, 85), (1012, 76), (1003, 66), (1003, 56)],
        ![(986, 91), (648, 85), (997, 76), (988, 66), (988, 56), (988, 46), (988, 36)],
        ![(996, 76), (988, 66), (987, 56), (987, 46), (987, 36), (987, 26), (987, 16)],
        ![(987, 56), (987, 46), (987, 36), (987, 26), (987, 16), (1, 0), (1, 0)],
        ![(987, 36), (987, 26), (987, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(987, 28), (987, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(987, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(534, 81), (535, 81), (569, 81), (547, 79), (594, 71), (560, 61), (559, 51)],
        ![(569, 81), (546, 79), (592, 71), (558, 61), (557, 51), (557, 41), (557, 31)],
        ![(591, 71), (558, 61), (557, 51), (557, 41), (557, 31), (557, 21), (557, 11)],
        ![(557, 51), (557, 41), (557, 31), (557, 21), (557, 11), (1, 0), (1, 0)],
        ![(557, 31), (557, 21), (557, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(557, 23), (557, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(532, 71), (532, 71), (535, 71), (659, 71), (708, 67), (885, 58), (870, 48)],
        ![(535, 71), (659, 71), (708, 67), (884, 58), (869, 48), (869, 38), (869, 28)],
        ![(708, 67), (884, 58), (869, 48), (869, 38), (869, 28), (869, 18), (1, 0)],
        ![(869, 48), (869, 38), (869, 28), (869, 18), (1, 0), (1, 0), (1, 0)],
        ![(869, 28), (869, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(869, 20), (869, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![![(667, 91), (667, 91), (681, 91), (585, 90), (676, 84), (566, 74), (562, 64)],
        ![(681, 91), (585, 90), (675, 84), (565, 74), (562, 64), (562, 54), (562, 44)],
        ![(675, 84), (565, 74), (562, 64), (562, 54), (562, 44), (562, 34), (562, 24)],
        ![(562, 64), (562, 54), (562, 44), (562, 34), (562, 24), (562, 14), (1, 0)],
        ![(562, 44), (562, 34), (562, 24), (562, 14), (1, 0), (1, 0), (1, 0)],
        ![(562, 36), (562, 26), (562, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(562, 20), (562, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(533, 81), (533, 81), (533, 81), (545, 81), (990, 81), (663, 74), (565, 64)],
        ![(533, 81), (545, 81), (990, 81), (663, 74), (565, 64), (562, 54), (562, 44)],
        ![(990, 81), (663, 74), (565, 64), (562, 54), (562, 44), (562, 34), (562, 24)],
        ![(565, 64), (562, 54), (562, 44), (562, 34), (562, 24), (562, 14), (1, 0)],
        ![(562, 44), (562, 34), (562, 24), (562, 14), (1, 0), (1, 0), (1, 0)],
        ![(562, 36), (562, 26), (562, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(562, 20), (562, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(529, 71), (529, 71), (529, 71), (530, 71), (541, 71), (985, 71), (663, 64)],
        ![(529, 71), (530, 71), (541, 71), (985, 71), (663, 64), (565, 54), (562, 44)],
        ![(541, 71), (985, 71), (663, 64), (565, 54), (562, 44), (562, 34), (562, 24)],
        ![(663, 64), (565, 54), (562, 44), (562, 34), (562, 24), (562, 14), (1, 0)],
        ![(562, 44), (562, 34), (562, 24), (562, 14), (1, 0), (1, 0), (1, 0)],
        ![(562, 36), (562, 26), (562, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(562, 20), (562, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(529, 61), (529, 61), (529, 61), (529, 61), (529, 61), (541, 61), (985, 61)],
        ![(529, 61), (529, 61), (529, 61), (541, 61), (984, 61), (663, 54), (565, 44)],
        ![(529, 61), (541, 61), (984, 61), (663, 54), (565, 44), (562, 34), (562, 24)],
        ![(984, 61), (663, 54), (565, 44), (562, 34), (562, 24), (562, 14), (1, 0)],
        ![(565, 44), (562, 34), (562, 24), (562, 14), (1, 0), (1, 0), (1, 0)],
        ![(562, 36), (562, 26), (562, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(562, 20), (562, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![![(668, 91), (669, 91), (699, 91), (1021, 90), (814, 82), (752, 72), (750, 62)],
        ![(699, 91), (1021, 90), (814, 82), (752, 72), (750, 62), (750, 52), (750, 42)],
        ![(814, 82), (752, 72), (750, 62), (750, 52), (750, 42), (750, 32), (750, 22)],
        ![(750, 62), (750, 52), (750, 42), (750, 32), (750, 22), (750, 12), (1, 0)],
        ![(750, 42), (750, 32), (750, 22), (750, 12), (1, 0), (1, 0), (1, 0)],
        ![(750, 34), (750, 24), (750, 14), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(750, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(534, 81), (534, 81), (537, 81), (638, 81), (530, 77), (608, 68), (595, 58)],
        ![(537, 81), (638, 81), (530, 77), (608, 68), (595, 58), (595, 48), (595, 38)],
        ![(530, 77), (608, 68), (595, 58), (595, 48), (595, 38), (595, 28), (595, 18)],
        ![(595, 58), (595, 48), (595, 38), (595, 28), (595, 18), (1, 0), (1, 0)],
        ![(595, 38), (595, 28), (595, 18), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(595, 30), (595, 20), (595, 10), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(595, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(530, 71), (530, 71), (530, 71), (541, 71), (940, 71), (560, 64), (942, 55)],
        ![(530, 71), (541, 71), (940, 71), (560, 64), (942, 55), (936, 45), (936, 35)],
        ![(940, 71), (560, 64), (942, 55), (936, 45), (936, 35), (936, 25), (936, 15)],
        ![(942, 55), (936, 45), (936, 35), (936, 25), (936, 15), (1, 0), (1, 0)],
        ![(936, 35), (936, 25), (936, 15), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(936, 27), (936, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(936, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(529, 61), (529, 61), (530, 61), (531, 61), (566, 61), (576, 59), (661, 51)],
        ![(530, 61), (531, 61), (566, 61), (576, 59), (661, 51), (626, 41), (625, 31)],
        ![(566, 61), (576, 59), (661, 51), (626, 41), (625, 31), (625, 21), (625, 11)],
        ![(661, 51), (626, 41), (625, 31), (625, 21), (625, 11), (1, 0), (1, 0)],
        ![(625, 31), (625, 21), (625, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(625, 23), (625, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.entries

/--
info: def leanSphincs.QuantumGame.Multi.upper : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → Fin 7 → ENNReal :=
fun p l k i j =>
  leanSphincs.QuantumGame.Parallel.Certificate.dyad (leanSphincs.QuantumGame.Multi.entries p l k i j).1
    (leanSphincs.QuantumGame.Multi.entries p l k i j).2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.upper

/--
info: def leanSphincs.QuantumGame.Multi.lastWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![18943234588304724524696755399815483, 25821152313112392758333798691, 24928684079546061380358, 23782983328914475,
        22681492770, 88599606, 1351],
      ![18943234588235658810880539016018354, 25821152313006234507248434932, 24928684079443136250553, 23782983328816267,
        22681492770, 88599606, 1351],
      ![18943234586025523402365683485816077, 25821152309609126081965678068, 24928684076149489240520, 23782983325673575,
        22681492767, 88599606, 1351],
      ![18943234515267842340562801620715966, 25821152200856200548741050841, 24928683970708900111683, 23782983225065546,
        22681492671, 88599606, 1351]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![1678565283265580564537264324506445, 1768844795289743311159927394, 1692310445581323247368, 1614074595548944,
        1539306302, 6012915, 91],
      ![41426410782412315950967425866302, 40118636925374533557198918, 38278550345879378675, 36505819995402, 34814679,
        135994, 2],
      ![2324413291824995703514645546454, 2224787199909263936070506, 2121963112360621693, 2023668894678, 1929921, 7538,
        0],
      ![186705138193112433048605177949, 178238884484915690972700, 169987304162889753, 162112688755, 154602, 603, 0]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![18929525504259130861939113921611436, 18058368243019436047981467905, 17221973870658552959387, 16424159280761633,
        15663299027, 61184761, 933],
      ![18929525503447256297523101686358522, 18058368242244917969551176234, 17221973869919907383969, 16424159280057206,
        15663299026, 61184761, 933],
      ![18929525477467237703442248923216011, 18058368217460308424206933048, 17221973846283219372481, 16424159257515496,
        15663299005, 61184761, 933],
      ![18929524646073329138747777405293236, 18058367424321022545244051049, 17221973089878894524472, 16424158536151887,
        15663298317, 61184759, 933]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![3547819249361500759839044981258144, 3383931880284776910832197216, 3227182865203913007007, 3077681828411812,
        2935106126, 11465258, 174],
      ![279451316075396956686684229428051, 266515883027904554119923525, 254169660729292451562, 242395086631443,
        231165968, 902992, 13],
      ![22198270401352663175616260919586, 21170151844212842680050585, 20189436987357455057, 19254147723154, 18362186,
        71727, 1],
      ![2079585053799137369962248553673, 1983253492376288746571564, 1891378116424207821, 1803758738142, 1720198, 6719,
        0]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.lastWidth

/--
info: def leanSphincs.QuantumGame.Multi.work : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → ℕ :=
fun p l k i => leanSphincs.QuantumGame.Multi.lastWidth p l k i * leanSphincs.QuantumGame.Multi.tableDepth i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.work

/-! ## Multi-user parallel QRPM security -/

/--
info: @leanSphincs.qrpmMultiDirectSharedStandard : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.standard n P q 130687 130687
            ((3584 * ↑P * ↑q ^ 2 + 77763 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 108 →
              leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.standard n P q 130687 130687
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiDirectSharedStandard

/--
info: @leanSphincs.qrpmMultiCoherentSharedStandard : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.standard n P q 130687 130687
            ((7168 * ↑P * ↑q ^ 2 + 155526 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 107 →
              leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.standard n P q 130687 130687
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiCoherentSharedStandard

/--
info: @leanSphincs.qrpmMultiDirectPerUserStandard : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.standard n P q (n * 130687) 130687
            ((384379520 * ↑P * ↑q ^ 2 + 77763 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 92 →
              leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.standard n P q (n * 130687) 130687
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiDirectPerUserStandard

/--
info: @leanSphincs.qrpmMultiCoherentPerUserStandard : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.standard n P q (n * 130687) 130687
            ((768759040 * ↑P * ↑q ^ 2 + 155526 * ↑P * ↑q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 91 →
              leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.standard n P q (n * 130687)
                130687 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiCoherentPerUserStandard

/--
info: @leanSphincs.qrpmMultiDirectSharedAutomated : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.automated n P q 33981680 33981680
            ((4937 * ↑P * ↑q ^ 2 + 77763 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 108 →
              leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.automated n P q 33981680 33981680
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiDirectSharedAutomated

/--
info: @leanSphincs.qrpmMultiCoherentSharedAutomated : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.automated n P q 33981680 33981680
            ((9873 * ↑P * ↑q ^ 2 + 155526 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 107 →
              leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.automated n P q 33981680
                33981680 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiCoherentSharedAutomated

/--
info: @leanSphincs.qrpmMultiDirectPerUserAutomated : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.automated n P q (n * 33981680) 33981680
            ((34617405 * ↑P * ↑q ^ 2 + 77763 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 95 →
              leanSphincs.QuantumGame.Multi.QrpmDirectSecure leanSphincs.Spec.Profile.automated n P q (n * 33981680)
                33981680 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiDirectPerUserAutomated

/--
info: @leanSphincs.qrpmMultiCoherentPerUserAutomated : ∀ {n : ℕ},
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.automated n P q (n * 33981680)
            33981680 ((69234809 * ↑P * ↑q ^ 2 + 155526 * ↑P * ↑q) / 2 ^ 160 + 1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤ 2 ^ 94 →
              leanSphincs.QuantumGame.Multi.QrpmCoherentSecure leanSphincs.Spec.Profile.automated n P q (n * 33981680)
                33981680 (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiCoherentPerUserAutomated

/-! ## The counted multi-user permutation experiment -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.PermWorld : ℕ → Type :=
fun n => leanSphincs.QuantumGame.Multi.World n (Equiv.Perm leanSphincs.Model.KeccakState)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.PermWorld

/--
info: def leanSphincs.QuantumGame.Multi.permutations : {n : ℕ} →
  (P : ℕ) →
    leanSphincs.QuantumGame.Multi.PermWorld n →
      Quantum.QuantumRuntime
        (leanSphincs.QuantumGame.directSpec
          (leanSphincs.QuantumGame.Parallel.reg P
            (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)))) :=
fun {n} P w => leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.rpmAction w.1)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.permutations

/--
info: def leanSphincs.QuantumGame.Multi.choicePermutations : {n : ℕ} →
  (P : ℕ) →
    leanSphincs.QuantumGame.Multi.PermWorld n →
      Quantum.QuantumRuntime
        (leanSphincs.QuantumGame.directSpec
          (leanSphincs.QuantumGame.Parallel.reg P fun x =>
            leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))) :=
fun {n} P w =>
  leanSphincs.QuantumGame.Parallel.oracle P
    (leanSphincs.QuantumGame.Choice.choiceAct
      (leanSphincs.QuantumGame.Choice.rpmSplit (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))
      (leanSphincs.QuantumGame.rpmAction w.1))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.choicePermutations

/--
info: def leanSphincs.QuantumGame.Multi.permHonest : {n : ℕ} →
  leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.PermWorld n → leanSphincs.QuantumGame.Multi.Honest n :=
fun {n} p w i => leanSphincs.QuantumGame.permHonest p (w.1, w.2 i)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.permHonest

/--
info: def leanSphincs.QuantumGame.Multi.rpmWinWithin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ → ℕ → ℕ → leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm → ENNReal :=
fun {n P} p q B s a =>
  leanSphincs.QuantumGame.Multi.sampledWinWithin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P) (leanSphincs.QuantumGame.Multi.permHonest p) q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.rpmWinWithin

/--
info: def leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    ℕ →
      ℕ →
        ℕ →
          leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts →
            ENNReal :=
fun {n P} p q B s a =>
  leanSphincs.QuantumGame.Multi.sampledWinWithin
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P) (leanSphincs.QuantumGame.Multi.permHonest p) q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin

/--
info: def leanSphincs.QuantumGame.Multi.QrpmDirectSecure : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ℕ → ENNReal → Prop :=
fun p n P q B limit bound =>
  ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
    leanSphincs.QuantumGame.Multi.rpmWinWithin p q B limit a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.QrpmDirectSecure

/--
info: def leanSphincs.QuantumGame.Multi.QrpmCoherentSecure : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ℕ → ENNReal → Prop :=
fun p n P q B limit bound =>
  ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
    leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q B limit a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.QrpmCoherentSecure

/--
info: def leanSphincs.QuantumGame.Multi.permutationWinWithin : {n P : ℕ} →
  {S : Type} →
    [inst : Fintype S] →
      [inst_1 : DecidableEq S] →
        [AddCommGroup S] →
          leanSphincs.Model.KeccakState ≃ S →
            leanSphincs.Spec.Profile →
              ℕ → ℕ → ℕ → leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.rpmReg S) → ENNReal :=
fun {n P} {S} [Fintype S] [DecidableEq S] [AddCommGroup S] e p q B s a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun z =>
      leanSphincs.QuantumGame.Multi.winWithin
        (leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.rpmAct (e.symm.trans (Equiv.trans σ e))))
        (fun i => leanSphincs.QuantumGame.schemeAt p (z i) σ) q B s a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.permutationWinWithin

/--
info: def leanSphincs.QuantumGame.Multi.rpmWin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm → ENNReal :=
fun {n P} p a =>
  leanSphincs.QuantumGame.Multi.sampledWin (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P) (leanSphincs.QuantumGame.Multi.permHonest p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.rpmWin

/--
info: def leanSphincs.QuantumGame.Multi.rpmChoiceWin : {n P : ℕ} →
  leanSphincs.Spec.Profile →
    leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC → ENNReal :=
fun {n P} p a =>
  leanSphincs.QuantumGame.Multi.sampledWin (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P) (leanSphincs.QuantumGame.Multi.permHonest p) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.rpmChoiceWin

/--
info: def leanSphincs.QuantumGame.Multi.permutationWin : {n P : ℕ} →
  {S : Type} →
    [inst : Fintype S] →
      [inst_1 : DecidableEq S] →
        [AddCommGroup S] →
          leanSphincs.Model.KeccakState ≃ S →
            leanSphincs.Spec.Profile →
              leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.rpmReg S) → ENNReal :=
fun {n P} {S} [Fintype S] [DecidableEq S] [AddCommGroup S] e p a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun z =>
      leanSphincs.QuantumGame.Multi.winOf
        (leanSphincs.QuantumGame.Parallel.oracle P (leanSphincs.QuantumGame.rpmAct (e.symm.trans (Equiv.trans σ e))))
        (fun i => leanSphincs.QuantumGame.schemeAt p (z i) σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.permutationWin

/-! ## Multi-user QRPM proof regressions -/

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_one : ∀ {P : ℕ} (p : leanSphincs.Spec.Profile) (q B s : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q B s a =
    leanSphincs.QuantumGame.Parallel.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q (min B s)
      (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_one

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_one : ∀ {P : ℕ} (p : leanSphincs.Spec.Profile) (q B s : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
  leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q B s a =
    leanSphincs.QuantumGame.Parallel.rpmChoiceWinWithin p q (min B s) (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_one

/--
info: leanSphincs.QuantumEstimates.multiQrpmSecure_one : ∀ (p : leanSphincs.Spec.Profile) (P B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 P leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.permutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.permutations P) (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiQrpmSecure_one

/--
info: leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one : ∀ (p : leanSphincs.Spec.Profile) (P B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.choicePermutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.choicePermutations P) (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one

/--
info: leanSphincs.QuantumEstimates.multiPermutationWin_one_one : ∀ (p : leanSphincs.Spec.Profile) (q B s : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 1 leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q B s a =
    leanSphincs.QuantumGame.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q (min B s)
      (leanSphincs.QuantumGame.Parallel.toScalar (leanSphincs.QuantumGame.Multi.toParallel a))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_one_one

/--
info: leanSphincs.QuantumEstimates.multiRpmChoiceWin_one_one : ∀ (p : leanSphincs.Spec.Profile) (q B s : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 1 leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
  leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q B s a =
    leanSphincs.QuantumGame.Choice.rpmChoiceWinWithin p q (min B s)
      (leanSphincs.QuantumGame.Parallel.toScalar (leanSphincs.QuantumGame.Multi.toParallel a))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_one_one

/--
info: leanSphincs.QuantumEstimates.multiQrpmSecure_one_one : ∀ (p : leanSphincs.Spec.Profile) (B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 1 leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.permutations 1) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      leanSphincs.QuantumGame.quantumPermutation (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiQrpmSecure_one_one

/--
info: leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one_one : ∀ (p : leanSphincs.Spec.Profile) (B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 1 leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.choicePermutations 1) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (fun w =>
        leanSphincs.QuantumGame.unitaryOracle
          (leanSphincs.QuantumGame.Choice.choiceAct
            (leanSphincs.QuantumGame.Choice.rpmSplit (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))
            (leanSphincs.QuantumGame.rpmAction w.1)))
      (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiQrpmChoiceSecure_one_one

/--
info: leanSphincs.QuantumEstimates.qrpmMultiUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit
    (leanSphincs.QuantumGame.Multi.Qrpm.curve p n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmMultiUnforgeability

/--
info: leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityStandard : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.standard) B 130687
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.standard n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityStandard

/--
info: leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityAutomated : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.automated) B 33981680
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.automated n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmMultiUnforgeabilityAutomated

/--
info: leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit
    (leanSphincs.QuantumGame.Multi.Qrpm.curve p n B (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeability

/--
info: leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityStandard : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.standard) B 130687
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.standard n B (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityStandard

/--
info: leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityAutomated : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.automated) B 33981680
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.automated n B (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.qrpmMultiChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.QuantumEstimates.multiRpmWin_eq : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile) (q B s : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.rpmWinWithin p q B s a =
    leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q B s a
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmWin_eq

/--
info: @leanSphincs.QuantumEstimates.multiRpmWin_le : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile) (q B : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.rpmWinWithin p q B p.limit a ≤ leanSphincs.QuantumGame.Multi.Qrpm.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmWin_le

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_le : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile) (q B : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q B p.limit a ≤
    leanSphincs.QuantumGame.Multi.Qrpm.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_le

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_le : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile) (q B : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
  leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q B p.limit a ≤
    leanSphincs.QuantumGame.Multi.Qrpm.curve p n B (2 * P) q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_le

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_forecast : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile) (q B : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q B p.limit a ≤
    min 1 (leanSphincs.QuantumGame.Multi.Qrpm.rawAt p n B P q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_forecast

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_forecast : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile) (q B : ℕ)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
  leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q B p.limit a ≤
    min 1 (leanSphincs.QuantumGame.Multi.Qrpm.rawAt p n B (2 * P) q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_forecast

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_closed : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
        leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q
            (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
          min 1
            (↑(leanSphincs.QuantumGame.Multi.Qrpm.c1 p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct * P *
                      q ^ 2) /
                  2 ^ 160 +
                ↑(leanSphincs.QuantumGame.Multi.Qrpm.c2 leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct * P * q *
                      leanSphincs.QuantumGame.Stopped.limit p) /
                  2 ^ 160 +
              (2 ^ leanSphincs.QuantumGame.Multi.Qrpm.floorBits k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_closed

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_grid : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i j : Fin 7),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
          ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
            leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q
                (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              leanSphincs.QuantumGame.Multi.Qrpm.upper p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_grid

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_work_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 7),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
        P * q ≤ leanSphincs.QuantumGame.Multi.Qrpm.work p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i →
          ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
            leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q
                (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_work_half

/--
info: @leanSphincs.QuantumEstimates.multiPermutationWin_depth40_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy),
  0 < n →
    n ≤ 2 ^ 40 →
      q ≤ 2 ^ 40 →
        P * q ≤
            2 ^ leanSphincs.QuantumGame.Multi.Qrpm.depth40Exp p l leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct →
          ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
            leanSphincs.QuantumGame.Multi.permutationWinWithin leanSphincs.QuantumBridge.keccakStateEquiv p q
                (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiPermutationWin_depth40_half

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_closed : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      ∀ (q : ℕ)
        (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
        leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
          min 1
            (↑(leanSphincs.QuantumGame.Multi.Qrpm.c1 p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent * P *
                      q ^ 2) /
                  2 ^ 160 +
                ↑(leanSphincs.QuantumGame.Multi.Qrpm.c2 leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent * P * q *
                      leanSphincs.QuantumGame.Stopped.limit p) /
                  2 ^ 160 +
              (2 ^ leanSphincs.QuantumGame.Multi.Qrpm.floorBits k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_closed

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_grid : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i j : Fin 7),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
          ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
            leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              leanSphincs.QuantumGame.Multi.Qrpm.upper p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_grid

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_work_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 7),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      q ≤ leanSphincs.QuantumGame.Multi.tableDepth i →
        P * q ≤ leanSphincs.QuantumGame.Multi.Qrpm.work p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i →
          ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
            leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_work_half

/--
info: @leanSphincs.QuantumEstimates.multiRpmChoiceWin_depth40_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy),
  0 < n →
    n ≤ 2 ^ 40 →
      q ≤ 2 ^ 40 →
        P * q ≤
            2 ^ leanSphincs.QuantumGame.Multi.Qrpm.depth40Exp p l leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent →
          ∀ (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.CoherentPermutationPorts),
            leanSphincs.QuantumGame.Multi.rpmChoiceWinWithin p q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit a ≤
              2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmChoiceWin_depth40_half

/--
info: leanSphincs.QuantumEstimates.multiRpmWidth_boundary : ∀ (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (mode : leanSphincs.QuantumGame.Multi.Qrpm.Mode) (i : Fin 7),
  have n := leanSphincs.QuantumGame.Multi.users k;
  have z := leanSphincs.QuantumGame.Multi.Qrpm.lastWidth p l k mode i;
  have f := fun P =>
    leanSphincs.QuantumGame.Multi.Qrpm.curve p n (leanSphincs.QuantumGame.Multi.cap p n l)
      (leanSphincs.QuantumGame.Parallel.Qrpm.slots mode P) (leanSphincs.QuantumGame.Multi.tableDepth i);
  f z ≤ 2⁻¹ ∧ 2⁻¹ < f (z + 1)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiRpmWidth_boundary

/--
info: @leanSphincs.QuantumEstimates.multiQrpmDirectBounds : ∀ {n : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy),
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmDirectSecure p n P q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit
            ((↑(leanSphincs.QuantumGame.Multi.Qrpm.c1 p l 3 leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct) * ↑P *
                    ↑q ^ 2 +
                  leanSphincs.QuantumEstimates.multiRpmScanTerm leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct P q
                    p) /
                2 ^ 160 +
              1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤
                2 ^
                  leanSphincs.QuantumGame.Multi.Qrpm.depth40Exp p l leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct →
              leanSphincs.QuantumGame.Multi.QrpmDirectSecure p n P q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiQrpmDirectBounds

/--
info: @leanSphincs.QuantumEstimates.multiQrpmCoherentBounds : ∀ {n : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy),
  0 < n →
    n ≤ 2 ^ 40 →
      ∀ (P q : ℕ),
        leanSphincs.QuantumGame.Multi.QrpmCoherentSecure p n P q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit
            ((↑(leanSphincs.QuantumGame.Multi.Qrpm.c1 p l 3 leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent) * ↑P *
                    ↑q ^ 2 +
                  leanSphincs.QuantumEstimates.multiRpmScanTerm leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent P q
                    p) /
                2 ^ 160 +
              1 / 2 ^ 12) ∧
          (q ≤ 2 ^ 40 →
            P * q ≤
                2 ^
                  leanSphincs.QuantumGame.Multi.Qrpm.depth40Exp p l
                    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent →
              leanSphincs.QuantumGame.Multi.QrpmCoherentSecure p n P q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit
                (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumEstimates.multiQrpmCoherentBounds

/-! ## The multi-user QRPM estimates -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Qrpm.Mode : Type :=
leanSphincs.QuantumGame.Parallel.Qrpm.Mode
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.Mode

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.coeffAt : ENNReal → ENNReal :=
fun d => 17 + (2 ^ 25)⁻¹ + 6 * (6 * (1 + 2 ^ 160 * d + (2 ^ 8)⁻¹)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.coeffAt

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.ampAt : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ENNReal → ENNReal :=
fun p n m q d =>
  leanSphincs.QuantumGame.Multi.Qrpm.coeffAt d * ↑q * ↑m ^ 2⁻¹ / 2 ^ 80 +
      161 * (↑(m * q * leanSphincs.QuantumGame.Stopped.limit p) * (2 ^ 160)⁻¹) ^ 2⁻¹ +
    ↑n ^ 2⁻¹ * (2 ^ 27)⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.ampAt

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.rawAt : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal → ENNReal :=
fun p n _B m q d =>
  if n = 0 then 0
  else if 2 ^ 40 < n ∨ 2 ^ 151 < m * q then 1 else leanSphincs.QuantumGame.Multi.Qrpm.ampAt p n m q d ^ 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.rawAt

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.raw : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal :=
fun p n B m q => leanSphincs.QuantumGame.Multi.Qrpm.rawAt p n B m q (leanSphincs.QuantumGame.Multi.certPrice p n B)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.raw

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.curve : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal :=
fun p n B m q => min 1 (leanSphincs.QuantumGame.Multi.Qrpm.raw p n B m q)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.curve

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.c1 : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → ℕ :=
fun x x_1 x_2 x_3 =>
  match x, x_1, x_2, x_3 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![3584, 3584, 3584, 3584] k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![7168, 7168, 7168, 7168] k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![42052, 1728117, 30860941, 384379520] k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![84103, 3456233, 61721881, 768759040] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![4937, 4937, 4937, 4937] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![9873, 9873, 9873, 9873] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![22771, 265700, 3264696, 34617405] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![45541, 531400, 6529392, 69234809] k
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.c1

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.c2 : leanSphincs.QuantumGame.Multi.Qrpm.Mode → ℕ :=
fun x =>
  match x with
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => 77763
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => 155526
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.c2

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.floorBits : Fin 4 → ℕ :=
fun k => 42 - 10 * ↑k
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.floorBits

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.depth40Exp : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → leanSphincs.QuantumGame.Multi.Qrpm.Mode → ℕ :=
fun x x_1 x_2 =>
  match x, x_1, x_2 with
  | x, leanSphincs.QuantumGame.Multi.Policy.shared, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => 108
  | x, leanSphincs.QuantumGame.Multi.Policy.shared, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => 107
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => 92
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => 91
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => 95
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => 94
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.depth40Exp

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.directWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 7 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![17377779982366936627827239217372, 404294239104090079303364452, 501413162302899521815, 482408055588071,
        460186892, 1797617, 27],
      ![17377416704487479866359740015058, 404285787440298309154505995, 501402680393788120101, 482397970975673,
        460177272, 1797579, 27],
      ![17365793817241926137294771470388, 404015380842913495044245800, 501067317150911491784, 482075319034968,
        459869482, 1796377, 27],
      ![16995914439976348011701849748202, 395410133133274032403378730, 490394930435603345433, 471807448721852,
        450074581, 1758115, 26]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![8514035597815497686961552847554, 41606597387427076501556215, 43008891975689631471, 41122074217644, 39220219,
        153204, 2],
      ![785255115533986357130605090031, 1085849519816583685487558, 1048887034919428459, 1000698149887, 954352, 3727, 0],
      ![58538244379051214791708755774, 61379064064379956795254, 58713670805755234, 55999038167, 53405, 208, 0],
      ![4931886939574134083585800438, 4833865320546244230264, 4613904025236446, 4400280185, 4196, 16, 0]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![400795426641748183465843991082214, 385103777034989750820444786, 367349775144112471082, 350334614935271,
        334105200, 1305098, 19],
      ![400787048119702552706887600669234, 385095726542715477847012494, 367342095794536824378, 350327291283104,
        334098216, 1305071, 19],
      ![400518981654531657852006378019701, 384838155219862022405257594, 367096398989737136359, 350092974832341,
        333874754, 1304198, 19],
      ![391988204825295400580436312648450, 376641369129989869341435965, 359277500016057781928, 342636237013223,
        326763453, 1276419, 19]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![87247678455609688216610746275420, 83497043682632527813978145, 79637687179591001329, 75948676216777, 72430309,
        282930, 4],
      ![7496029950230357835747674806467, 7156090511846469001726232, 6824798031077982550, 6508641103027, 6207124, 24246,
        0],
      ![610122684809284405658426007264, 582028258005142829591804, 555070466345238033, 529356598506, 504833, 1972, 0],
      ![56325620940558503946816021000, 53721115263443034351220, 51232591449651063, 48859210907, 46595, 182, 0]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.directWidth

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.lastWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 7 → ℕ :=
fun p l k x x_1 =>
  match x, x_1 with
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct, i => leanSphincs.QuantumGame.Multi.Qrpm.directWidth p l k i
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent, i => leanSphincs.QuantumGame.Multi.Qrpm.directWidth p l k i / 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.lastWidth

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.work : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 7 → ℕ :=
fun p l k mode i =>
  leanSphincs.QuantumGame.Multi.Qrpm.lastWidth p l k mode i * leanSphincs.QuantumGame.Multi.tableDepth i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.work

set_option pp.maxSteps 100000 in
/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.entries : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 7 → Fin 7 → ℕ × ℕ :=
fun x x_1 x_2 x_3 =>
  match (motive :=
    leanSphincs.Spec.Profile →
      leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 7 → Fin 7 → ℕ × ℕ)
    x, x_1, x_2, x_3 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1026, 54), (1074, 54), (1594, 53)],
          ![(1025, 54), (1025, 54), (1025, 54), (1034, 54), (1366, 54), (1133, 49), (1588, 40)],
          ![(1025, 54), (1033, 54), (1321, 54), (1826, 50), (1223, 40), (1207, 30), (1206, 20)],
          ![(1320, 54), (1813, 50), (1213, 40), (1196, 30), (1195, 20), (1, 0), (1, 0)],
          ![(1212, 40), (1196, 30), (1195, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1196, 32), (1195, 22), (1195, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1195, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1026, 44), (1074, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1034, 44), (1366, 44), (1133, 39)],
          ![(1025, 44), (1025, 44), (1033, 44), (1321, 44), (1826, 40), (1223, 30), (1207, 20)],
          ![(1033, 44), (1320, 44), (1813, 40), (1213, 30), (1196, 20), (1, 0), (1, 0)],
          ![(1812, 40), (1212, 30), (1196, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1230, 32), (1196, 22), (1195, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1195, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1026, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1034, 34), (1366, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1033, 34), (1321, 34), (1826, 30), (1223, 20)],
          ![(1025, 34), (1033, 34), (1320, 34), (1813, 30), (1213, 20), (1, 0), (1, 0)],
          ![(1320, 34), (1812, 30), (1212, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1279, 31), (1230, 22), (1196, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1199, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1034, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1033, 24), (1321, 24), (1826, 20)],
          ![(1025, 24), (1025, 24), (1033, 24), (1320, 24), (1813, 20), (1, 0), (1, 0)],
          ![(1033, 24), (1320, 24), (1812, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1167, 24), (1279, 21), (1230, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1337, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1027, 54), (1095, 54), (1108, 52)],
          ![(1025, 54), (1025, 54), (1025, 54), (1039, 54), (1521, 54), (2048, 49), (1582, 39)],
          ![(1025, 54), (1037, 54), (1455, 54), (1631, 49), (1218, 39), (1206, 29), (1206, 19)],
          ![(1453, 54), (1619, 49), (1208, 39), (1196, 29), (1195, 19), (1, 0), (1, 0)],
          ![(1207, 39), (1196, 29), (1195, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1196, 31), (1195, 21), (1195, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1195, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1027, 44), (1095, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1039, 44), (1521, 44), (2048, 39)],
          ![(1025, 44), (1025, 44), (1037, 44), (1455, 44), (1631, 39), (1218, 29), (1206, 19)],
          ![(1037, 44), (1453, 44), (1619, 39), (1208, 29), (1196, 19), (1, 0), (1, 0)],
          ![(1618, 39), (1207, 29), (1196, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1220, 31), (1196, 21), (1195, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1195, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1027, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1039, 34), (1521, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1037, 34), (1455, 34), (1631, 29), (1218, 19)],
          ![(1025, 34), (1037, 34), (1453, 34), (1619, 29), (1208, 19), (1, 0), (1, 0)],
          ![(1453, 34), (1618, 29), (1207, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1053, 30), (1220, 21), (1196, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1198, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1039, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1037, 24), (1455, 24), (1631, 19)],
          ![(1025, 24), (1025, 24), (1037, 24), (1453, 24), (1619, 19), (1, 0), (1, 0)],
          ![(1037, 24), (1453, 24), (1618, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1229, 24), (1053, 20), (1220, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1295, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1027, 54), (1096, 54), (1120, 52)],
          ![(1025, 54), (1025, 54), (1025, 54), (1056, 54), (1125, 53), (1080, 46), (1912, 37)],
          ![(1025, 54), (1054, 54), (1097, 53), (2002, 47), (1765, 37), (1758, 27), (1757, 17)],
          ![(1096, 53), (1998, 47), (1760, 37), (1753, 27), (1753, 17), (1, 0), (1, 0)],
          ![(1760, 37), (1753, 27), (1753, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1753, 29), (1753, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1753, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1032, 44), (1267, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1030, 44), (1224, 44), (2033, 41), (1165, 31)],
          ![(1025, 44), (1030, 44), (1223, 44), (2013, 41), (1150, 31), (1127, 21), (1126, 11)],
          ![(1223, 44), (2013, 41), (1149, 31), (1126, 21), (1126, 11), (1, 0), (1, 0)],
          ![(1149, 31), (1126, 21), (1126, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1127, 23), (1126, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1051, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1050, 34), (1985, 34), (1469, 27)],
          ![(1025, 34), (1025, 34), (1050, 34), (1983, 34), (1465, 27), (1263, 17), (1, 0)],
          ![(1050, 34), (1983, 34), (1465, 27), (1263, 17), (1, 0), (1, 0), (1, 0)],
          ![(1465, 27), (1263, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1269, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1027, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1027, 24), (1115, 24), (1453, 22)],
          ![(1025, 24), (1025, 24), (1027, 24), (1115, 24), (1453, 22), (2045, 14), (1, 0)],
          ![(1027, 24), (1115, 24), (1453, 22), (2045, 14), (1, 0), (1, 0), (1, 0)],
          ![(1453, 22), (2045, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1068, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1028, 54), (1126, 54), (1657, 52)],
          ![(1025, 54), (1025, 54), (1026, 54), (1069, 54), (1449, 53), (1042, 45), (1910, 36)],
          ![(1026, 54), (1067, 54), (1403, 53), (1929, 46), (1763, 36), (1757, 26), (1757, 16)],
          ![(1401, 53), (1924, 46), (1758, 36), (1753, 26), (1753, 16), (1, 0), (1, 0)],
          ![(1758, 36), (1753, 26), (1753, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1753, 28), (1753, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1753, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1035, 44), (1376, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1033, 44), (1312, 44), (1745, 40), (1157, 30)],
          ![(1025, 44), (1033, 44), (1310, 44), (1727, 40), (1143, 30), (1127, 20), (1, 0)],
          ![(1310, 44), (1726, 40), (1142, 30), (1126, 20), (1, 0), (1, 0), (1, 0)],
          ![(1142, 30), (1126, 20), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1127, 22), (1126, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1026, 34), (1062, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1026, 34), (1060, 34), (1238, 33), (1406, 26)],
          ![(1025, 34), (1026, 34), (1060, 34), (1236, 33), (1402, 26), (1261, 16), (1, 0)],
          ![(1060, 34), (1236, 33), (1402, 26), (1261, 16), (1, 0), (1, 0), (1, 0)],
          ![(1402, 26), (1261, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1265, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1028, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1028, 24), (1153, 24), (1118, 21)],
          ![(1025, 24), (1025, 24), (1028, 24), (1153, 24), (1118, 21), (2019, 13), (1, 0)],
          ![(1028, 24), (1153, 24), (1118, 21), (2019, 13), (1, 0), (1, 0), (1, 0)],
          ![(1118, 21), (2019, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1042, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1025, 54), (1035, 54), (1376, 54)],
          ![(1025, 54), (1025, 54), (1025, 54), (1035, 54), (1375, 54), (1180, 49), (1667, 40)],
          ![(1025, 54), (1035, 54), (1375, 54), (1180, 49), (1666, 40), (1647, 30), (1646, 20)],
          ![(1375, 54), (1180, 49), (1666, 40), (1647, 30), (1646, 20), (1, 0), (1, 0)],
          ![(1666, 40), (1647, 30), (1646, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1647, 32), (1646, 22), (1646, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1646, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1035, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1035, 44), (1375, 44), (1180, 39)],
          ![(1025, 44), (1025, 44), (1035, 44), (1375, 44), (1180, 39), (1666, 30), (1647, 20)],
          ![(1035, 44), (1375, 44), (1180, 39), (1666, 30), (1647, 20), (1, 0), (1, 0)],
          ![(1180, 39), (1666, 30), (1647, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1687, 32), (1647, 22), (1646, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1646, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1035, 34), (1375, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1035, 34), (1375, 34), (1180, 29), (1666, 20)],
          ![(1025, 34), (1035, 34), (1375, 34), (1180, 29), (1666, 20), (1, 0), (1, 0)],
          ![(1375, 34), (1180, 29), (1666, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1600, 31), (1687, 22), (1647, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1651, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1035, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1035, 24), (1375, 24), (1180, 19)],
          ![(1025, 24), (1025, 24), (1035, 24), (1375, 24), (1180, 19), (1, 0), (1, 0)],
          ![(1035, 24), (1375, 24), (1180, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1193, 24), (1600, 21), (1687, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1812, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1025, 54), (1039, 54), (1537, 54)],
          ![(1025, 54), (1025, 54), (1025, 54), (1039, 54), (1535, 54), (1069, 48), (1661, 39)],
          ![(1025, 54), (1039, 54), (1535, 54), (1069, 48), (1660, 39), (1646, 29), (1646, 19)],
          ![(1535, 54), (1069, 48), (1660, 39), (1646, 29), (1646, 19), (1, 0), (1, 0)],
          ![(1660, 39), (1646, 29), (1646, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1647, 31), (1646, 21), (1646, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1646, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1039, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1039, 44), (1535, 44), (1069, 38)],
          ![(1025, 44), (1025, 44), (1039, 44), (1535, 44), (1069, 38), (1660, 29), (1646, 19)],
          ![(1039, 44), (1535, 44), (1069, 38), (1660, 29), (1646, 19), (1, 0), (1, 0)],
          ![(1069, 38), (1660, 29), (1646, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1675, 31), (1647, 21), (1646, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1646, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1039, 34), (1535, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1039, 34), (1535, 34), (1069, 28), (1660, 19)],
          ![(1025, 34), (1039, 34), (1535, 34), (1069, 28), (1660, 19), (1, 0), (1, 0)],
          ![(1535, 34), (1069, 28), (1660, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1346, 30), (1675, 21), (1647, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1650, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1039, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1039, 24), (1535, 24), (1069, 18)],
          ![(1025, 24), (1025, 24), (1039, 24), (1535, 24), (1069, 18), (1, 0), (1, 0)],
          ![(1039, 24), (1535, 24), (1069, 18), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1267, 24), (1346, 20), (1675, 11), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1763, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1025, 54), (1046, 54), (1842, 54)],
          ![(1025, 54), (1025, 54), (1025, 54), (1046, 54), (1840, 54), (1132, 47), (1909, 38)],
          ![(1025, 54), (1046, 54), (1840, 54), (1132, 47), (1909, 38), (1898, 28), (1898, 18)],
          ![(1840, 54), (1132, 47), (1909, 38), (1898, 28), (1898, 18), (1, 0), (1, 0)],
          ![(1909, 38), (1898, 28), (1898, 18), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1899, 30), (1898, 20), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1898, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1027, 44), (1100, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1027, 44), (1100, 44), (1198, 42), (1460, 34)],
          ![(1025, 44), (1027, 44), (1100, 44), (1198, 42), (1460, 34), (1387, 24), (1384, 14)],
          ![(1100, 44), (1198, 42), (1460, 34), (1387, 24), (1384, 14), (1, 0), (1, 0)],
          ![(1460, 34), (1387, 24), (1384, 14), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1389, 26), (1384, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1033, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1033, 34), (1302, 34), (1649, 30)],
          ![(1025, 34), (1025, 34), (1033, 34), (1302, 34), (1649, 30), (1080, 20), (1, 0)],
          ![(1033, 34), (1302, 34), (1649, 30), (1080, 20), (1, 0), (1, 0), (1, 0)],
          ![(1649, 30), (1080, 20), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1096, 22), (1064, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1051, 24), (1025, 23)],
          ![(1025, 24), (1025, 24), (1025, 24), (1051, 24), (1025, 23), (1629, 17), (1, 0)],
          ![(1025, 24), (1051, 24), (1025, 23), (1629, 17), (1, 0), (1, 0), (1, 0)],
          ![(1025, 23), (1629, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1866, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![![(1025, 54), (1025, 54), (1025, 54), (1025, 54), (1025, 54), (1056, 54), (1125, 53)],
          ![(1025, 54), (1025, 54), (1025, 54), (1056, 54), (1124, 53), (1077, 46), (1906, 37)],
          ![(1025, 54), (1056, 54), (1124, 53), (1076, 46), (1906, 37), (1898, 27), (1898, 17)],
          ![(1124, 53), (1076, 46), (1906, 37), (1898, 27), (1898, 17), (1, 0), (1, 0)],
          ![(1906, 37), (1898, 27), (1898, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1899, 29), (1898, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1898, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 44), (1025, 44), (1025, 44), (1025, 44), (1025, 44), (1028, 44), (1132, 44)],
          ![(1025, 44), (1025, 44), (1025, 44), (1028, 44), (1132, 44), (1790, 42), (1438, 33)],
          ![(1025, 44), (1028, 44), (1132, 44), (1790, 42), (1437, 33), (1386, 23), (1384, 13)],
          ![(1132, 44), (1790, 42), (1437, 33), (1386, 23), (1384, 13), (1, 0), (1, 0)],
          ![(1437, 33), (1386, 23), (1384, 13), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1388, 25), (1384, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1025, 34), (1036, 34)],
          ![(1025, 34), (1025, 34), (1025, 34), (1025, 34), (1036, 34), (1427, 34), (1464, 29)],
          ![(1025, 34), (1025, 34), (1036, 34), (1427, 34), (1464, 29), (1075, 19), (1, 0)],
          ![(1036, 34), (1427, 34), (1464, 29), (1075, 19), (1, 0), (1, 0), (1, 0)],
          ![(1464, 29), (1075, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1086, 21), (1064, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1025, 24), (1026, 24)],
          ![(1025, 24), (1025, 24), (1025, 24), (1025, 24), (1026, 24), (1062, 24), (1289, 23)],
          ![(1025, 24), (1025, 24), (1026, 24), (1062, 24), (1289, 23), (1563, 16), (1, 0)],
          ![(1026, 24), (1062, 24), (1289, 23), (1563, 16), (1, 0), (1, 0), (1, 0)],
          ![(1289, 23), (1563, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1725, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.entries

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.upper : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 7 → Fin 7 → ENNReal :=
fun p l k mode i j =>
  leanSphincs.QuantumGame.Parallel.Certificate.dyad (leanSphincs.QuantumGame.Multi.Qrpm.entries p l k mode i j).1
    (leanSphincs.QuantumGame.Multi.Qrpm.entries p l k mode i j).2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.upper

/--
info: def leanSphincs.QuantumEstimates.multiRpmScanTerm : leanSphincs.QuantumGame.Multi.Qrpm.Mode →
  ℕ → ℕ → leanSphincs.Spec.Profile → ENNReal :=
fun mode P q x =>
  match x with
  | leanSphincs.Spec.Profile.standard => ↑(leanSphincs.QuantumGame.Multi.Qrpm.c2 mode) * ↑P * ↑q * 2 ^ 20
  | leanSphincs.Spec.Profile.automated => ↑(leanSphincs.QuantumGame.Multi.Qrpm.c2 mode) * ↑P * ↑q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumEstimates.multiRpmScanTerm

/-! ## The kernel checks every proof
The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
