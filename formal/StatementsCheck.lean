import leanSphincs

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of one of the two keys is not the
one written here. `#check` and `#print` do not show instance arguments (the key): the `example`s write it.
-/

/-! ## The headline theorems -/

/--
info: leanSphincs.unforgeabilityStandardUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 1 [({leanSphincs.Model.QueryKind.signTarget}, 340000)]
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityStandardUsers

/--
info: leanSphincs.unforgeabilityAutomatedUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 1 [({leanSphincs.Model.QueryKind.signTarget}, 32610000)]
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityAutomatedUsers

/--
info: leanSphincs.multiUserUnforgeabilityStandardUsers : ∀ (k : ℕ),
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ k)
    [({leanSphincs.Model.QueryKind.signTarget}, 340000)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.keygen, leanSphincs.Model.QueryKind.signer,
      leanSphincs.Model.QueryKind.verifier}
    (143 - k)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityStandardUsers

/--
info: leanSphincs.multiUserUnforgeabilityAutomatedUsers : ∀ (k : ℕ),
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ k)
    [({leanSphincs.Model.QueryKind.signTarget}, 32610000)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.keygen, leanSphincs.Model.QueryKind.signer,
      leanSphincs.Model.QueryKind.verifier}
    (143 - k)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityAutomatedUsers

/--
info: leanSphincs.multiUserUnforgeabilityStandardSignMode : leanSphincs.Model.StronglyUnforgeable
    (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 10)
    [({leanSphincs.Model.QueryKind.signTarget}, 340000)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 138 ∧
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 20)
      [({leanSphincs.Model.QueryKind.signTarget}, 340000)]
      {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 134 ∧
    leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 30)
        [({leanSphincs.Model.QueryKind.signTarget}, 340000)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier}
        130 ∧
      leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 40)
        [({leanSphincs.Model.QueryKind.signTarget}, 340000)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 126
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityStandardSignMode

/--
info: leanSphincs.multiUserUnforgeabilityAutomatedSignMode : leanSphincs.Model.StronglyUnforgeable
    (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 10)
    [({leanSphincs.Model.QueryKind.signTarget}, 32610000)]
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 139 ∧
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 20)
      [({leanSphincs.Model.QueryKind.signTarget}, 32610000)]
      {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 136 ∧
    leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 30)
        [({leanSphincs.Model.QueryKind.signTarget}, 32610000)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier}
        133 ∧
      leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 40)
        [({leanSphincs.Model.QueryKind.signTarget}, 32610000)]
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.sign, leanSphincs.Model.QueryKind.verifier} 130
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/--
info: leanSphincs.fixedCostsStandardUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 565258 829
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsStandardUsers

/--
info: leanSphincs.fixedCostsAutomatedUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 144703488 829
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsAutomatedUsers

/--
info: leanSphincs.signingCostStandardUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 340000 289468 fun q => (↑q + 1) * 2⁻¹ ^ 144
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostStandardUsers

/--
info: leanSphincs.signingCostAutomatedUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 32610000 297222 fun q => (↑q + 1) * 2⁻¹ ^ 144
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

/-! ## Single-user security against quantum adversaries -/

/--
info: @leanSphincs.qromUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
      leanSphincs.QuantumGame.quantumHashes (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.standard)
      340000 (leanSphincs.QuantumGame.Curves.Qrom.curve leanSphincs.Spec.Profile.standard)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromUnforgeabilityStandard

/--
info: @leanSphincs.qromUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
      leanSphincs.QuantumGame.quantumHashes (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.automated)
      32610000 (leanSphincs.QuantumGame.Curves.Qrom.curve leanSphincs.Spec.Profile.automated)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromUnforgeabilityAutomated

/--
info: leanSphincs.romWin_le : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ}
  {a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)},
  leanSphincs.QuantumGame.Bounded a q p.limit →
    leanSphincs.QuantumGame.romWin p a ≤ leanSphincs.QuantumGame.Curves.Qrom.curve p q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romWin_le

/--
info: leanSphincs.romWin_half : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀ {a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)},
      leanSphincs.QuantumGame.Bounded a q p.limit → leanSphincs.QuantumGame.romWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romWin_half

/--
info: leanSphincs.romChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ}
  {a :
    leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address},
  leanSphincs.QuantumGame.Bounded a q p.limit →
    leanSphincs.QuantumGame.Choice.romChoiceWin p a ≤ leanSphincs.QuantumGame.Curves.Qrom.curve p (2 * q)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romChoiceWin_le

/--
info: leanSphincs.romChoiceWin_half : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address},
      leanSphincs.QuantumGame.Bounded a q p.limit → leanSphincs.QuantumGame.Choice.romChoiceWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romChoiceWin_half

/--
info: leanSphincs.qrpmUnforgeabilityStandard : leanSphincs.QuantumGame.Secure
  (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld) leanSphincs.QuantumGame.quantumPermutation
  (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 340000
  (leanSphincs.QuantumGame.Curves.Qrpm.curve leanSphincs.Spec.Profile.standard)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmUnforgeabilityStandard

/--
info: leanSphincs.qrpmUnforgeabilityAutomated : leanSphincs.QuantumGame.Secure
  (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld) leanSphincs.QuantumGame.quantumPermutation
  (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 32610000
  (leanSphincs.QuantumGame.Curves.Qrpm.curve leanSphincs.Spec.Profile.automated)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmUnforgeabilityAutomated

/--
info: leanSphincs.permutationWin_le : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ}
  {a :
    leanSphincs.QuantumGame.Adversary
      (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))},
  leanSphincs.QuantumGame.Bounded a q p.limit →
    leanSphincs.QuantumGame.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
      leanSphincs.QuantumGame.Curves.Qrpm.curve p q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.permutationWin_le

/--
info: leanSphincs.permutationWin_half : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary
          (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))},
      leanSphincs.QuantumGame.Bounded a q p.limit →
        leanSphincs.QuantumGame.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.permutationWin_half

/--
info: leanSphincs.rpmChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ}
  {a :
    leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)},
  leanSphincs.QuantumGame.Bounded a q p.limit →
    leanSphincs.QuantumGame.Choice.rpmChoiceWin p a ≤ leanSphincs.QuantumGame.Curves.Qrpm.curve p (2 * q)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmChoiceWin_le

/--
info: leanSphincs.rpmChoiceWin_half : ∀ (p : leanSphincs.Spec.Profile) {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)},
      leanSphincs.QuantumGame.Bounded a q p.limit → leanSphincs.QuantumGame.Choice.rpmChoiceWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmChoiceWin_half

/--
info: leanSphincs.rpmMeasuredUnforgeabilityStandard : leanSphincs.QuantumGame.Secure
  (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld) leanSphincs.QuantumGame.classicalPermutation
  (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 340000 fun q => ↑(q + 829) * 2⁻¹ ^ 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmMeasuredUnforgeabilityStandard

/--
info: leanSphincs.rpmMeasuredUnforgeabilityAutomated : leanSphincs.QuantumGame.Secure
  (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld) leanSphincs.QuantumGame.classicalPermutation
  (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 32610000 fun q => ↑(q + 829) * 2⁻¹ ^ 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmMeasuredUnforgeabilityAutomated

/--
info: @leanSphincs.romWin_standard_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀ {a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)},
      leanSphincs.QuantumGame.Bounded a q 340000 →
        leanSphincs.QuantumGame.romWin leanSphincs.Spec.Profile.standard a ≤ 797 / 2 ^ 20
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romWin_standard_le

/--
info: @leanSphincs.romChoiceWin_standard_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address},
      leanSphincs.QuantumGame.Bounded a q 340000 →
        leanSphincs.QuantumGame.Choice.romChoiceWin leanSphincs.Spec.Profile.standard a ≤ 794 / 2 ^ 18
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romChoiceWin_standard_le

/--
info: @leanSphincs.romWin_automated_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀ {a : leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)},
      leanSphincs.QuantumGame.Bounded a q 32610000 →
        leanSphincs.QuantumGame.romWin leanSphincs.Spec.Profile.automated a ≤ 788 / 2 ^ 20
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romWin_automated_le

/--
info: @leanSphincs.romChoiceWin_automated_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address},
      leanSphincs.QuantumGame.Bounded a q 32610000 →
        leanSphincs.QuantumGame.Choice.romChoiceWin leanSphincs.Spec.Profile.automated a ≤ 787 / 2 ^ 18
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.romChoiceWin_automated_le

/--
info: @leanSphincs.permutationWin_standard_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary
          (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))},
      leanSphincs.QuantumGame.Bounded a q 340000 →
        leanSphincs.QuantumGame.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv
            leanSphincs.Spec.Profile.standard a ≤
          519 / 2 ^ 13
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.permutationWin_standard_le

/--
info: @leanSphincs.rpmChoiceWin_standard_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)},
      leanSphincs.QuantumGame.Bounded a q 340000 →
        leanSphincs.QuantumGame.Choice.rpmChoiceWin leanSphincs.Spec.Profile.standard a ≤ 517 / 2 ^ 11
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmChoiceWin_standard_le

/--
info: @leanSphincs.permutationWin_automated_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary
          (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z))},
      leanSphincs.QuantumGame.Bounded a q 32610000 →
        leanSphincs.QuantumGame.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv
            leanSphincs.Spec.Profile.automated a ≤
          597 / 2 ^ 13
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.permutationWin_automated_le

/--
info: @leanSphincs.rpmChoiceWin_automated_le : ∀ {q : ℕ},
  q ≤ 2 ^ 64 →
    ∀
      {a :
        leanSphincs.QuantumGame.Adversary fun x =>
          leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)},
      leanSphincs.QuantumGame.Bounded a q 32610000 →
        leanSphincs.QuantumGame.Choice.rpmChoiceWin leanSphincs.Spec.Profile.automated a ≤ 597 / 2 ^ 11
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.rpmChoiceWin_automated_le

/-! ## Parallel-depth QROM security -/

/--
info: @leanSphincs.parallelSecure_one : ∀ {I Ω : Type} {R : I → Quantum.QReg} (μ : leanSphincs.QuantumGame.Distribution Ω)
  (A : Ω → leanSphincs.QuantumGame.Action R) (h : Ω → leanSphincs.QuantumGame.Honest) (s : ℕ) (bound : ℕ → ENNReal),
  leanSphincs.QuantumGame.Parallel.Secure 1 R μ (fun w => leanSphincs.QuantumGame.Parallel.oracle 1 (A w)) h s bound ↔
    leanSphincs.QuantumGame.Secure μ (fun w => leanSphincs.QuantumGame.unitaryOracle (A w)) h s bound
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelSecure_one

/--
info: @leanSphincs.parallelRomAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 (leanSphincs.QuantumGame.romReg D)),
  leanSphincs.QuantumGame.Parallel.romAt enc p a =
    leanSphincs.QuantumGame.romAt enc p (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomAt_one

/--
info: @leanSphincs.parallelRomChoiceAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 (leanSphincs.QuantumGame.Parallel.choiceReg D)),
  leanSphincs.QuantumGame.Parallel.romChoiceAt enc p a =
    leanSphincs.QuantumGame.Choice.romChoiceAt enc p (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoiceAt_one

/--
info: @leanSphincs.qromParallelChoiceUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {P : ℕ},
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.Parallel.choiceReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.choiceHashes P) (leanSphincs.QuantumGame.hashHonest enc p) p.limit
        (leanSphincs.QuantumGame.Parallel.curve p P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromParallelChoiceUnforgeability

/--
info: @leanSphincs.qromParallelUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {P : ℕ},
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.romReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.hashes P) (leanSphincs.QuantumGame.hashHonest enc p) p.limit
        (leanSphincs.QuantumGame.Parallel.curve p P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromParallelUnforgeability

/--
info: @leanSphincs.qromParallelUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P : ℕ},
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.romReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.hashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.standard) 340000
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.standard P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromParallelUnforgeabilityStandard

/--
info: @leanSphincs.qromParallelUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P : ℕ},
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.romReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.hashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.automated) 32610000
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.automated P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromParallelUnforgeabilityAutomated

/--
info: @leanSphincs.qromParallelChoiceUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P : ℕ},
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.Parallel.choiceReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.choiceHashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.standard) 340000
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.standard P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromParallelChoiceUnforgeabilityStandard

/--
info: @leanSphincs.qromParallelChoiceUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P : ℕ},
      leanSphincs.QuantumGame.Parallel.Secure P (leanSphincs.QuantumGame.Parallel.choiceReg D)
        (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.HashWorld D))
        (leanSphincs.QuantumGame.Parallel.choiceHashes P)
        (leanSphincs.QuantumGame.hashHonest enc leanSphincs.Spec.Profile.automated) 32610000
        (leanSphincs.QuantumGame.Parallel.curve leanSphincs.Spec.Profile.automated P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromParallelChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.parallelRomAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {P q : ℕ}
      {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)},
      leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
        leanSphincs.QuantumGame.Parallel.romAt enc p a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomAt_le

/--
info: @leanSphincs.parallelRomChoiceAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {P q : ℕ}
      {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
      leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
        leanSphincs.QuantumGame.Parallel.romChoiceAt enc p a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoiceAt_le

/--
info: leanSphincs.parallelRomWin_le : ∀ (p : leanSphincs.Spec.Profile) {P q : ℕ}
  {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)},
  leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
    leanSphincs.QuantumGame.Parallel.romWin p a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomWin_le

/--
info: leanSphincs.parallelRomChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) {P q : ℕ}
  {a :
    leanSphincs.QuantumGame.Parallel.Adversary P
      (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address)},
  leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
    leanSphincs.QuantumGame.Parallel.romChoiceWin p a ≤ leanSphincs.QuantumGame.Parallel.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoiceWin_le

/--
info: @leanSphincs.parallelRom_standard_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P q : ℕ} {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)},
      leanSphincs.QuantumGame.Parallel.Bounded a q 340000 →
        leanSphincs.QuantumGame.Parallel.romAt enc leanSphincs.Spec.Profile.standard a ≤
          79 * ↑P * ↑q ^ 2 / 2 ^ 144 + 3 * ↑P * ↑q * 2 ^ 17 / 2 ^ 144 + 2⁻¹ ^ 84
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRom_standard_closed

/--
info: @leanSphincs.parallelRom_automated_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P q : ℕ} {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)},
      leanSphincs.QuantumGame.Parallel.Bounded a q 32610000 →
        leanSphincs.QuantumGame.Parallel.romAt enc leanSphincs.Spec.Profile.automated a ≤
          99 * ↑P * ↑q ^ 2 / 2 ^ 144 + 3 * ↑P * ↑q / 2 ^ 144 + 2⁻¹ ^ 78
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRom_automated_closed

/--
info: @leanSphincs.parallelRomChoice_standard_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P q : ℕ} {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
      leanSphincs.QuantumGame.Parallel.Bounded a q 340000 →
        leanSphincs.QuantumGame.Parallel.romChoiceAt enc leanSphincs.Spec.Profile.standard a ≤
          79 * ↑P * ↑q ^ 2 / 2 ^ 144 + 3 * ↑P * ↑q * 2 ^ 17 / 2 ^ 144 + 2⁻¹ ^ 84
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoice_standard_closed

/--
info: @leanSphincs.parallelRomChoice_automated_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {P q : ℕ} {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
      leanSphincs.QuantumGame.Parallel.Bounded a q 32610000 →
        leanSphincs.QuantumGame.Parallel.romChoiceAt enc leanSphincs.Spec.Profile.automated a ≤
          99 * ↑P * ↑q ^ 2 / 2 ^ 144 + 3 * ↑P * ↑q / 2 ^ 144 + 2⁻¹ ^ 78
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoice_automated_closed

/--
info: @leanSphincs.parallelRom_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7) {P q : ℕ},
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Parallel.depth i →
          ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)},
            leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
              leanSphincs.QuantumGame.Parallel.romAt enc p a ≤ leanSphincs.QuantumGame.Parallel.upper p i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRom_grid

/--
info: @leanSphincs.parallelRomChoice_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7) {P q : ℕ},
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Parallel.depth i →
          ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
            leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
              leanSphincs.QuantumGame.Parallel.romChoiceAt enc p a ≤ leanSphincs.QuantumGame.Parallel.upper p i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoice_grid

/--
info: @leanSphincs.parallelRom_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) {P q : ℕ},
      q ≤ leanSphincs.QuantumGame.Parallel.depth i →
        P * q ≤ leanSphincs.QuantumGame.Parallel.work p i →
          ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)},
            leanSphincs.QuantumGame.Parallel.Bounded a q p.limit → leanSphincs.QuantumGame.Parallel.romAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRom_work_half

/--
info: @leanSphincs.parallelRomChoice_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6) {P q : ℕ},
      q ≤ leanSphincs.QuantumGame.Parallel.depth i →
        P * q ≤ leanSphincs.QuantumGame.Parallel.work p i →
          ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
            leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
              leanSphincs.QuantumGame.Parallel.romChoiceAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoice_work_half

/--
info: @leanSphincs.parallelRom_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {P q : ℕ},
      q ≤ 2 ^ 40 →
        P * q ≤ 2 ^ 97 →
          ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.romReg D)},
            leanSphincs.QuantumGame.Parallel.Bounded a q p.limit → leanSphincs.QuantumGame.Parallel.romAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRom_depth40_half

/--
info: @leanSphincs.parallelRomChoice_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {P q : ℕ},
      q ≤ 2 ^ 40 →
        P * q ≤ 2 ^ 97 →
          ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
            leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
              leanSphincs.QuantumGame.Parallel.romChoiceAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRomChoice_depth40_half

/--
info: leanSphincs.parallelWidth_boundary : ∀ (p : leanSphincs.Spec.Profile) (i : Fin 6),
  leanSphincs.QuantumGame.Parallel.raw p (leanSphincs.QuantumGame.Parallel.lastWidth p i)
        (leanSphincs.QuantumGame.Parallel.depth i) ≤
      2⁻¹ ∧
    2⁻¹ <
      leanSphincs.QuantumGame.Parallel.raw p (leanSphincs.QuantumGame.Parallel.lastWidth p i + 1)
        (leanSphincs.QuantumGame.Parallel.depth i)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelWidth_boundary

/-! ### Parallel-depth QRPM theorems -/

/--
info: leanSphincs.parallelPermutationWin_one : ∀ (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a =
    leanSphincs.QuantumGame.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p
      (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_one

/--
info: leanSphincs.parallelRpmChoiceWin_one : ∀ (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Parallel.Adversary 1 leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Parallel.rpmChoiceWin p a =
    leanSphincs.QuantumGame.Choice.rpmChoiceWin p (leanSphincs.QuantumGame.Parallel.toScalar a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_one

/--
info: leanSphincs.parallelQrpmSecure_one : ∀ (p : leanSphincs.Spec.Profile) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Parallel.Secure 1 leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.permutations 1) (leanSphincs.QuantumGame.permHonest p) p.limit b ↔
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      leanSphincs.QuantumGame.quantumPermutation (leanSphincs.QuantumGame.permHonest p) p.limit b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmSecure_one

/--
info: leanSphincs.parallelQrpmChoiceSecure_one : ∀ (p : leanSphincs.Spec.Profile) (b : ℕ → ENNReal),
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
#check @leanSphincs.parallelQrpmChoiceSecure_one

/--
info: leanSphincs.parallelQrpmUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P) (leanSphincs.QuantumGame.permHonest p) p.limit
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve p P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmUnforgeability

/--
info: leanSphincs.parallelQrpmChoiceUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P) (leanSphincs.QuantumGame.permHonest p) p.limit
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve p (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmChoiceUnforgeability

/--
info: leanSphincs.parallelQrpmUnforgeabilityStandard : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 340000
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.standard P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmUnforgeabilityStandard

/--
info: leanSphincs.parallelQrpmUnforgeabilityAutomated : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.permutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 32610000
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.automated P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmUnforgeabilityAutomated

/--
info: leanSphincs.parallelQrpmChoiceUnforgeabilityStandard : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.standard) 340000
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.standard (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmChoiceUnforgeabilityStandard

/--
info: leanSphincs.parallelQrpmChoiceUnforgeabilityAutomated : ∀ (P : ℕ),
  leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
    (leanSphincs.QuantumGame.Parallel.choicePermutations P)
    (leanSphincs.QuantumGame.permHonest leanSphincs.Spec.Profile.automated) 32610000
    (leanSphincs.QuantumGame.Parallel.Qrpm.curve leanSphincs.Spec.Profile.automated (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelQrpmChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.parallelRpmWin_eq : ∀ {P : ℕ} (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Parallel.rpmWin p a =
    leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmWin_eq

/--
info: @leanSphincs.parallelPermutationWin_le : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm},
  leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
    leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
      leanSphincs.QuantumGame.Parallel.Qrpm.curve p P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_le

/--
info: @leanSphincs.parallelRpmChoiceWin_le : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC},
  leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
    leanSphincs.QuantumGame.Parallel.rpmChoiceWin p a ≤ leanSphincs.QuantumGame.Parallel.Qrpm.curve p (2 * P) q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_le

/--
info: @leanSphincs.parallelPermutationWin_standard_closed : ∀ {P q : ℕ}
  {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm},
  leanSphincs.QuantumGame.Parallel.Bounded a q 340000 →
    leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv
        leanSphincs.Spec.Profile.standard a ≤
      (2883 * ↑P * ↑q ^ 2 + 867 * ↑P * ↑q * 2 ^ 17) / 2 ^ 144 + 3 / 2 ^ 52
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_standard_closed

/--
info: @leanSphincs.parallelPermutationWin_automated_closed : ∀ {P q : ℕ}
  {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm},
  leanSphincs.QuantumGame.Parallel.Bounded a q 32610000 →
    leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv
        leanSphincs.Spec.Profile.automated a ≤
      (3675 * ↑P * ↑q ^ 2 + 867 * ↑P * ↑q) / 2 ^ 144 + 3 / 2 ^ 46
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_automated_closed

/--
info: @leanSphincs.parallelRpmChoiceWin_standard_closed : ∀ {P q : ℕ}
  {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC},
  leanSphincs.QuantumGame.Parallel.Bounded a q 340000 →
    leanSphincs.QuantumGame.Parallel.rpmChoiceWin leanSphincs.Spec.Profile.standard a ≤
      (5766 * ↑P * ↑q ^ 2 + 1734 * ↑P * ↑q * 2 ^ 17) / 2 ^ 144 + 3 / 2 ^ 52
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_standard_closed

/--
info: @leanSphincs.parallelRpmChoiceWin_automated_closed : ∀ {P q : ℕ}
  {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC},
  leanSphincs.QuantumGame.Parallel.Bounded a q 32610000 →
    leanSphincs.QuantumGame.Parallel.rpmChoiceWin leanSphincs.Spec.Profile.automated a ≤
      (7350 * ↑P * ↑q ^ 2 + 1734 * ↑P * ↑q) / 2 ^ 144 + 3 / 2 ^ 46
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_automated_closed

/--
info: @leanSphincs.parallelPermutationWin_grid : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7),
  P ≤ leanSphincs.QuantumGame.Parallel.width j →
    q ≤ leanSphincs.QuantumGame.Parallel.depth i →
      ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm},
        leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
          leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
            leanSphincs.QuantumGame.Parallel.Qrpm.upper p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_grid

/--
info: @leanSphincs.parallelRpmChoiceWin_grid : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile) (i : Fin 6) (j : Fin 7),
  P ≤ leanSphincs.QuantumGame.Parallel.width j →
    q ≤ leanSphincs.QuantumGame.Parallel.depth i →
      ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC},
        leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
          leanSphincs.QuantumGame.Parallel.rpmChoiceWin p a ≤
            leanSphincs.QuantumGame.Parallel.Qrpm.upper p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_grid

/--
info: leanSphincs.parallelRpmWidth_boundary : ∀ (p : leanSphincs.Spec.Profile)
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
#check @leanSphincs.parallelRpmWidth_boundary

/--
info: @leanSphincs.parallelPermutationWin_work_half : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile) (i : Fin 6),
  q ≤ leanSphincs.QuantumGame.Parallel.depth i →
    P * q ≤ leanSphincs.QuantumGame.Parallel.Qrpm.work p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i →
      ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm},
        leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
          leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_work_half

/--
info: @leanSphincs.parallelRpmChoiceWin_work_half : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile) (i : Fin 6),
  q ≤ leanSphincs.QuantumGame.Parallel.depth i →
    P * q ≤ leanSphincs.QuantumGame.Parallel.Qrpm.work p leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i →
      ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC},
        leanSphincs.QuantumGame.Parallel.Bounded a q p.limit → leanSphincs.QuantumGame.Parallel.rpmChoiceWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_work_half

/--
info: @leanSphincs.parallelPermutationWin_depth40_half : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile),
  q ≤ 2 ^ 40 →
    P * q ≤ 2 ^ 92 →
      ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.Rpm},
        leanSphincs.QuantumGame.Parallel.Bounded a q p.limit →
          leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelPermutationWin_depth40_half

/--
info: @leanSphincs.parallelRpmChoiceWin_depth40_half : ∀ {P q : ℕ} (p : leanSphincs.Spec.Profile),
  q ≤ 2 ^ 40 →
    P * q ≤ 2 ^ 91 →
      ∀ {a : leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC},
        leanSphincs.QuantumGame.Parallel.Bounded a q p.limit → leanSphincs.QuantumGame.Parallel.rpmChoiceWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.parallelRpmChoiceWin_depth40_half

/-! The scheme of the security and correctness theorems is the one of `Scheme/Spec.lean`. -/

example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).generateKeys = fun seed ↦ leanSphincs.Spec.keygen seed.toList p.b := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).sign = fun sk m ↦ leanSphincs.Spec.sign sk m.toList := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).verify = fun pk m signature ↦ leanSphincs.Spec.verify pk m.toList signature := rfl
example : leanSphincs.Spec.Profile.standard.b = 10 ∧ leanSphincs.Spec.Profile.automated.b = 18 := ⟨rfl, rfl⟩

/-- Signing: for a message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and at most
the signature limit of signing requests, the signer returns a signature within that many permutation
calls, except with probability `(q + 1) · 2^-144`. -/
example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
    (maxSignings := 340000) (calls := 289468) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 144) :=
  leanSphincs.signingCostStandardUsers

example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
    (maxSignings := 32610000) (calls := 297222) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 144) :=
  leanSphincs.signingCostAutomatedUsers

/-! ## Multi-user parallel-depth QROM security -/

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
  leanSphincs.QuantumGame.Multi.Secure 1 1 R μ (fun w => leanSphincs.QuantumGame.Parallel.oracle 1 (A w))
      (fun w x => h w) B s f ↔
    leanSphincs.QuantumGame.Secure μ (fun w => leanSphincs.QuantumGame.unitaryOracle (A w)) h (min B s) f
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiSecure_one_one

/--
info: @leanSphincs.multiRomAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile) {P : ℕ}
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P (leanSphincs.QuantumGame.romReg D)),
  leanSphincs.QuantumGame.Multi.romAt enc p a =
    leanSphincs.QuantumGame.Parallel.romAt enc p (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomAt_one

/--
info: @leanSphincs.multiRomChoiceAt_one : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D) (p : leanSphincs.Spec.Profile) {P : ℕ}
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P (leanSphincs.QuantumGame.Parallel.choiceReg D)),
  leanSphincs.QuantumGame.Multi.romChoiceAt enc p a =
    leanSphincs.QuantumGame.Parallel.romChoiceAt enc p (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoiceAt_one

/--
info: @leanSphincs.qromMultiUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.romReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.hashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) B p.limit
            (leanSphincs.QuantumGame.Multi.curve p n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiUnforgeability

/--
info: @leanSphincs.qromMultiUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.romReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.hashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.standard) B 340000
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.standard n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiUnforgeabilityStandard

/--
info: @leanSphincs.qromMultiUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.romReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.hashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.automated) B 32610000
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.automated n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiUnforgeabilityAutomated

/--
info: @leanSphincs.qromMultiChoiceUnforgeability : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.choiceHashes P) (leanSphincs.QuantumGame.Multi.hashHonest enc p) B p.limit
            (leanSphincs.QuantumGame.Multi.curve p n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiChoiceUnforgeability

/--
info: @leanSphincs.qromMultiChoiceUnforgeabilityStandard : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.choiceHashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.standard) B 340000
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.standard n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiChoiceUnforgeabilityStandard

/--
info: @leanSphincs.qromMultiChoiceUnforgeabilityAutomated : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ {n : ℕ},
      0 < n →
        ∀ (B P : ℕ),
          leanSphincs.QuantumGame.Multi.Secure n P (leanSphincs.QuantumGame.Parallel.choiceReg D)
            (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.HashWorld n D))
            (leanSphincs.QuantumGame.Multi.choiceHashes P)
            (leanSphincs.QuantumGame.Multi.hashHonest enc leanSphincs.Spec.Profile.automated) B 32610000
            (leanSphincs.QuantumGame.Multi.curve leanSphincs.Spec.Profile.automated n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qromMultiChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.multiRomAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {n B P q : ℕ},
      0 < n →
        ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)},
          leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
            leanSphincs.QuantumGame.Multi.romAt enc p a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomAt_le

/--
info: @leanSphincs.multiRomAt_forecast : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {n B P q : ℕ},
      0 < n →
        ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)},
          leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
            leanSphincs.QuantumGame.Multi.romAt enc p a ≤
              min 1 (leanSphincs.QuantumGame.Multi.rawAt p n B P q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomAt_forecast

/--
info: leanSphincs.multiRomWin_le : ∀ (p : leanSphincs.Spec.Profile) {n B P q : ℕ},
  0 < n →
    ∀
      {a :
        leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address)},
      leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
        leanSphincs.QuantumGame.Multi.romWin p a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomWin_le

/--
info: @leanSphincs.multiRom_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.romAt enc p a ≤
                min 1
                  (↑(leanSphincs.QuantumGame.Multi.c1 p l k * P * q ^ 2) / 2 ^ 144 +
                      ↑(3 * P * q * leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 144 +
                    (2 ^ leanSphincs.QuantumGame.Multi.floorBits p l k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRom_closed

/--
info: @leanSphincs.multiRom_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7)
      {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          P ≤ leanSphincs.QuantumGame.Parallel.width j →
            q ≤ leanSphincs.QuantumGame.Parallel.depth i →
              ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)},
                leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
                  leanSphincs.QuantumGame.Multi.romAt enc p a ≤ leanSphincs.QuantumGame.Multi.upper p l k i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRom_grid

/--
info: @leanSphincs.multiRom_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          q ≤ leanSphincs.QuantumGame.Parallel.depth i →
            P * q ≤ leanSphincs.QuantumGame.Multi.work p l k i →
              ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)},
                leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
                  leanSphincs.QuantumGame.Multi.romAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRom_work_half

/--
info: @leanSphincs.multiRom_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) {n P q : ℕ},
      0 < n →
        n ≤ 2 ^ 40 →
          q ≤ 2 ^ 40 →
            (P * q ≤ if l = leanSphincs.QuantumGame.Multi.Policy.shared then 2 ^ 97 else 2 ^ 83) →
              ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.romReg D)},
                leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
                  leanSphincs.QuantumGame.Multi.romAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRom_depth40_half

/--
info: @leanSphincs.multiRomChoiceAt_le : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {n B P q : ℕ},
      0 < n →
        ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
          leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
            leanSphincs.QuantumGame.Multi.romChoiceAt enc p a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoiceAt_le

/--
info: @leanSphincs.multiRomChoiceAt_forecast : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) {n B P q : ℕ},
      0 < n →
        ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
          leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
            leanSphincs.QuantumGame.Multi.romChoiceAt enc p a ≤
              min 1 (leanSphincs.QuantumGame.Multi.rawAt p n B P q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoiceAt_forecast

/--
info: leanSphincs.multiRomChoiceWin_le : ∀ (p : leanSphincs.Spec.Profile) {n B P q : ℕ},
  0 < n →
    ∀
      {a :
        leanSphincs.QuantumGame.Multi.Adversary n P
          (leanSphincs.QuantumGame.Parallel.choiceReg leanSphincs.QuantumBridge.Address)},
      leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
        leanSphincs.QuantumGame.Multi.romChoiceWin p a ≤ leanSphincs.QuantumGame.Multi.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoiceWin_le

/--
info: @leanSphincs.multiRomChoice_closed : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.romChoiceAt enc p a ≤
                min 1
                  (↑(leanSphincs.QuantumGame.Multi.c1 p l k * P * q ^ 2) / 2 ^ 144 +
                      ↑(3 * P * q * leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 144 +
                    (2 ^ leanSphincs.QuantumGame.Multi.floorBits p l k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoice_closed

/--
info: @leanSphincs.multiRomChoice_grid : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7)
      {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          P ≤ leanSphincs.QuantumGame.Parallel.width j →
            q ≤ leanSphincs.QuantumGame.Parallel.depth i →
              ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
                leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
                  leanSphincs.QuantumGame.Multi.romChoiceAt enc p a ≤ leanSphincs.QuantumGame.Multi.upper p l k i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoice_grid

/--
info: @leanSphincs.multiRomChoice_work_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6) {n P q : ℕ},
      0 < n →
        n ≤ leanSphincs.QuantumGame.Multi.users k →
          q ≤ leanSphincs.QuantumGame.Parallel.depth i →
            P * q ≤ leanSphincs.QuantumGame.Multi.work p l k i →
              ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
                leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
                  leanSphincs.QuantumGame.Multi.romChoiceAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoice_work_half

/--
info: @leanSphincs.multiRomChoice_depth40_half : ∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D]
  (enc : leanSphincs.Spec.Bytes → D),
  Set.InjOn enc {m | List.length m ≤ 688} →
    ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy) {n P q : ℕ},
      0 < n →
        n ≤ 2 ^ 40 →
          q ≤ 2 ^ 40 →
            (P * q ≤ if l = leanSphincs.QuantumGame.Multi.Policy.shared then 2 ^ 97 else 2 ^ 83) →
              ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P (leanSphincs.QuantumGame.Parallel.choiceReg D)},
                leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
                  leanSphincs.QuantumGame.Multi.romChoiceAt enc p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRomChoice_depth40_half

/--
info: leanSphincs.multiWidth_boundary : ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy)
  (k : Fin 4) (i : Fin 6),
  have n := leanSphincs.QuantumGame.Multi.users k;
  have B := leanSphincs.QuantumGame.Multi.cap p n l;
  have w := leanSphincs.QuantumGame.Multi.lastWidth p l k i;
  leanSphincs.QuantumGame.Multi.raw p n B w (leanSphincs.QuantumGame.Parallel.depth i) ≤ 2⁻¹ ∧
    2⁻¹ < leanSphincs.QuantumGame.Multi.raw p n B (w + 1) (leanSphincs.QuantumGame.Parallel.depth i)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiWidth_boundary

/-! ## Multi-user parallel-depth QRPM security -/

/--
info: @leanSphincs.multiPermutationWin_one : ∀ {P : ℕ} (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a =
    leanSphincs.QuantumGame.Parallel.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p
      (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_one

/--
info: @leanSphincs.multiRpmChoiceWin_one : ∀ {P : ℕ} (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 P leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Multi.rpmChoiceWin p a =
    leanSphincs.QuantumGame.Parallel.rpmChoiceWin p (leanSphincs.QuantumGame.Multi.toParallel a)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_one

/--
info: leanSphincs.multiQrpmSecure_one : ∀ (p : leanSphincs.Spec.Profile) (P B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 P leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.permutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.permutations P) (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiQrpmSecure_one

/--
info: leanSphincs.multiQrpmChoiceSecure_one : ∀ (p : leanSphincs.Spec.Profile) (P B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 P leanSphincs.QuantumGame.Parallel.RpmC
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.choicePermutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Parallel.Secure P leanSphincs.QuantumGame.Parallel.RpmC
      (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      (leanSphincs.QuantumGame.Parallel.choicePermutations P) (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiQrpmChoiceSecure_one

/--
info: leanSphincs.multiPermutationWin_one_one : ∀ (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 1 leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a =
    leanSphincs.QuantumGame.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p
      (leanSphincs.QuantumGame.Parallel.toScalar (leanSphincs.QuantumGame.Multi.toParallel a))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_one_one

/--
info: leanSphincs.multiRpmChoiceWin_one_one : ∀ (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Multi.Adversary 1 1 leanSphincs.QuantumGame.Parallel.RpmC),
  leanSphincs.QuantumGame.Multi.rpmChoiceWin p a =
    leanSphincs.QuantumGame.Choice.rpmChoiceWin p
      (leanSphincs.QuantumGame.Parallel.toScalar (leanSphincs.QuantumGame.Multi.toParallel a))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_one_one

/--
info: leanSphincs.multiQrpmSecure_one_one : ∀ (p : leanSphincs.Spec.Profile) (B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 1 leanSphincs.QuantumGame.Parallel.Rpm
      (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld 1))
      (leanSphincs.QuantumGame.Multi.permutations 1) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit b ↔
    leanSphincs.QuantumGame.Secure (leanSphincs.QuantumGame.uniform leanSphincs.QuantumGame.PermWorld)
      leanSphincs.QuantumGame.quantumPermutation (leanSphincs.QuantumGame.permHonest p) (min B p.limit) b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiQrpmSecure_one_one

/--
info: leanSphincs.multiQrpmChoiceSecure_one_one : ∀ (p : leanSphincs.Spec.Profile) (B : ℕ) (b : ℕ → ENNReal),
  leanSphincs.QuantumGame.Multi.Secure 1 1 leanSphincs.QuantumGame.Parallel.RpmC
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
#check @leanSphincs.multiQrpmChoiceSecure_one_one

/--
info: leanSphincs.qrpmMultiUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit
    (leanSphincs.QuantumGame.Multi.Qrpm.curve p n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiUnforgeability

/--
info: leanSphincs.qrpmMultiUnforgeabilityStandard : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.standard) B 340000
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.standard n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiUnforgeabilityStandard

/--
info: leanSphincs.qrpmMultiUnforgeabilityAutomated : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.Rpm
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.permutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.automated) B 32610000
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.automated n B P)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiUnforgeabilityAutomated

/--
info: leanSphincs.qrpmMultiChoiceUnforgeability : ∀ (p : leanSphincs.Spec.Profile) (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P) (leanSphincs.QuantumGame.Multi.permHonest p) B p.limit
    (leanSphincs.QuantumGame.Multi.Qrpm.curve p n B (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiChoiceUnforgeability

/--
info: leanSphincs.qrpmMultiChoiceUnforgeabilityStandard : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.standard) B 340000
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.standard n B (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiChoiceUnforgeabilityStandard

/--
info: leanSphincs.qrpmMultiChoiceUnforgeabilityAutomated : ∀ (n B P : ℕ),
  leanSphincs.QuantumGame.Multi.Secure n P leanSphincs.QuantumGame.Parallel.RpmC
    (leanSphincs.QuantumGame.uniform (leanSphincs.QuantumGame.Multi.PermWorld n))
    (leanSphincs.QuantumGame.Multi.choicePermutations P)
    (leanSphincs.QuantumGame.Multi.permHonest leanSphincs.Spec.Profile.automated) B 32610000
    (leanSphincs.QuantumGame.Multi.Qrpm.curve leanSphincs.Spec.Profile.automated n B (2 * P))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmMultiChoiceUnforgeabilityAutomated

/--
info: @leanSphincs.multiRpmWin_eq : ∀ {n P : ℕ} (p : leanSphincs.Spec.Profile)
  (a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm),
  leanSphincs.QuantumGame.Multi.rpmWin p a =
    leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmWin_eq

/--
info: @leanSphincs.multiRpmWin_le : ∀ {n B P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
  leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
    leanSphincs.QuantumGame.Multi.rpmWin p a ≤ leanSphincs.QuantumGame.Multi.Qrpm.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmWin_le

/--
info: @leanSphincs.multiPermutationWin_le : ∀ {n B P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
  leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
    leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
      leanSphincs.QuantumGame.Multi.Qrpm.curve p n B P q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_le

/--
info: @leanSphincs.multiRpmChoiceWin_le : ∀ {n B P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC},
  leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
    leanSphincs.QuantumGame.Multi.rpmChoiceWin p a ≤ leanSphincs.QuantumGame.Multi.Qrpm.curve p n B (2 * P) q
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_le

/--
info: @leanSphincs.multiPermutationWin_forecast : ∀ {n B P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
  leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
    leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
      min 1 (leanSphincs.QuantumGame.Multi.Qrpm.rawAt p n B P q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_forecast

/--
info: @leanSphincs.multiRpmChoiceWin_forecast : ∀ {n B P q : ℕ} (p : leanSphincs.Spec.Profile)
  {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC},
  leanSphincs.QuantumGame.Multi.Bounded a q B p.limit →
    leanSphincs.QuantumGame.Multi.rpmChoiceWin p a ≤
      min 1
        (leanSphincs.QuantumGame.Multi.Qrpm.rawAt p n B (2 * P) q (leanSphincs.QuantumGame.Multi.forecastPrice p n B))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_forecast

/--
info: @leanSphincs.multiPermutationWin_closed : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
        leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
          leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
            min 1
              (↑(leanSphincs.QuantumGame.Multi.Qrpm.c1 p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct * P *
                        q ^ 2) /
                    2 ^ 144 +
                  ↑(1587 * P * q * leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 144 +
                (2 ^ leanSphincs.QuantumGame.Multi.Qrpm.floorBits k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_closed

/--
info: @leanSphincs.multiPermutationWin_grid : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Parallel.depth i →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤
                leanSphincs.QuantumGame.Multi.Qrpm.upper p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_grid

/--
info: @leanSphincs.multiPermutationWin_work_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      q ≤ leanSphincs.QuantumGame.Parallel.depth i →
        P * q ≤ leanSphincs.QuantumGame.Multi.Qrpm.work p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct i →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_work_half

/--
info: @leanSphincs.multiPermutationWin_depth40_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy),
  0 < n →
    n ≤ 2 ^ 40 →
      q ≤ 2 ^ 40 →
        (P * q ≤ if l = leanSphincs.QuantumGame.Multi.Policy.shared then 2 ^ 92 else 2 ^ 78) →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.Rpm},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.permutationWin leanSphincs.QuantumBridge.keccakStateEquiv p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiPermutationWin_depth40_half

/--
info: @leanSphincs.multiRpmChoiceWin_closed : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC},
        leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
          leanSphincs.QuantumGame.Multi.rpmChoiceWin p a ≤
            min 1
              (↑(leanSphincs.QuantumGame.Multi.Qrpm.c1 p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent * P *
                        q ^ 2) /
                    2 ^ 144 +
                  ↑(3174 * P * q * leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 144 +
                (2 ^ leanSphincs.QuantumGame.Multi.Qrpm.floorBits k)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_closed

/--
info: @leanSphincs.multiRpmChoiceWin_grid : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      P ≤ leanSphincs.QuantumGame.Parallel.width j →
        q ≤ leanSphincs.QuantumGame.Parallel.depth i →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.rpmChoiceWin p a ≤
                leanSphincs.QuantumGame.Multi.Qrpm.upper p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i j
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_grid

/--
info: @leanSphincs.multiRpmChoiceWin_work_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy) (k : Fin 4) (i : Fin 6),
  0 < n →
    n ≤ leanSphincs.QuantumGame.Multi.users k →
      q ≤ leanSphincs.QuantumGame.Parallel.depth i →
        P * q ≤ leanSphincs.QuantumGame.Multi.Qrpm.work p l k leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent i →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.rpmChoiceWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_work_half

/--
info: @leanSphincs.multiRpmChoiceWin_depth40_half : ∀ {n P q : ℕ} (p : leanSphincs.Spec.Profile)
  (l : leanSphincs.QuantumGame.Multi.Policy),
  0 < n →
    n ≤ 2 ^ 40 →
      q ≤ 2 ^ 40 →
        (P * q ≤ if l = leanSphincs.QuantumGame.Multi.Policy.shared then 2 ^ 91 else 2 ^ 77) →
          ∀ {a : leanSphincs.QuantumGame.Multi.Adversary n P leanSphincs.QuantumGame.Parallel.RpmC},
            leanSphincs.QuantumGame.Multi.Bounded a q (leanSphincs.QuantumGame.Multi.cap p n l) p.limit →
              leanSphincs.QuantumGame.Multi.rpmChoiceWin p a ≤ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmChoiceWin_depth40_half

/--
info: leanSphincs.multiRpmWidth_boundary : ∀ (p : leanSphincs.Spec.Profile) (l : leanSphincs.QuantumGame.Multi.Policy)
  (k : Fin 4) (mode : leanSphincs.QuantumGame.Multi.Qrpm.Mode) (i : Fin 6),
  have n := leanSphincs.QuantumGame.Multi.users k;
  have z := leanSphincs.QuantumGame.Multi.Qrpm.lastWidth p l k mode i;
  have f := fun P =>
    leanSphincs.QuantumGame.Multi.Qrpm.curve p n (leanSphincs.QuantumGame.Multi.cap p n l)
      (leanSphincs.QuantumGame.Parallel.Qrpm.slots mode P) (leanSphincs.QuantumGame.Parallel.depth i);
  f z ≤ 2⁻¹ ∧ 2⁻¹ < f (z + 1)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiRpmWidth_boundary

/-! ## The scheme over the permutation

`Proof/Generic/OverPermutation.lean`: each Keccak-256 call is Keccak-256 over `π` and each SHAKE256 call is SHAKE256
over `π` read to the length of the call (50, 648, 18,432 or 144 bytes for the standard users' key). -/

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

example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .keys = 50 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .chains = 648 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .leaves = 18432 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .surrogates = 144 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .keys = 50 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .chains = 648 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .leaves = 18432 := rfl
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

Every definition of `Model/Quantum/`, first the response registers (`Model/Quantum/Xor.lean`). -/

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
Quantum.Qrom.Bits (8 * 18432)
-/
#guard_msgs (whitespace := lax) in
#print Quantum.Qrom.ExpansionResponse

/-! Bits and addresses (`Model/Quantum/Encoding.lean`). -/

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

/--
info: @[reducible] def leanSphincs.QuantumBridge.Address : Type :=
ZMod 689 × (Fin 688 → ZMod 256)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.Address

/--
info: def leanSphincs.QuantumBridge.address : List UInt8 → leanSphincs.QuantumBridge.Address :=
fun s => (↑s.length, fun i => ↑(s.getD (↑i) 0).toNat)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumBridge.address

/-! The quantum random-permutation model (`Model/Quantum/Model.lean`). -/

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

/-! The game: a signing port next to the direct ports, its runtime and its winning mass (`Model/Quantum/SufCma.lean`). -/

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
info: @[reducible] def leanSphincs.QuantumGame.F : Type :=
leanSphincs.QuantumGame.Req × leanSphincs.Spec.Bytes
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
leanSphincs.QuantumGame.F × leanSphincs.QuantumGame.Log
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Output

/--
info: @[reducible] def leanSphincs.QuantumGame.U : Quantum.QReg :=
Quantum.QReg.of Unit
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
      | leanSphincs.QuantumGame.Port.sign m => leanSphincs.QuantumGame.U,
    Out := fun x =>
      match x with
      | leanSphincs.QuantumGame.Port.direct i => R i
      | leanSphincs.QuantumGame.Port.sign m => leanSphincs.QuantumGame.U,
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
    Quantum.QComp (leanSphincs.QuantumGame.spec R) leanSphincs.QuantumGame.U leanSphincs.QuantumGame.U
      leanSphincs.QuantumGame.F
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
info: structure leanSphincs.QuantumGame.Honest : Type
number of parameters: 0
fields:
  leanSphincs.QuantumGame.Honest.pk : leanSphincs.QuantumGame.PK
  leanSphincs.QuantumGame.Honest.sign : leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp
  leanSphincs.QuantumGame.Honest.verify : leanSphincs.QuantumGame.F → Bool
constructor:
  leanSphincs.QuantumGame.Honest.mk (pk : leanSphincs.QuantumGame.PK)
    (sign : leanSphincs.QuantumGame.Req → leanSphincs.QuantumGame.Resp) (verify : leanSphincs.QuantumGame.F → Bool) :
    leanSphincs.QuantumGame.Honest
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Honest

/--
info: def leanSphincs.QuantumGame.fresh : leanSphincs.QuantumGame.Output → Prop :=
fun o => (o.1.1, some o.1.2) ∉ o.2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.fresh

/--
info: def leanSphincs.QuantumGame.wins : leanSphincs.QuantumGame.Honest → leanSphincs.QuantumGame.Output → Prop :=
fun h o => h.verify o.1 = true ∧ leanSphincs.QuantumGame.fresh o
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
info: def leanSphincs.QuantumGame.Secure : {I : Type} →
  {R : I → Quantum.QReg} →
    {Ω : Type} →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R)) →
          (Ω → leanSphincs.QuantumGame.Honest) → ℕ → (ℕ → ENNReal) → Prop :=
fun {I} {R} {Ω} μ O h limit bound =>
  ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Adversary R),
    leanSphincs.QuantumGame.Bounded a q limit → leanSphincs.QuantumGame.sampledWin μ O h a ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Secure

/--
info: def leanSphincs.QuantumGame.unitaryOracle : {I : Type} →
  {R : I → Quantum.QReg} →
    leanSphincs.QuantumGame.Action R → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec R) :=
fun {I} {R} act =>
  { D := leanSphincs.QuantumGame.U, init := Quantum.SubState.basis (),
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
info: def leanSphincs.QuantumGame.avg : {T : Type} → [Fintype T] → (T → ENNReal) → ENNReal :=
fun {T} [Fintype T] f => (↑(Fintype.card T))⁻¹ * ∑ t, f t
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.avg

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
  { D := leanSphincs.QuantumGame.U, init := Quantum.SubState.basis (),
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
  { D := leanSphincs.QuantumGame.U, init := Quantum.SubState.basis (),
    step := fun x =>
      match x with
      | false => (leanSphincs.QuantumGame.measureAndAnswer H).frame Unit
      | true => (leanSphincs.QuantumGame.measureAndAnswer X).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.classicalRomOracle

/-! The game at a sampled permutation of the Keccak state (`Model/Quantum/Permutation.lean`). -/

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

/-! ## The headline quantum games

The Keccak state as rate and capacity (`Proof/Quantum/Sponge/`). -/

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
info: leanSphincs.QuantumBridge.laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2)
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.QuantumBridge.laneEquiv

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

/-! The honest algorithms over fixed hashes (`Proof/Spec/Twin.lean`, `Proof/Spec/LiftSpec.lean`). -/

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
  | leanSphincs.Spec.Profile.standard => 340000
  | leanSphincs.Spec.Profile.automated => 32610000
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.Profile.limit

/-- The verifier of the QROM game is the one of `Scheme/Spec.lean` at the two oracle hashes. -/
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

/-! The QROM and QRPM games (`Proof/Quantum/Games/Public.lean`, `Proof/Quantum/Games/Instances.lean`). -/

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
      List.take l (leanSphincs.bytesLE 18432 ((leanSphincs.QuantumBridge.bitsEquiv (8 * 18432)).symm (X (enc m)))) }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romHashes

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
          (leanSphincs.QuantumGame.honest p s (leanSphincs.QuantumGame.romHashes enc H X)) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romAt

/--
info: def leanSphincs.QuantumGame.romWin : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Adversary (leanSphincs.QuantumGame.romReg leanSphincs.QuantumBridge.Address) → ENNReal :=
fun p a => leanSphincs.QuantumGame.romAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.romWin

/--
info: def leanSphincs.QuantumGame.rpmHonest : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Seed → Equiv.Perm leanSphincs.Model.KeccakState → leanSphincs.QuantumGame.Honest :=
fun p s σ => leanSphincs.QuantumGame.honest p s (leanSphincs.Spec.hashesOf σ)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmHonest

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
info: def leanSphincs.QuantumGame.rpmWin : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Adversary
      (leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)) →
    ENNReal :=
fun p a =>
  leanSphincs.QuantumGame.avg fun σ =>
    leanSphincs.QuantumGame.avg fun s =>
      leanSphincs.QuantumGame.win (leanSphincs.QuantumGame.rpmAction σ) (leanSphincs.QuantumGame.rpmHonest p s σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.rpmWin

/--
info: def leanSphincs.QuantumGame.uniform : (Ω : Type) →
  [Fintype Ω] → [Nonempty Ω] → leanSphincs.QuantumGame.Distribution Ω :=
fun Ω [Fintype Ω] [Nonempty Ω] => ⟨fun x => (↑(Fintype.card Ω))⁻¹, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.uniform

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
fun p w => leanSphincs.QuantumGame.rpmHonest p w.2 w.1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.permHonest

/--
info: def leanSphincs.QuantumGame.hashHonest : {D : Type} →
  (leanSphincs.Spec.Bytes → D) →
    leanSphincs.Spec.Profile → leanSphincs.QuantumGame.HashWorld D → leanSphincs.QuantumGame.Honest :=
fun {D} enc p w => leanSphincs.QuantumGame.honest p w.2.2 (leanSphincs.QuantumGame.romHashes enc w.1 w.2.1)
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

/-! The games with a coherently chosen port (`Proof/Quantum/Choice/`). -/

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
        (leanSphincs.QuantumGame.rpmHonest p s σ) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.rpmChoiceWin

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
          (leanSphincs.QuantumGame.honest p s (leanSphincs.QuantumGame.romHashes enc H Xp)) a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceAt

/--
info: def leanSphincs.QuantumGame.Choice.romChoiceWin : leanSphincs.Spec.Profile →
  (leanSphincs.QuantumGame.Adversary fun x =>
      leanSphincs.QuantumGame.Choice.romChoiceReg leanSphincs.QuantumBridge.Address) →
    ENNReal :=
fun p a => leanSphincs.QuantumGame.Choice.romChoiceAt leanSphincs.QuantumBridge.address p a
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Choice.romChoiceWin

/-! The bounds (`Proof/Quantum/Curves/Budget.lean`). -/

/--
info: def leanSphincs.QuantumGame.Curves.Qrom.curve : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p q => if q ≤ 2 ^ 65 then leanSphincs.QuantumGame.Curves.Qrom.raw p q else 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrom.curve

/--
info: def leanSphincs.QuantumGame.Curves.Qrpm.curve : leanSphincs.Spec.Profile → ℕ → ENNReal :=
fun p q => if q ≤ 2 ^ 65 then leanSphincs.QuantumGame.Curves.Qrpm.raw p q else 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Curves.Qrpm.curve

/-! Parallel query layers (`Model/Quantum/Parallel/SufCma.lean`). -/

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

/-! Direct and coherent parallel QROM oracles (`Proof/Qrom/Parallel/Instances.lean`). -/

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

/-! The parallel QROM bounds (`Proof/Qrom/Parallel/Curve.lean`, `Tables/Data.lean`). -/

/--
info: def leanSphincs.QuantumGame.Parallel.freshRate : leanSphincs.Spec.Profile → ENNReal :=
fun p => (6 * ((2 ^ 144)⁻¹ + leanSphincs.QuantumGame.Curves.priceBound p)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.freshRate

/--
info: def leanSphincs.QuantumGame.Parallel.reads : leanSphincs.Spec.Profile → ℕ :=
fun p => p.limit * (leanSphincs.QuantumGame.Stopped.limit p + 3 * 2 ^ 18) + 829
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.reads

/--
info: def leanSphincs.QuantumGame.Parallel.keys : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 2 ^ 20 + 2 ^ 15 + 2 ^ 10
  | leanSphincs.Spec.Profile.automated => 2 ^ 28 + 2 ^ 23 + 2 ^ 18
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.keys

/--
info: def leanSphincs.QuantumGame.Parallel.commitment : leanSphincs.Spec.Profile → ENNReal :=
fun p =>
  leanSphincs.QuantumGame.StaticWave.Wots.qromWotsLoss p +
    ↑(leanSphincs.QuantumGame.Parallel.keys p) * ((2 ^ 18) ^ 2 * (2 ^ 144)⁻¹)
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
fun p P q => (↑(P * q) * ↑(leanSphincs.QuantumGame.Stopped.limit p) / 2 ^ 144) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.scan

/--
info: def leanSphincs.QuantumGame.Parallel.alpha : leanSphincs.Spec.Profile → ENNReal :=
fun p => leanSphincs.QuantumGame.Parallel.freshRate p + 2 / 2 ^ 72 + 4 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.alpha

/--
info: def leanSphincs.QuantumGame.Parallel.floorAmp : leanSphincs.Spec.Profile → ENNReal :=
fun p =>
  4096 * leanSphincs.QuantumGame.Parallel.freshRate p + (2 ^ 44)⁻¹ +
      (↑(leanSphincs.QuantumGame.Parallel.reads p) / 2 ^ 144) ^ 2⁻¹ +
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
info: def leanSphincs.QuantumGame.Parallel.lastWidth : leanSphincs.Spec.Profile → Fin 6 → ℕ :=
fun x =>
  match (motive := leanSphincs.Spec.Profile → Fin 6 → ℕ) x with
  | leanSphincs.Spec.Profile.standard =>
    ![338809395761360330144493162203, 367713028550299244514530, 352146811582041086, 335877271395, 320318, 1251]
  | leanSphincs.Spec.Profile.automated =>
    ![307432711658161319015700021022, 293287292780071791167918, 279703438437946948, 266746071279, 254388, 993]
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
    ![![(533, 95), (935, 95), (572, 88), (964, 79), (958, 69), (958, 59), (958, 49)],
      ![(1016, 89), (847, 79), (842, 69), (842, 59), (842, 49), (842, 39), (842, 29)],
      ![(839, 69), (839, 59), (839, 49), (839, 39), (839, 29), (839, 19), (1, 0)],
      ![(839, 49), (839, 39), (839, 29), (839, 19), (1, 0), (1, 0), (1, 0)],
      ![(839, 29), (839, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(839, 21), (839, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.automated =>
    ![![(599, 89), (648, 89), (810, 87), (553, 78), (529, 68), (528, 58), (528, 48)],
      ![(810, 87), (553, 78), (529, 68), (528, 58), (528, 48), (528, 38), (528, 28)],
      ![(529, 68), (528, 58), (528, 48), (528, 38), (528, 28), (528, 18), (1, 0)],
      ![(528, 48), (528, 38), (528, 28), (528, 18), (1, 0), (1, 0), (1, 0)],
      ![(528, 28), (528, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(528, 20), (528, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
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

/-! ### Parallel-depth QRPM games, curves and tables -/

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.Rpm : Bool → Quantum.QReg :=
leanSphincs.QuantumGame.rpmReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Rpm

/--
info: @[reducible] def leanSphincs.QuantumGame.Parallel.RpmC : Unit → Quantum.QReg :=
fun x => leanSphincs.QuantumGame.Choice.rpmChoiceReg (leanSphincs.QuantumBridge.X × leanSphincs.QuantumBridge.Z)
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
    leanSphincs.QuantumGame.Parallel.Adversary P leanSphincs.QuantumGame.Parallel.RpmC → ENNReal :=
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
  | leanSphincs.Spec.Profile.standard => 31
  | leanSphincs.Spec.Profile.automated => 35
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.coeff

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.floorExp : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 26
  | leanSphincs.Spec.Profile.automated => 23
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Qrpm.floorExp

/--
info: def leanSphincs.QuantumGame.Stopped.limit : leanSphincs.Spec.Profile → ℕ :=
fun x =>
  match x with
  | leanSphincs.Spec.Profile.standard => 2 ^ 17
  | leanSphincs.Spec.Profile.automated => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Stopped.limit

/--
info: def leanSphincs.QuantumGame.Parallel.Certificate.dyad : ℕ → ℕ → ENNReal :=
fun n e => ↑n / 2 ^ e
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Parallel.Certificate.dyad

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.raw : leanSphincs.Spec.Profile → ℕ → ℕ → ENNReal :=
fun p P q =>
  (↑q * (↑P * ↑(leanSphincs.QuantumGame.Parallel.Qrpm.coeff p) ^ 2 / 2 ^ 144) ^ 2⁻¹ +
        (↑(P * q * leanSphincs.QuantumGame.Stopped.limit p * 17 ^ 2) / 2 ^ 144) ^ 2⁻¹ +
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

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.entries : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → Fin 7 → ℕ × ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → Fin 7 → ℕ × ℕ) x,
    x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![(513, 61), (513, 61), (513, 61), (531, 61), (638, 60), (761, 53), (688, 43)],
      ![(513, 61), (528, 61), (567, 60), (551, 53), (977, 44), (973, 34), (973, 24)],
      ![(565, 60), (545, 53), (966, 44), (962, 34), (962, 24), (962, 14), (1, 0)],
      ![(965, 44), (962, 34), (962, 24), (962, 14), (1, 0), (1, 0), (1, 0)],
      ![(962, 24), (962, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(962, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![(513, 61), (513, 61), (513, 61), (539, 61), (846, 60), (739, 52), (687, 42)],
      ![(513, 61), (535, 61), (731, 60), (532, 52), (976, 43), (973, 33), (973, 23)],
      ![(727, 60), (526, 52), (965, 43), (962, 33), (962, 23), (962, 13), (1, 0)],
      ![(964, 43), (962, 33), (962, 23), (962, 13), (1, 0), (1, 0), (1, 0)],
      ![(962, 23), (962, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(962, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![![(513, 55), (513, 55), (513, 55), (515, 55), (585, 55), (651, 52), (631, 43)],
      ![(513, 55), (515, 55), (585, 55), (651, 52), (631, 43), (614, 33), (613, 23)],
      ![(585, 55), (651, 52), (631, 43), (614, 33), (613, 23), (613, 13), (1, 0)],
      ![(631, 43), (614, 33), (613, 23), (613, 13), (1, 0), (1, 0), (1, 0)],
      ![(613, 23), (613, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(613, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![![(513, 55), (513, 55), (513, 55), (516, 55), (616, 55), (537, 51), (626, 42)],
      ![(513, 55), (516, 55), (616, 55), (537, 51), (625, 42), (613, 32), (613, 22)],
      ![(616, 55), (537, 51), (625, 42), (613, 32), (613, 22), (613, 12), (1, 0)],
      ![(625, 42), (613, 32), (613, 22), (613, 12), (1, 0), (1, 0), (1, 0)],
      ![(613, 22), (613, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
      ![(613, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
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

/--
info: def leanSphincs.QuantumGame.Parallel.Qrpm.lastWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Parallel.Qrpm.Mode → Fin 6 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![7403580417263344626331276992, 9943045753285439759564, 9594047798358749, 9152953758, 8729, 34]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![3701790208631672313165638496, 4971522876642719879782, 4797023899179374, 4576476879, 4364, 17]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct =>
    ![8270683807166434950769459421, 7894789050878693562853, 7529273781387155, 7180481470, 6847, 26]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent =>
    ![4135341903583217475384729710, 3947394525439346781426, 3764636890693577, 3590240735, 3423, 13]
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

/-! ## The multi-user game, shared oracles and certified bounds -/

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
fun n => Fin n × leanSphincs.QuantumGame.F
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
info: def leanSphincs.QuantumGame.Multi.Secure : {I Ω : Type} →
  (n P : ℕ) →
    (R : I → Quantum.QReg) →
      leanSphincs.QuantumGame.Distribution Ω →
        (Ω → Quantum.QuantumRuntime (leanSphincs.QuantumGame.directSpec (leanSphincs.QuantumGame.Parallel.reg P R))) →
          (Ω → leanSphincs.QuantumGame.Multi.Honest n) → ℕ → ℕ → (ℕ → ENNReal) → Prop :=
fun {I Ω} n P R μ O h B s bound =>
  ∀ (q : ℕ) (a : leanSphincs.QuantumGame.Multi.Adversary n P R),
    leanSphincs.QuantumGame.Multi.Bounded a q B s → leanSphincs.QuantumGame.Multi.sampledWin μ O h a ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Secure

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.HashWorld : ℕ → Type → Type :=
fun n D => leanSphincs.QuantumGame.Multi.World n (leanSphincs.QuantumGame.Multi.Tables D)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.HashWorld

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
info: def leanSphincs.QuantumGame.Multi.hashHonest : {n : ℕ} →
  {D : Type} →
    (leanSphincs.Spec.Bytes → D) →
      leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.HashWorld n D → leanSphincs.QuantumGame.Multi.Honest n :=
fun {n} {D} enc p w u => leanSphincs.QuantumGame.hashHonest enc p (w.1.1, w.1.2, w.2 u)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.hashHonest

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
fun p n B => leanSphincs.QuantumGame.Multi.attempts p n B * (leanSphincs.QuantumGame.Stopped.limit p + 3 * 2 ^ 18) + 829
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.readCount

/--
info: def leanSphincs.QuantumGame.Multi.freshAmp : ENNReal → ENNReal :=
fun d => (6 * ((2 ^ 144)⁻¹ + d)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.freshAmp

/--
info: def leanSphincs.QuantumGame.Multi.keyAmp : ℕ → ℕ → ℕ → ENNReal :=
fun n P q =>
  (↑(leanSphincs.QuantumGame.Multi.pairCount n) / 2 ^ 256) ^ 2⁻¹ + 2 * ↑q * (↑P * ↑n) ^ 2⁻¹ / 2 ^ 128 +
      (↑(leanSphincs.QuantumGame.Multi.pairCount n) / 2 ^ 144) ^ 2⁻¹ +
    2 * ↑q * ↑P ^ 2⁻¹ / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.keyAmp

/--
info: def leanSphincs.QuantumGame.Multi.hiddenAmp : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal :=
fun p n B P q => 2 * ↑q * ↑P ^ 2⁻¹ / 2 ^ 72 + (↑(leanSphincs.QuantumGame.Multi.readCount p n B) / 2 ^ 144) ^ 2⁻¹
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
  | leanSphincs.Spec.Profile.automated => 28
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
  leanSphincs.MultiUser.Cover.coverMax leanSphincs.MultiUser.Fors.Covers 28 (leanSphincs.QuantumGame.Multi.keptBits p) n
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
  | leanSphincs.Spec.Profile.standard => ![510, 913, 848, 521]
  | leanSphincs.Spec.Profile.automated => ![660, 654, 987, 932]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.tierNum

/--
info: def leanSphincs.QuantumGame.Multi.tierExp : leanSphincs.Spec.Profile → Fin 4 → ℕ :=
fun x =>
  match (motive := leanSphincs.Spec.Profile → Fin 4 → ℕ) x with
  | leanSphincs.Spec.Profile.standard => ![138, 134, 130, 126]
  | leanSphincs.Spec.Profile.automated => ![140, 136, 133, 130]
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
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared => ![79, 79, 79, 79]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser => ![789, 17758, 253581, 2469280]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared => ![99, 99, 99, 99]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser => ![321, 3426, 37737, 278521]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.c1

/--
info: def leanSphincs.QuantumGame.Multi.floorBits : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared => ![76, 66, 56, 46]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser => ![76, 66, 56, 46]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared => ![68, 58, 48, 38]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser => ![68, 58, 48, 38]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.floorBits

/--
info: def leanSphincs.QuantumGame.Multi.entries : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → Fin 7 → ℕ × ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → Fin 7 → ℕ × ℕ) x,
    x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![![(282, 86), (293, 86), (384, 85), (263, 77), (481, 68), (479, 58), (479, 48)],
        ![(365, 85), (465, 78), (423, 68), (421, 58), (421, 48), (421, 38), (421, 28)],
        ![(421, 68), (420, 58), (420, 48), (420, 38), (420, 28), (420, 18), (1, 0)],
        ![(420, 48), (420, 38), (420, 28), (420, 18), (1, 0), (1, 0), (1, 0)],
        ![(420, 28), (420, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(420, 20), (420, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 76), (266, 76), (277, 76), (371, 75), (263, 67), (481, 58), (479, 48)],
        ![(276, 76), (352, 75), (464, 68), (423, 58), (421, 48), (421, 38), (421, 28)],
        ![(462, 68), (421, 58), (420, 48), (420, 38), (420, 28), (420, 18), (1, 0)],
        ![(420, 48), (420, 38), (420, 28), (420, 18), (1, 0), (1, 0), (1, 0)],
        ![(420, 28), (420, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(420, 20), (420, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 66), (265, 66), (265, 66), (276, 66), (370, 65), (263, 57), (481, 48)],
        ![(265, 66), (275, 66), (352, 65), (464, 58), (423, 48), (421, 38), (421, 28)],
        ![(351, 65), (462, 58), (421, 48), (420, 38), (420, 28), (420, 18), (1, 0)],
        ![(421, 48), (420, 38), (420, 28), (420, 18), (1, 0), (1, 0), (1, 0)],
        ![(420, 28), (420, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(420, 20), (420, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(266, 56), (266, 56), (266, 56), (267, 56), (277, 56), (372, 55), (263, 47)],
        ![(266, 56), (267, 56), (277, 56), (353, 55), (464, 48), (423, 38), (421, 28)],
        ![(277, 56), (353, 55), (462, 48), (421, 38), (420, 28), (420, 18), (1, 0)],
        ![(462, 48), (421, 38), (420, 28), (420, 18), (1, 0), (1, 0), (1, 0)],
        ![(420, 28), (420, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(420, 20), (420, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![![(283, 86), (318, 86), (312, 83), (284, 74), (275, 64), (275, 54), (275, 44)],
        ![(303, 83), (272, 74), (264, 64), (264, 54), (264, 44), (264, 34), (264, 24)],
        ![(263, 64), (263, 54), (263, 44), (263, 34), (263, 24), (263, 14), (1, 0)],
        ![(263, 44), (263, 34), (263, 24), (263, 14), (1, 0), (1, 0), (1, 0)],
        ![(263, 24), (263, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(263, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(266, 76), (271, 76), (447, 76), (457, 70), (376, 60), (374, 50), (374, 40)],
        ![(446, 76), (453, 70), (373, 60), (371, 50), (371, 40), (371, 30), (371, 20)],
        ![(373, 60), (371, 50), (370, 40), (370, 30), (370, 20), (370, 10), (1, 0)],
        ![(370, 40), (370, 30), (370, 20), (370, 10), (1, 0), (1, 0), (1, 0)],
        ![(370, 20), (370, 10), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(370, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(266, 66), (266, 66), (285, 66), (298, 64), (350, 56), (332, 46), (332, 36)],
        ![(285, 66), (297, 64), (349, 56), (331, 46), (331, 36), (331, 26), (331, 16)],
        ![(349, 56), (331, 46), (331, 36), (331, 26), (331, 16), (1, 0), (1, 0)],
        ![(331, 36), (331, 26), (331, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(331, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(267, 56), (267, 56), (269, 56), (328, 56), (334, 52), (410, 43), (403, 33)],
        ![(269, 56), (328, 56), (334, 52), (410, 43), (403, 33), (402, 23), (402, 13)],
        ![(334, 52), (410, 43), (403, 33), (402, 23), (402, 13), (1, 0), (1, 0)],
        ![(403, 33), (402, 23), (402, 13), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(402, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![![(266, 78), (267, 78), (290, 78), (386, 76), (276, 67), (265, 57), (264, 47)],
        ![(290, 78), (386, 76), (276, 67), (265, 57), (264, 47), (264, 37), (264, 27)],
        ![(276, 67), (265, 57), (264, 47), (264, 37), (264, 27), (264, 17), (1, 0)],
        ![(264, 47), (264, 37), (264, 27), (264, 17), (1, 0), (1, 0), (1, 0)],
        ![(264, 27), (264, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(264, 19), (264, 9), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 68), (265, 68), (266, 68), (289, 68), (385, 66), (276, 57), (265, 47)],
        ![(266, 68), (289, 68), (385, 66), (276, 57), (265, 47), (264, 37), (264, 27)],
        ![(385, 66), (276, 57), (265, 47), (264, 37), (264, 27), (264, 17), (1, 0)],
        ![(265, 47), (264, 37), (264, 27), (264, 17), (1, 0), (1, 0), (1, 0)],
        ![(264, 27), (264, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(264, 19), (264, 9), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 58), (265, 58), (265, 58), (265, 58), (289, 58), (385, 56), (276, 47)],
        ![(265, 58), (265, 58), (289, 58), (385, 56), (276, 47), (265, 37), (264, 27)],
        ![(289, 58), (385, 56), (276, 47), (265, 37), (264, 27), (264, 17), (1, 0)],
        ![(276, 47), (265, 37), (264, 27), (264, 17), (1, 0), (1, 0), (1, 0)],
        ![(264, 27), (264, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(264, 19), (264, 9), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 48), (265, 48), (265, 48), (265, 48), (266, 48), (289, 48), (385, 46)],
        ![(265, 48), (265, 48), (266, 48), (289, 48), (385, 46), (276, 37), (265, 27)],
        ![(266, 48), (289, 48), (385, 46), (276, 37), (265, 27), (264, 17), (1, 0)],
        ![(385, 46), (276, 37), (265, 27), (264, 17), (1, 0), (1, 0), (1, 0)],
        ![(265, 27), (264, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(264, 19), (264, 9), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![![(266, 78), (268, 78), (310, 78), (416, 75), (438, 66), (428, 56), (427, 46)],
        ![(310, 78), (415, 75), (438, 66), (428, 56), (427, 46), (427, 36), (427, 26)],
        ![(438, 66), (428, 56), (427, 46), (427, 36), (427, 26), (427, 16), (1, 0)],
        ![(427, 46), (427, 36), (427, 26), (427, 16), (1, 0), (1, 0), (1, 0)],
        ![(427, 26), (427, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(427, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 68), (266, 68), (270, 68), (421, 68), (359, 62), (288, 52), (286, 42)],
        ![(270, 68), (421, 68), (359, 62), (288, 52), (286, 42), (286, 32), (286, 22)],
        ![(359, 62), (288, 52), (286, 42), (286, 32), (286, 22), (286, 12), (1, 0)],
        ![(286, 42), (286, 32), (286, 22), (286, 12), (1, 0), (1, 0), (1, 0)],
        ![(286, 22), (286, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(286, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 58), (265, 58), (266, 58), (280, 58), (459, 57), (423, 49), (394, 39)],
        ![(266, 58), (280, 58), (459, 57), (423, 49), (394, 39), (394, 29), (394, 19)],
        ![(459, 57), (423, 49), (394, 39), (394, 29), (394, 19), (394, 9), (1, 0)],
        ![(394, 39), (394, 29), (394, 19), (394, 9), (1, 0), (1, 0), (1, 0)],
        ![(394, 19), (394, 9), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(394, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
      ![![(265, 48), (265, 48), (265, 48), (267, 48), (306, 48), (370, 45), (373, 36)],
        ![(265, 48), (267, 48), (306, 48), (370, 45), (373, 36), (363, 26), (363, 16)],
        ![(306, 48), (370, 45), (373, 36), (363, 26), (363, 16), (1, 0), (1, 0)],
        ![(373, 36), (363, 26), (363, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(363, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.entries

/--
info: def leanSphincs.QuantumGame.Multi.upper : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → Fin 7 → ENNReal :=
fun p l k i j =>
  leanSphincs.QuantumGame.Parallel.Certificate.dyad (leanSphincs.QuantumGame.Multi.entries p l k i j).1
    (leanSphincs.QuantumGame.Multi.entries p l k i j).2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.upper

/--
info: def leanSphincs.QuantumGame.Multi.lastWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![338809395759644568907898363562, 367713028548437104958948, 352146811580257775, 335877271393, 320318, 1251],
      ![338809395704740063724125700556, 367713028488848481145458, 352146811523191680, 335877271339, 320318, 1251],
      ![338809393947646788048584821823, 367713026581850688849007, 352146809696921645, 335877269597, 320318, 1251],
      ![338809337567973549635660950373, 367712965392207158447303, 352146751097581465, 335877213705, 320318, 1251]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![36977516408319175516097376768, 36769716263362347741221, 35112664578168660, 33487428557, 31936, 124],
      ![1697629314667791555278014142, 1633430246069600653303, 1558193927819294, 1486022449, 1417, 5],
      ![119685035972980711355964291, 114409623271871272710, 109117553042026, 104062847, 99, 0],
      ![12311248063188982578333480, 11749787557531573907, 11205735012768, 10686629, 10, 0]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![307432711633252905892137639417, 293287292756309449751788, 279703438415285180, 266746071258, 254388, 993],
      ![307432710836183554341103013639, 293287291995914398893552, 279703437690108483, 266746070566, 254388, 993],
      ![307432685329829547213747145950, 293287267663144214320856, 279703414484331570, 266746048435, 254388, 993],
      ![307431868988509834890127313323, 293286488882856009349183, 279702671773925204, 266745340131, 254388, 993]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![95050121129419912101531515586, 90663466084372933338333, 86463914032129421, 82458428860, 78638, 307],
      ![8882032634682579921723709970, 8471040734737013514307, 8078628118803684, 7704380570, 7347, 28],
      ![806194877795786499858244270, 768860319648680486975, 733242726314174, 699274767, 666, 2],
      ![109232005620202509623526681, 104172405170752989822, 99346566568268, 94744269, 90, 0]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.lastWidth

/--
info: def leanSphincs.QuantumGame.Multi.work : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → ℕ :=
fun p l k i => leanSphincs.QuantumGame.Multi.lastWidth p l k i * leanSphincs.QuantumGame.Parallel.depth i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.work

/-! ## Multi-user permutation games, curves and tables -/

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

/--
info: @[reducible] def leanSphincs.QuantumGame.Multi.Qrpm.Mode : Type :=
leanSphincs.QuantumGame.Parallel.Qrpm.Mode
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.Mode

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.coeffAt : ENNReal → ENNReal :=
fun d => 12 + (2 ^ 30)⁻¹ + 6 * (6 * (1 + 2 ^ 144 * d + (2 ^ 16)⁻¹)) ^ 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.coeffAt

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.ampAt : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ENNReal → ENNReal :=
fun p n m q d =>
  leanSphincs.QuantumGame.Multi.Qrpm.coeffAt d * ↑q * ↑m ^ 2⁻¹ / 2 ^ 72 +
      23 * (↑(m * q * leanSphincs.QuantumGame.Stopped.limit p) * (2 ^ 144)⁻¹) ^ 2⁻¹ +
    ↑n ^ 2⁻¹ * (2 ^ 28)⁻¹
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.ampAt

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.rawAt : leanSphincs.Spec.Profile → ℕ → ℕ → ℕ → ℕ → ENNReal → ENNReal :=
fun p n _B m q d =>
  if n = 0 then 0
  else if 2 ^ 40 < n ∨ 2 ^ 135 < m * q then 1 else leanSphincs.QuantumGame.Multi.Qrpm.ampAt p n m q d ^ 2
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
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![2829, 2829, 2829, 2829] k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![5657, 5657, 5657, 5657] k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![28369, 639276, 9128887, 88894058] k
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![56737, 1278552, 18257774, 177788115] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![3562, 3562, 3562, 3562] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![7123, 7123, 7123, 7123] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => ![11521, 123304, 1358519, 10026733] k
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser, k,
    leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => ![23042, 246608, 2717038, 20053465] k
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.c1

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.c2 : leanSphincs.QuantumGame.Multi.Qrpm.Mode → ℕ :=
fun x =>
  match x with
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct => 1587
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent => 3174
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.c2

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.floorBits : Fin 4 → ℕ :=
fun k => 44 - 10 * ↑k
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.floorBits

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.directWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → ℕ :=
fun x x_1 =>
  match (motive := leanSphincs.Spec.Profile → leanSphincs.QuantumGame.Multi.Policy → Fin 4 → Fin 6 → ℕ) x, x_1 with
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![6723706712412808732498904148, 10090627477640389312637, 9778057988138065, 9329756049, 8897, 34],
      ![6723636433588643551301376223, 10090522006437591569999, 9777955784034374, 9329658531, 8897, 34],
      ![6721387705145987934200281536, 10087147218990167419369, 9774685534742972, 9326538215, 8894, 34],
      ![6649626979946313756039316301, 9979452047786695112417, 9670326352778972, 9226963667, 8799, 34]]
  | leanSphincs.Spec.Profile.standard, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![913319129340787701295518708, 1017448701802602146450, 975233346024263, 930202156, 887, 3],
      ![45956871618412922897633024, 45335677199361203271, 43281596311257, 41277922, 39, 0],
      ![3300679950478360495410540, 3176263920386983620, 3029976333842, 2889636, 2, 0],
      ![337465889401033919542788, 322764673112509220, 307840220585, 293580, 0, 0]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.shared =>
    ![![8531536076144032146955104460, 8146586456413397206608, 7769496925757250, 7409578808, 7066, 27],
      ![8531446901177098013053719969, 8146501305091127340696, 7769415715922905, 7409501361, 7066, 27],
      ![8528593548308724164990702161, 8143776697748979324157, 7766817225318039, 7407023244, 7063, 27],
      ![8437538235803640291010897420, 8056829872579640077394, 7683894998386326, 7327942348, 6988, 27]]
  | leanSphincs.Spec.Profile.automated, leanSphincs.QuantumGame.Multi.Policy.perUser =>
    ![![2638863492196522230244475973, 2518383916940914979149, 2401770767037635, 2290508665, 2184, 8],
      ![246680045449570494753809591, 235302924507000801982, 224403860968359, 214008243, 204, 0],
      ![22385468046410527480447543, 21349826544047442363, 20360822382152, 19417594, 18, 0],
      ![3000744970227264473079324, 2861801529360633817, 2729228647409, 2602795, 2, 0]]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.directWidth

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.lastWidth : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 6 → ℕ :=
fun p l k x x_1 =>
  match x, x_1 with
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.direct, i => leanSphincs.QuantumGame.Multi.Qrpm.directWidth p l k i
  | leanSphincs.QuantumGame.Parallel.Qrpm.Mode.coherent, i => leanSphincs.QuantumGame.Multi.Qrpm.directWidth p l k i / 2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.lastWidth

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.work : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 6 → ℕ :=
fun p l k mode i => leanSphincs.QuantumGame.Multi.Qrpm.lastWidth p l k mode i * leanSphincs.QuantumGame.Parallel.depth i
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.work

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.entries : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 6 → Fin 7 → ℕ × ℕ :=
fun x x_1 x_2 x_3 =>
  match (motive :=
    leanSphincs.Spec.Profile →
      leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 6 → Fin 7 → ℕ × ℕ)
    x, x_1, x_2, x_3 with
  | ⋯, ⋯, ⋯, ⋯ =>
    ![![![(1025, 56), (1025, 56), (1025, 56), (1029, 56), (1186, 56), (1504, 53), (1548, 44)],
          ![(1025, 56), (1028, 56), (1152, 56), (1103, 53), (1980, 45), (1919, 35), (1917, 25)],
          ![(1151, 56), (1092, 53), (1949, 45), (1889, 35), (1887, 25), (1887, 15), (1, 0)],
          ![(1948, 45), (1888, 35), (1886, 25), (1886, 15), (1, 0), (1, 0), (1, 0)],
          ![(1886, 25), (1886, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1886, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 46), (1025, 46), (1025, 46), (1025, 46), (1029, 46), (1186, 46), (1504, 43)],
          ![(1025, 46), (1025, 46), (1028, 46), (1152, 46), (1103, 43), (1980, 35), (1919, 25)],
          ![(1028, 46), (1151, 46), (1092, 43), (1949, 35), (1889, 25), (1887, 15), (1, 0)],
          ![(1091, 43), (1948, 35), (1888, 25), (1886, 15), (1, 0), (1, 0), (1, 0)],
          ![(1888, 25), (1886, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1886, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1025, 36), (1029, 36), (1186, 36)],
          ![(1025, 36), (1025, 36), (1025, 36), (1028, 36), (1152, 36), (1103, 33), (1980, 25)],
          ![(1025, 36), (1028, 36), (1151, 36), (1092, 33), (1949, 25), (1889, 15), (1, 0)],
          ![(1151, 36), (1091, 33), (1948, 25), (1888, 15), (1, 0), (1, 0), (1, 0)],
          ![(1948, 25), (1888, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1890, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1029, 26)],
          ![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1028, 26), (1152, 26), (1103, 23)],
          ![(1025, 26), (1025, 26), (1028, 26), (1151, 26), (1092, 23), (1949, 15), (1, 0)],
          ![(1028, 26), (1151, 26), (1091, 23), (1948, 15), (1, 0), (1, 0), (1, 0)],
          ![(1091, 23), (1948, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(2011, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | ⋯, ⋯, ⋯, ⋯ =>
    ![![![(1025, 56), (1025, 56), (1025, 56), (1031, 56), (1256, 56), (1258, 52), (1536, 43)],
          ![(1025, 56), (1030, 56), (1207, 56), (1787, 53), (1961, 44), (1919, 34), (1917, 24)],
          ![(1206, 56), (1767, 53), (1931, 44), (1888, 34), (1887, 24), (1887, 14), (1, 0)],
          ![(1930, 44), (1887, 34), (1886, 24), (1886, 14), (1, 0), (1, 0), (1, 0)],
          ![(1886, 24), (1886, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1886, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 46), (1025, 46), (1025, 46), (1025, 46), (1031, 46), (1256, 46), (1258, 42)],
          ![(1025, 46), (1025, 46), (1030, 46), (1207, 46), (1787, 43), (1961, 34), (1919, 24)],
          ![(1030, 46), (1206, 46), (1767, 43), (1931, 34), (1888, 24), (1887, 14), (1, 0)],
          ![(1766, 43), (1930, 34), (1887, 24), (1886, 14), (1, 0), (1, 0), (1, 0)],
          ![(1887, 24), (1886, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1886, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1025, 36), (1031, 36), (1256, 36)],
          ![(1025, 36), (1025, 36), (1025, 36), (1030, 36), (1207, 36), (1787, 33), (1961, 24)],
          ![(1025, 36), (1030, 36), (1206, 36), (1767, 33), (1931, 24), (1888, 14), (1, 0)],
          ![(1206, 36), (1766, 33), (1930, 24), (1887, 14), (1, 0), (1, 0), (1, 0)],
          ![(1930, 24), (1887, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1889, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1031, 26)],
          ![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1030, 26), (1207, 26), (1787, 23)],
          ![(1025, 26), (1025, 26), (1030, 26), (1206, 26), (1767, 23), (1931, 14), (1, 0)],
          ![(1030, 26), (1206, 26), (1766, 23), (1930, 14), (1, 0), (1, 0), (1, 0)],
          ![(1766, 23), (1930, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1974, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | ⋯, ⋯, ⋯, ⋯ =>
    ![![![(1025, 56), (1025, 56), (1025, 56), (1038, 56), (1489, 56), (1842, 51), (1402, 41)],
          ![(1025, 56), (1037, 56), (1452, 56), (1611, 51), (1201, 41), (1189, 31), (1189, 21)],
          ![(1450, 56), (1604, 51), (1195, 41), (1183, 31), (1183, 21), (1183, 11), (1, 0)],
          ![(1195, 41), (1183, 31), (1183, 21), (1183, 11), (1, 0), (1, 0), (1, 0)],
          ![(1183, 21), (1183, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1183, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 46), (1025, 46), (1025, 46), (1026, 46), (1084, 46), (1883, 45), (1844, 37)],
          ![(1025, 46), (1026, 46), (1083, 46), (1853, 45), (1785, 37), (1671, 27), (1667, 17)],
          ![(1083, 46), (1852, 45), (1783, 37), (1669, 27), (1665, 17), (1, 0), (1, 0)],
          ![(1783, 37), (1669, 27), (1665, 17), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1665, 17), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1031, 36), (1255, 36), (1252, 32)],
          ![(1025, 36), (1025, 36), (1031, 36), (1254, 36), (1244, 32), (1514, 23), (1488, 13)],
          ![(1031, 36), (1254, 36), (1244, 32), (1514, 23), (1487, 13), (1, 0), (1, 0)],
          ![(1244, 32), (1514, 23), (1487, 13), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1487, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1046, 26), (1819, 26)],
          ![(1025, 26), (1025, 26), (1025, 26), (1046, 26), (1818, 26), (1083, 19), (1, 0)],
          ![(1025, 26), (1046, 26), (1818, 26), (1083, 19), (1, 0), (1, 0), (1, 0)],
          ![(1818, 26), (1083, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | ⋯, ⋯, ⋯, ⋯ =>
    ![![![(1025, 56), (1025, 56), (1025, 56), (1043, 56), (1707, 56), (1703, 50), (1398, 40)],
          ![(1025, 56), (1042, 56), (1650, 56), (1480, 50), (1197, 40), (1189, 30), (1189, 20)],
          ![(1649, 56), (1474, 50), (1191, 40), (1183, 30), (1183, 20), (1, 0), (1, 0)],
          ![(1191, 40), (1183, 30), (1183, 20), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1183, 20), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1183, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 46), (1025, 46), (1025, 46), (1027, 46), (1109, 46), (1352, 44), (1808, 36)],
          ![(1025, 46), (1027, 46), (1108, 46), (1326, 44), (1750, 36), (1670, 26), (1667, 16)],
          ![(1108, 46), (1326, 44), (1748, 36), (1668, 26), (1665, 16), (1, 0), (1, 0)],
          ![(1748, 36), (1668, 26), (1665, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1665, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1034, 36), (1358, 36), (1092, 31)],
          ![(1025, 36), (1025, 36), (1034, 36), (1356, 36), (1084, 31), (1506, 22), (1487, 12)],
          ![(1034, 36), (1356, 36), (1084, 31), (1506, 22), (1487, 12), (1, 0), (1, 0)],
          ![(1084, 31), (1506, 22), (1487, 12), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1487, 12), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1055, 26), (1108, 25)],
          ![(1025, 26), (1025, 26), (1025, 26), (1055, 26), (1107, 25), (1029, 18), (1, 0)],
          ![(1025, 26), (1055, 26), (1107, 25), (1029, 18), (1, 0), (1, 0), (1, 0)],
          ![(1107, 25), (1029, 18), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | ⋯, ⋯, ⋯, ⋯ =>
    ![![![(1025, 56), (1025, 56), (1025, 56), (1029, 56), (1167, 56), (1274, 53), (1224, 44)],
          ![(1025, 56), (1029, 56), (1167, 56), (1273, 53), (1222, 44), (1189, 34), (1188, 24)],
          ![(1167, 56), (1273, 53), (1222, 44), (1189, 34), (1188, 24), (1188, 14), (1, 0)],
          ![(1222, 44), (1189, 34), (1188, 24), (1188, 14), (1, 0), (1, 0), (1, 0)],
          ![(1188, 24), (1188, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1188, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 46), (1025, 46), (1025, 46), (1025, 46), (1029, 46), (1167, 46), (1274, 43)],
          ![(1025, 46), (1025, 46), (1029, 46), (1167, 46), (1273, 43), (1222, 34), (1189, 24)],
          ![(1029, 46), (1167, 46), (1273, 43), (1222, 34), (1189, 24), (1188, 14), (1, 0)],
          ![(1273, 43), (1222, 34), (1189, 24), (1188, 14), (1, 0), (1, 0), (1, 0)],
          ![(1189, 24), (1188, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1188, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1025, 36), (1029, 36), (1167, 36)],
          ![(1025, 36), (1025, 36), (1025, 36), (1029, 36), (1167, 36), (1273, 33), (1222, 24)],
          ![(1025, 36), (1029, 36), (1167, 36), (1273, 33), (1222, 24), (1189, 14), (1, 0)],
          ![(1167, 36), (1273, 33), (1222, 24), (1189, 14), (1, 0), (1, 0), (1, 0)],
          ![(1222, 24), (1189, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1190, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1029, 26)],
          ![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1029, 26), (1167, 26), (1273, 23)],
          ![(1025, 26), (1025, 26), (1029, 26), (1167, 26), (1273, 23), (1222, 14), (1, 0)],
          ![(1029, 26), (1167, 26), (1273, 23), (1222, 14), (1, 0), (1, 0), (1, 0)],
          ![(1273, 23), (1222, 14), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1258, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | ⋯, ⋯, ⋯, ⋯ =>
    ![![![(1025, 56), (1025, 56), (1025, 56), (1031, 56), (1229, 56), (1049, 52), (1214, 43)],
          ![(1025, 56), (1031, 56), (1229, 56), (1048, 52), (1212, 43), (1188, 33), (1188, 23)],
          ![(1229, 56), (1048, 52), (1212, 43), (1188, 33), (1188, 23), (1188, 13), (1, 0)],
          ![(1212, 43), (1188, 33), (1188, 23), (1188, 13), (1, 0), (1, 0), (1, 0)],
          ![(1188, 23), (1188, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1188, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 46), (1025, 46), (1025, 46), (1025, 46), (1031, 46), (1229, 46), (1049, 42)],
          ![(1025, 46), (1025, 46), (1031, 46), (1229, 46), (1048, 42), (1212, 33), (1188, 23)],
          ![(1031, 46), (1229, 46), (1048, 42), (1212, 33), (1188, 23), (1188, 13), (1, 0)],
          ![(1048, 42), (1212, 33), (1188, 23), (1188, 13), (1, 0), (1, 0), (1, 0)],
          ![(1188, 23), (1188, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1188, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1025, 36), (1031, 36), (1229, 36)],
          ![(1025, 36), (1025, 36), (1025, 36), (1031, 36), (1229, 36), (1048, 32), (1212, 23)],
          ![(1025, 36), (1031, 36), (1229, 36), (1048, 32), (1212, 23), (1188, 13), (1, 0)],
          ![(1229, 36), (1048, 32), (1212, 23), (1188, 13), (1, 0), (1, 0), (1, 0)],
          ![(1212, 23), (1188, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1189, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]],
        ![![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1031, 26)],
          ![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1031, 26), (1229, 26), (1048, 22)],
          ![(1025, 26), (1025, 26), (1031, 26), (1229, 26), (1048, 22), (1212, 13), (1, 0)],
          ![(1031, 26), (1229, 26), (1048, 22), (1212, 13), (1, 0), (1, 0), (1, 0)],
          ![(1048, 22), (1212, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1237, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]]
      k
  | ⋯, ⋯, ⋯, ⋯ =>
    Matrix.vecCons
      ![![(1025, 56), (1025, 56), (1025, 56), (1032, 56), (1287, 56), (1521, 52), (1953, 43)],
        ![(1025, 56), (1032, 56), (1287, 56), (1520, 52), (1952, 43), (1922, 33), (1921, 23)],
        ![(1287, 56), (1520, 52), (1952, 43), (1922, 33), (1921, 23), (1921, 13), (1, 0)],
        ![(1952, 43), (1922, 33), (1921, 23), (1921, 13), (1, 0), (1, 0), (1, 0)],
        ![(1921, 23), (1921, 13), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
        ![(1921, 15), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
      (Matrix.vecCons
        ![![(1025, 46), (1025, 46), (1025, 46), (1025, 46), (1050, 46), (1996, 46), (1496, 39)],
          ![(1025, 46), (1025, 46), (1050, 46), (1996, 46), (1496, 39), (1291, 29), (1285, 19)],
          ![(1050, 46), (1996, 46), (1496, 39), (1291, 29), (1285, 19), (1, 0), (1, 0)],
          ![(1496, 39), (1291, 29), (1285, 19), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1285, 19), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
          ![(1285, 11), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
        (Matrix.vecCons
          ![![(1025, 36), (1025, 36), (1025, 36), (1025, 36), (1027, 36), (1110, 36), (1372, 34)],
            ![(1025, 36), (1025, 36), (1027, 36), (1110, 36), (1372, 34), (1855, 26), (1772, 16)],
            ![(1027, 36), (1110, 36), (1372, 34), (1855, 26), (1772, 16), (1, 0), (1, 0)],
            ![(1372, 34), (1855, 26), (1772, 16), (1, 0), (1, 0), (1, 0), (1, 0)],
            ![(1772, 16), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
            ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]]
          (Matrix.vecCons
            (Matrix.vecCons ![(1025, 26), (1025, 26), (1025, 26), (1025, 26), (1025, 26), (1032, 26), (1266, 26)]
              (Matrix.vecCons
                (Matrix.vecCons (1025, 26)
                  (Matrix.vecCons (1025, 26)
                    (Matrix.vecCons (1025, 26) (Matrix.vecCons (1032, 26) (Matrix.vecCons (⋯, ⋯) ⋯)))))
                ⋯))
            ⋯)))
      ⋯
  | ⋯, ⋯, ⋯, ⋯ => ⋯
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.entries

/--
info: def leanSphincs.QuantumGame.Multi.Qrpm.upper : leanSphincs.Spec.Profile →
  leanSphincs.QuantumGame.Multi.Policy → Fin 4 → leanSphincs.QuantumGame.Multi.Qrpm.Mode → Fin 6 → Fin 7 → ENNReal :=
fun p l k mode i j =>
  leanSphincs.QuantumGame.Parallel.Certificate.dyad (leanSphincs.QuantumGame.Multi.Qrpm.entries p l k mode i j).1
    (leanSphincs.QuantumGame.Multi.Qrpm.entries p l k mode i j).2
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.QuantumGame.Multi.Qrpm.upper

/-! ## The parameters of the two keys -/

example : @leanSphincs.Params.signatureLimit leanSphincs.standardUsersKey = 340000 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.standardUsersKey = 28 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.standardUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.standardUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.standardUsersKey = 20 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.standardUsersKey = 16 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.standardUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.standardUsersKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.standardUsersKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.standardUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.standardUsersKey = 340 := rfl

example : @leanSphincs.Params.signatureLimit leanSphincs.automatedUsersKey = 32610000 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.automatedUsersKey = 28 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.automatedUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.automatedUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.automatedUsersKey = 28 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.automatedUsersKey = 16 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.automatedUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.automatedUsersKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.automatedUsersKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.automatedUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.automatedUsersKey = 340 := rfl

example : leanSphincs.messageBits = 288 := rfl

/-! ## Signature size, verification and key generation at the two keys

Bytes of a signature, permutations of an accepted verification, and permutations and hash calls of key
generation (`Proof/Configurations.lean`). -/

example (signature : @leanSphincs.Signature leanSphincs.standardUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.standardUsersKey signature).length = 5646 :=
  @leanSphincs.Configurations.size_h28 leanSphincs.standardUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.standardUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.standardUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.standardUsersKey f pk message signature = 829 :=
  @leanSphincs.Configurations.keccak256_h28 leanSphincs.standardUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.standardUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey)) _ _ _ seed) = 565258 :=
  @leanSphincs.Configurations.keygen_h28_b20 leanSphincs.standardUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.standardUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 556041 :=
  @leanSphincs.Configurations.keygenCalls_h28_b20 leanSphincs.standardUsersKey T rfl rfl rfl rfl f seed

example (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.automatedUsersKey signature).length = 5646 :=
  @leanSphincs.Configurations.size_h28 leanSphincs.automatedUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.automatedUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.automatedUsersKey f pk message signature = 829 :=
  @leanSphincs.Configurations.keccak256_h28 leanSphincs.automatedUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.automatedUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey)) _ _ _ seed) = 144703488 :=
  @leanSphincs.Configurations.keygen_h28_b28 leanSphincs.automatedUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.automatedUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 142344192 :=
  @leanSphincs.Configurations.keygenCalls_h28_b28 leanSphincs.automatedUsersKey T rfl rfl rfl rfl f seed

/-! ## The kernel checks every proof

The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
