module

public import Proof.Spec.Transport
public import Proof.Spec.LiftRpm
public import Proof.Spec.Decode
public import Proof.Spec.BridgeVerify
public import Proof.Spec.BridgeKeygen
public import Proof.Spec.BridgeSign

@[expose] public section

/-! The scheme of `Scheme/Spec.lean` is the proofs' scheme `Rpm.rpmScheme` in the byte encoding
(`encoding`), so security and correctness carry over (`stronglyUnforgeable_of_rpm`, `correct_of_rpm`). -/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Spec

open Model Rpm

/-- The verifier accepts only a message of 36 bytes and a signature of `SIG` bytes. -/
theorem verify_lengths (H : Hashes Id) (pk m sig : Bytes)
    (h : Id.run (Gen.verify H pk m sig) = true) : m.length = MSG_LEN ∧ sig.length = SIG := by
  unfold Gen.verify at h
  split at h
  · cases h
  · rename_i hlen
    exact ⟨by_contra fun h' ↦ hlen (.inr (.inl h')), by_contra fun h' ↦ hlen (.inr (.inr h'))⟩

/-- Under a fixed permutation, the public key of a seed is the encoding of the proofs' public key. -/
theorem keys_fst (p : Profile) (N : ℕ) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32) :
    (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1 =
      @encPublicKey (p.paramsAt N) (@Seeded.keygenFromSeed (p.paramsAt N) Id _
        (idHash (@keccakOf (p.paramsAt N) σ)) (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ))
        (decSeed s)).1 := by
  have h := keygen_bridge p (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ)
    (hashesAgree_of p N σ) (decSeed s)
  rw [encSeed_decSeed] at h
  exact congrArg Prod.fst h

/-- Under a fixed permutation, what the signer returns under the key of a seed is the encoding of
what the proofs' signer returns. -/
theorem sign_value (p : Profile) (N : ℕ) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN) :
    Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList) =
      Option.map (@encSignature (p.paramsAt N)) (@Seeded.sign (p.paramsAt N) Id _
        (idHash (@keccakOf (p.paramsAt N) σ)) (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ))
        (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
          (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) (decSeed s)).2 (decMessage m)) := by
  have hk := keygen_bridge p (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ)
    (hashesAgree_of p N σ) (decSeed s)
  rw [encSeed_decSeed] at hk
  have hs := sign_bridge p (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ)
    (hashesAgree_of p N σ) (decSeed s) (decMessage m)
  rw [encMessage_decMessage] at hs
  rw [← hs]
  simp only [Id.run]
  rw [hk]

/-- The scheme of a profile as the byte encoding of the proofs' scheme, whatever the limit of its key. -/
noncomputable def encoding (p : Profile) (N : ℕ) :
    Model.Encoding (@rpmScheme (p.paramsAt N)) (scheme p) where
  seed := decSeed
  publicKey := @encPublicKey (p.paramsAt N)
  request := decMessage
  response := Option.map (@encSignature (p.paramsAt N))
  forgery := fun f ↦ (decMessage f.1, decSignature p N f.2)
  seed_uniform := decSeed_uniform
  keysOld := fun σ s ↦ @Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
    (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) s
  signOld := fun σ sk m ↦ @Seeded.sign (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
    (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) sk m
  verifyOld := fun σ pk m signature ↦
    @Concrete.verify (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ)) pk m signature
  keysNew := fun σ s ↦ Id.run (Gen.keygen (hashesOf σ) s.toList p.b)
  signNew := fun σ sk m ↦ Id.run (Gen.sign (hashesOf σ) sk m.toList)
  verifyNew := fun σ pk m signature ↦ Id.run (Gen.verify (hashesOf σ) pk m.toList signature)
  keysOld_eq := @simulateQ_rpm_keygen (p.paramsAt N)
  signOld_eq := @simulateQ_rpm_sign (p.paramsAt N)
  verifyOld_eq := @simulateQ_rpm_verify (p.paramsAt N)
  keysNew_eq := fun σ s ↦ simulateQ_keygen σ s.toList p.b
  signNew_eq := fun σ sk m ↦ simulateQ_sign σ sk m.toList
  verifyNew_eq := fun σ pk m signature ↦ simulateQ_verify σ pk m.toList signature
  publicKey_eq := keys_fst p N
  sign_eq := sign_value p N

/-- Security of the proofs' scheme, whatever the limit `N` of its key, is security of the scheme of
`Scheme/Spec.lean` up to `N` signatures. -/
theorem stronglyUnforgeable_of_rpm (p : Profile) {N slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths (@rpmScheme (p.paramsAt N)) N slack securityBits) :
    StronglyUnforgeableOnPaths (scheme p) N slack securityBits := by
  refine (encoding p N).stronglyUnforgeable (fun σ pk f L hv hw ↦ ?_) h
  dsimp only [encoding] at hv hw ⊢
  obtain ⟨-, hsig⟩ := verify_lengths _ _ _ _ hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey (p.paramsAt N) pk)
      (encMessage (decMessage f.1))
      (@encSignature (p.paramsAt N) (decSignature p N f.2))) = true := by
    rw [encMessage_decMessage, encSignature_decSignature p N _ hsig]
    exact hv
  rw [verify_bridge p (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ)
    (hashesAgree_of p N σ)] at hv'
  refine ⟨hv', ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · have := congrArg encMessage h1
    rw [encMessage_decMessage, encMessage_decMessage] at this
    exact Vector.toList_inj.mp this
  · show Option.map (@encSignature (p.paramsAt N)) x.2 = some f.2
    rw [show x.2 = some (decSignature p N f.2) from h2, Option.map_some,
      encSignature_decSignature p N _ hsig]

/-- Correctness of the proofs' scheme is correctness of the scheme of `Scheme/Spec.lean`. -/
theorem correct_of_rpm (p : Profile) {failure : ℕ → ℝ≥0∞}
    (h : Correct (@rpmScheme p.params) failure) : Correct (scheme p) failure := by
  refine (encoding p p.limit).correct (fun r hr ↦ ?_) (fun σ pk m r signature' hc ↦ ?_) h
  · exact Option.map_eq_none_iff.mp hr
  · dsimp only [encoding] at hc ⊢
    rcases r with _ | signature
    · cases hc
    · refine ⟨signature, rfl, fun hv ↦ ?_⟩
      obtain rfl : signature' = @encSignature p.params signature := (Option.some.inj hc).symm
      rw [← encMessage_decMessage m,
        verify_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p _ σ)]
      exact hv

end leanSphincs.Spec
