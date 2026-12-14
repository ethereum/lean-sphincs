module

public import Proof.Qrom.NoDirect.Tree
public import Proof.Qrom.NoDirect.Compile
public import Proof.Quantum.Games.Compare

@[expose] public section

/-!
# A signing-only tree wins at most the classical game's advantage

At fixed tables `H`, `X` and seed `s`, the compiled adversary `adv p t` of a signing-only tree,
internalized and run against the typed signer, is deterministic: it returns the typed run
`typedRun` of the tree (`phase_compile`). Under `Fits 0 n` the byte run `run` of the tree against
the honest party is the encoding of that typed run: the same requests, the encoded answers, and a
forgery whose decoding is the typed forgery (`run_typedRun`). A winning byte forgery has `SIG`
bytes, so the typed forgery wins the typed game (`flag_le_win`); averaging and `romWin_embed`
give the classical game's advantage (`transfer`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrom.NoDirect

open Spec Model QuantumBridge Quantum.Codec RomClassical _root_.Quantum.Qrom

variable (p : Profile)

/-- The typed run of a tree against a typed signer: the decoded forgery and the typed transcript,
each answer read back in bytes through `encSignature`. -/
def typedRun (sgn : Message → Option (@Signature p.params)) :
    Reverse.Tree → @SignedMessage p.params × QueryLog (@SigningSpec p.params)
  | .done f => (decForgery p f, [])
  | .direct _ _ _ => (decForgery p dummy, [])
  | .sign m k =>
      let z := typedRun sgn (k ((sgn (decMessage m)).map (@encSignature p.params)))
      (z.1, (⟨decMessage m, sgn (decMessage m)⟩ : (_ : Message) × Option (@Signature p.params)) ::
        z.2)

variable {p}

/-- **The internalized compiled tree is deterministic**: with the short ports answered by the
tables and the requests by a fixed signer, it returns the typed run. -/
theorem phase_compile (H : Address → DigestResponse) (X : Address → ExpansionResponse)
    (sgn : Message → Option (@Signature p.params)) (T : Reverse.Tree)
    (c : @Quantum.RomAverage.Cache p.params) :
    simulateQ (Quantum.RomAverage.answerImpl H X)
        (phase sgn ((simulateQ (@Quantum.RomAverage.internalImpl p.params digestEquiv
          (expansionEquiv p)) (compile p T)).run' c)) =
      pure (typedRun p sgn T) := by
  induction T generalizing c with
  | done f => simp [compile_done, typedRun, RomClassical.phase_pure]
  | direct i x k _ => simp [compile_direct, typedRun, RomClassical.phase_pure]
  | sign m k ih =>
    rw [compile_sign, signQuery, simulateQ_bind, simulateQ_spec_query]
    simp only [Quantum.RomAverage.internalImpl, StateT.run'_eq, StateT.run_bind,
      StateT.run_monadLift, bind_assoc, pure_bind, map_bind]
    rw [RomClassical.phase_query_bind_inr]
    simp only [← StateT.run'_eq]
    rw [simulateQ_map, ih, map_pure]
    rfl

/-- **The byte run of a signing-only tree is the encoded typed run**, after any log. -/
theorem run_typedRun (h : Honest) (sgn : Message → Option (@Signature p.params))
    (hs : ∀ m, h.sign m = (sgn (decMessage m)).map (@encSignature p.params)) {T : Reverse.Tree}
    {n : ℕ} (hT : T.Fits 0 n) (l : Log) :
    ∃ F, run T h l = (F, l ++ logOf p (typedRun p sgn T).2) ∧
      decForgery p F = (typedRun p sgn T).1 ∧ (typedRun p sgn T).2.length ≤ n := by
  induction T generalizing n l with
  | done f => exact ⟨f, by simp [run, typedRun, logOf], rfl, Nat.zero_le _⟩
  | direct i x k _ => exact absurd hT.1 (by omega)
  | sign m k ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih ((sgn (decMessage m)).map (@encSignature p.params))
      (hT.2 _) (l ++ [(m, h.sign m)])
    refine ⟨F, ?_, h2, ?_⟩
    · rw [run]
      rw [hs m] at h1 ⊢
      rw [h1]
      simp [typedRun, logOf, reqOf_decMessage]
    · have := hT.1
      simp only [typedRun, List.length_cons]
      omega

/-- At fixed tables and seed, a signing-only tree wins at most as often as the embedded compiled
adversary. -/
theorem flag_le_win (t : PK → Reverse.Tree) (hf : ∀ pk, (t pk).Fits 0 p.limit)
    (H : Address → DigestResponse) (X : Address → ExpansionResponse) (s : Seed) :
    flag (wins (honest p s (romHashes address H X))
        (run (t (honest p s (romHashes address H X)).pk) (honest p s (romHashes address H X)) [])) ≤
      win (romAct H X) (honest p s (romHashes address H X)) (embed p (adv p t)) := by
  by_cases hw : wins (honest p s (romHashes address H X))
      (run (t (honest p s (romHashes address H X)).pk) (honest p s (romHashes address H X)) [])
  swap
  · rw [flag_false hw]
    exact zero_le
  rw [flag_true hw, embed_win]
  have hi : internalized p (adv p t) (romKeys p address H X s).1 =
      (simulateQ (@Quantum.RomAverage.internalImpl p.params digestEquiv (expansionEquiv p))
        (compile p (t (@encPublicKey p.params (romKeys p address H X s).1)))).run' ∅ := rfl
  rw [hi, phase_compile, prEvent_eq_one_of_forall_mem_support]
  intro z hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rw [rom_pk] at hw
  obtain ⟨⟨r, sig⟩, hrun, hdec, hlen⟩ := run_typedRun (honest p s (romHashes address H X))
    (signOf p (romKeccak address H) (romShake address X p) (romKeys p address H X s).2)
    (rom_sign p address H X s) (hf (@encPublicKey p.params (romKeys p address H X s).1)) []
  rw [hrun, List.nil_append, wins_iff (hashesAgree_rom address H X p)] at hw
  obtain ⟨-, hv, hc⟩ := hw
  have hL : @SigningTranscript.Valid p.params
      (typedRun p (signOf p (romKeccak address H) (romShake address X p)
        (romKeys p address H X s).2) (t (@encPublicKey p.params (romKeys p address H X s).1))).2 :=
    (hlen.trans_eq (signatureLimit_eq p).symm)
  simp only [typedWin, Bool.and_eq_true, decide_eq_true_eq]
  rw [← hdec]
  exact ⟨⟨hL, hc⟩, hv⟩

variable (p) in
/-- **Transfer**: averaged over the hash world, a signing-only deterministic tree wins at most the
classical game's advantage of its compiled adversary. -/
theorem transfer (t : PK → Reverse.Tree) (hf : ∀ pk, (t pk).Fits 0 p.limit) :
    (avg fun w : HashWorld Address ↦
        let h := hashHonest address p w
        flag (wins h (run (t h.pk) h []))) ≤ @Game.forgeAdvantage p.params (adv p t) := by
  rw [← romWin_embed, romWin, romAt, avg_prod]
  refine avg_mono fun H ↦ ?_
  rw [avg_prod]
  refine avg_mono fun X ↦ avg_mono fun s ↦ ?_
  simp only [hashHonest, hashScheme_eq]
  exact flag_le_win t hf H X s

end leanSphincs.QuantumGame.Qrom.NoDirect

end
