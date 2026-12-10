import Evm.Proof.Bridge

/-!
# The contract's verifier is the specification's

`cverify`, what the contract computes, holds exactly when the specification's `verify` accepts, for
every hash function.
-/

namespace leanSphincs.Evm
open Spec

theorem verify_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (h32 : ∀ d, (c.keccak d).length = 32)
    (pk m sig : Bytes) (hpk : pk.length = 36) (hm : m.length = 36) (hsig : sig.length = 5646) (off : Word)
    (hs : SigAt c off sig) :
    Id.run (Gen.verify H pk m sig) = true ↔
      cverify c (wordOf (pk.take 18)) (wordOf (pk.drop 18)) (wordOf (m.take 32)) (wordOf (m.drop 32)) off := by
  have hP : (pk.take 18).length = 18 := by simp; omega
  have hr : (pk.drop 18).length = 18 := by simp; omega
  set P := pk.take 18
  set root := pk.drop 18
  set d := c.keccak (digestInput c (wordOf P) (wordOf root) (wordOf (m.take 32)) (wordOf (m.drop 32)) off.toNat)
    with hd'
  have hd : H.keccak256 (sig.take 18 ++ P ++ root ++ Spec.FRAME ++ m) = d := by
    rw [hd', ← hc, digestInput_eq c sig off hs (by omega) P root m hP hr hm]
  simp only [Gen.verify, Spec.N, Spec.MSG_LEN]
  have hSIG : Spec.SIG = 5646 := by decide
  have hcond : (pk.length ≠ 2 * 18 ∨ m.length ≠ 36 ∨ sig.length ≠ SIG) = False := by
    rw [hpk, hm, hsig, hSIG]; simp
  simp only [hcond, ite_false]
  rw [idRun_bind, digest_eq H _ _ _ _ d hd (h32 _)]
  -- the trace of the contract
  set T := trace c (wordOf P) (wordOf root) (wordOf (m.take 32)) (wordOf (m.drop 32)) off with hT
  have hd0 : T.d0.toNat = toNat d := ofBytes_toNat d (h32 _)
  have ht0 : T.tree0.toNat = toNat d / 2 ^ 72 % 2 ^ 23 := by
    show ((T.d0 >>> 72) &&& BitVec.ofNat 256 (2 ^ 23 - 1)).toNat = _
    rw [and_mask _ 23 (by norm_num), shr_toNat, hd0]
  have hl0 : T.leaf0.toNat = toNat d / 2 ^ 64 % 2 ^ 5 := by
    show ((T.d0 >>> 64) &&& BitVec.ofNat 256 (2 ^ 5 - 1)).toNat = _
    rw [and_mask _ 5 (by norm_num), shr_toNat, hd0]
  have ht1 : (T.tree0 >>> 5).toNat = toNat d / 2 ^ 72 % 2 ^ 23 / 2 ^ 5 := by rw [shr_toNat, ht0]
  have hl1 : (T.tree0 &&& BitVec.ofNat 256 31).toNat = toNat d / 2 ^ 72 % 2 ^ 23 % 2 ^ 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, and_mask _ 5 (by norm_num), ht0]
  have ht2 : (T.tree0 >>> 5 >>> 18).toNat = toNat d / 2 ^ 72 % 2 ^ 23 / 2 ^ 5 / 2 ^ 18 := by
    rw [shr_toNat, ht1]
  have hl2 : ((T.tree0 >>> 5) &&& BitVec.ofNat 256 262143).toNat = toNat d / 2 ^ 72 % 2 ^ 23 / 2 ^ 5 % 2 ^ 18 := by
    rw [show (262143 : ℕ) = 2 ^ 18 - 1 from rfl, and_mask _ 18 (by norm_num), ht1]
  have htb : toNat d / 2 ^ 72 % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by positivity)
  have hlb : toNat d / 2 ^ 64 % 2 ^ 5 < 2 ^ 5 := Nat.mod_lt _ (by positivity)
  obtain ⟨p0, p1, p2⟩ := positions _ _ htb hlb
  -- the slices of the signature
  have sF : List.take (K * (A + 1) * 18) (List.drop 18 sig) = (sig.drop 18).take (16 * 198) := rfl
  have s0 : List.take (4 + V * 18 + 5 * 18) (List.drop (18 + K * (A + 1) * 18) sig) =
      (sig.drop 3186).take (652 + 18 * 5) := rfl
  have s1 : List.take (4 + V * 18 + 5 * 18) (List.drop (4 + V * 18 + 5 * 18) (List.drop (18 + K * (A + 1) * 18) sig)) =
      (sig.drop 3928).take (652 + 18 * 5) := by rw [List.drop_drop]; rfl
  have s2 : List.drop (4 + V * 18 + 5 * 18) (List.drop (4 + V * 18 + 5 * 18) (List.drop (18 + K * (A + 1) * 18) sig)) =
      (sig.drop 4670).take (652 + 18 * 18) := by
    rw [List.drop_drop, List.drop_drop, List.take_of_length_le (by simp; omega)]; rfl
  rw [sF, s0, s1, s2]
  dsimp only
  rw [p0]
  dsimp only
  have hF := forsPk_eq H c hc P hP T.tree0 T.leaf0 T.d0 (by omega) (by omega) off sig hs (by omega)
  rw [ht0, hl0, hd0] at hF
  rw [idRun_bind, hF, idRun_bind,
    verifyLayer_eq H c hc h32 P hP _ 0 (by norm_num) T.tree0 T.leaf0 (by omega) (by omega)
      (by rw [p0, ht0, hl0]) off sig hs 3186 5 (by omega) (by norm_num)]
  have hcv : cverify c (wordOf P) (wordOf root) (wordOf (m.take 32)) (wordOf (m.drop 32)) off ↔
      layers c ((wordOf P).bytes.take 8) off (wordOf root) (wordOf P) (wordOf (m.drop 32))
        ((c.keccak ((wordOf P).bytes.take 8 ++ (T.lay0 ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| T.leaf0 <<< 64)).bytes ++
          (List.range 16).flatMap (forsRoot c ((wordOf P).bytes.take 8) T.d0
            (T.lay0 ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| T.leaf0 <<< 64)) off))).take 18)
        T.leaf0 T.lay0 T.tree0 T.tail := Iff.rfl
  have hlay0 : layW P 0 T.tree0 = T.lay0 := by rw [layW_zero]; rfl
  rw [hcv, forsBase, hlay0]
  by_cases h0 : layerOk c ((wordOf P).bytes.take 8) off
    ((c.keccak ((wordOf P).bytes.take 8 ++ (T.lay0 ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| T.leaf0 <<< 64)).bytes ++
      (List.range 16).flatMap (forsRoot c ((wordOf P).bytes.take 8) T.d0
        (T.lay0 ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| T.leaf0 <<< 64)) off))).take 18) T.leaf0 T.lay0 3186
  swap
  · rw [ite_eq_right h0]
    simp only [layers, h0, false_and, iff_false]
    decide
  rw [ite_eq_left h0]
  dsimp only
  set P8 := (wordOf P).bytes.take 8
  set h0v := (c.keccak (P8 ++ (T.lay0 ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| T.leaf0 <<< 64)).bytes ++
      (List.range 16).flatMap (forsRoot c P8 T.d0
        (T.lay0 ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| T.leaf0 <<< 64)) off))).take 18
  rw [show (3186 + 652 : ℕ) = 3838 from rfl]
  set h1v := layerVal c P8 off h0v T.leaf0 T.lay0 3186 3838 5
  have hlay1 : layW P 1 (T.tree0 >>> 5) = (T.tail ||| BitVec.ofNat 256 (1 * 2 ^ 168)) ||| (T.tree0 >>> 5) <<< 104 := rfl
  rw [idRun_bind, verifyLayer_eq H c hc h32 P hP _ 1 (by norm_num) (T.tree0 >>> 5) (T.tree0 &&& BitVec.ofNat 256 31)
      (by omega) (by omega) (by rw [p1, ht1, hl1]) off sig hs 3928 5 (by omega) (by norm_num), hlay1]
  by_cases h1 : layerOk c P8 off h1v (T.tree0 &&& BitVec.ofNat 256 31)
    ((T.tail ||| BitVec.ofNat 256 (1 * 2 ^ 168)) ||| (T.tree0 >>> 5) <<< 104) 3928
  swap
  · rw [ite_eq_right h1]
    exact ⟨fun h ↦ (Bool.false_ne_true h).elim, fun h ↦ absurd h.2.1 h1⟩
  rw [ite_eq_left h1]
  dsimp only
  rw [show (3928 + 652 : ℕ) = 4580 from rfl]
  set h2v := layerVal c P8 off h1v (T.tree0 &&& BitVec.ofNat 256 31)
    ((T.tail ||| BitVec.ofNat 256 (1 * 2 ^ 168)) ||| (T.tree0 >>> 5) <<< 104) 3928 4580 5
  have hlay2 : layW P 2 (T.tree0 >>> 5 >>> 18) =
      (T.tail ||| BitVec.ofNat 256 (2 * 2 ^ 168)) ||| (T.tree0 >>> 5 >>> 18) <<< 104 := rfl
  rw [idRun_bind, verifyLayer_eq H c hc h32 P hP _ 2 (by norm_num) (T.tree0 >>> 5 >>> 18)
      ((T.tree0 >>> 5) &&& BitVec.ofNat 256 262143)
      (by omega) (by omega) (by rw [p2, ht2, hl2]) off sig hs 4670 18 (by omega) (by norm_num), hlay2]
  by_cases h2 : layerOk c P8 off h2v ((T.tree0 >>> 5) &&& BitVec.ofNat 256 262143)
    ((T.tail ||| BitVec.ofNat 256 (2 * 2 ^ 168)) ||| (T.tree0 >>> 5 >>> 18) <<< 104) 4670
  swap
  · rw [ite_eq_right h2]
    exact ⟨fun h ↦ (Bool.false_ne_true h).elim, fun h ↦ absurd h.2.2.1 h2⟩
  rw [ite_eq_left h2]
  dsimp only
  rw [show (4670 + 652 : ℕ) = 5322 from rfl]
  set h3v := layerVal c P8 off h2v ((T.tree0 >>> 5) &&& BitVec.ofNat 256 262143)
    ((T.tail ||| BitVec.ofNat 256 (2 * 2 ^ 168)) ||| (T.tree0 >>> 5 >>> 18) <<< 104) 4670 5322 18
  have hlen : h3v.length = 18 := layerVal_len c h32 _ _ _ _ _ _ _ 17
  show (h3v == root) = true ↔ _
  rw [beq_iff_eq]
  exact ⟨fun h ↦ ⟨h0, h1, h2, (root_eq _ _ hlen hr).2 h, padding P _ hP (by simp; omega)⟩,
    fun h ↦ (root_eq _ _ hlen hr).1 h.2.2.2.1⟩

end leanSphincs.Evm
