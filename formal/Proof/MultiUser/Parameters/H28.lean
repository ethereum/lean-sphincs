module

public import Proof.MultiUser.Parameters.Fors16x10

@[expose] public section

/-!
# Height 28 with FORS 16 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 28` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 348900` for the standard profile and
`b = 28`, `r = 34845500` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is checked
by the kernel; `Search.certificate` found the tunings.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`563 / 1000 / 2^138` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 10) (r := 348900)
      { θ := 1 / 2 ^ 112, σ := 407, L := 40, pb := 8, pt := 8 } (563 / 1000 / 2 ^ 138) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`851 / 1000 / 2^140` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 10) (r := 34845500)
      { θ := 5 / 2 ^ 116, σ := 481, L := 40, pb := 8, pt := 8 } (851 / 1000 / 2 ^ 140) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`981 / 1000 / 2^134` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 20) (r := 348900)
      { θ := 5 / 2 ^ 109, σ := 890, L := 40, pb := 8, pt := 8 } (981 / 1000 / 2 ^ 134) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`796 / 1000 / 2^136` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 20) (r := 34845500)
      { θ := 1 / 2 ^ 109, σ := 854, L := 40, pb := 6, pt := 8 } (796 / 1000 / 2 ^ 136) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`910 / 1000 / 2^130` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 30) (r := 348900)
      { θ := 5 / 2 ^ 105, σ := 1278, L := 40, pb := 8, pt := 8 } (910 / 1000 / 2 ^ 130) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`669 / 1000 / 2^132` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 30) (r := 34845500)
      { θ := 1 / 2 ^ 105, σ := 1328, L := 40, pb := 8, pt := 8 } (669 / 1000 / 2 ^ 132) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`549 / 1000 / 2^126` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 40) (r := 348900)
      { θ := 7 / 2 ^ 102, σ := 1733, L := 40, pb := 8, pt := 8 } (549 / 1000 / 2 ^ 126) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`542 / 1000 / 2^129` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 40) (r := 34845500)
      { θ := 3 / 2 ^ 104, σ := 1706, L := 40, pb := 6, pt := 8 } (542 / 1000 / 2 ^ 129) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
