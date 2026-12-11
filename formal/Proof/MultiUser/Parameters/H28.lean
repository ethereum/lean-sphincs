module

public import Proof.MultiUser.Parameters.Fors16x10

@[expose] public section

/-!
# Height 28 with FORS 16 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 28` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 340000` for the standard profile and
`b = 28`, `r = 32610000` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is checked
by the kernel; `Search.certificate` found the tunings.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`510 / 1000 / 2^138` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 10) (r := 340000)
      { θ := 1 / 2 ^ 112, σ := 413, L := 40 } (510 / 1000 / 2 ^ 138) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`660 / 1000 / 2^140` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 10) (r := 32610000)
      { θ := 5 / 2 ^ 116, σ := 478, L := 40 } (660 / 1000 / 2 ^ 140) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`913 / 1000 / 2^134` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 20) (r := 340000)
      { θ := 1 / 2 ^ 107, σ := 825, L := 40 } (913 / 1000 / 2 ^ 134) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`654 / 1000 / 2^136` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 20) (r := 32610000)
      { θ := 7 / 2 ^ 112, σ := 828, L := 40 } (654 / 1000 / 2 ^ 136) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`848 / 1000 / 2^130` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 30) (r := 340000)
      { θ := 5 / 2 ^ 105, σ := 1276, L := 40 } (848 / 1000 / 2 ^ 130) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`987 / 1000 / 2^133` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 30) (r := 32610000)
      { θ := 1 / 2 ^ 106, σ := 1238, L := 40 } (987 / 1000 / 2 ^ 133) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`521 / 1000 / 2^126` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_16_10 (h := 28) (b := 20) (ν := 40) (r := 340000)
      { θ := 3 / 2 ^ 101, σ := 1706, L := 40 } (521 / 1000 / 2 ^ 126) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`932 / 1000 / 2^130` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_16_10 (h := 28) (b := 28) (ν := 40) (r := 32610000)
      { θ := 3 / 2 ^ 104, σ := 1706, L := 40 } (932 / 1000 / 2 ^ 130) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
