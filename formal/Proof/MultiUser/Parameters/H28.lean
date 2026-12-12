module

public import Proof.MultiUser.Parameters.Fors17x10

@[expose] public section

/-!
# Height 28 with FORS 17 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 28` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 89600` for the standard profile and
`b = 28`, `r = 6930000` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is checked
by the kernel; `Search.certificate` found the tunings.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`701 / 1000 / 2^154` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 10) (r := 89600)
      { θ := 1 / 2 ^ 130, σ := 338, L := 40 } (701 / 1000 / 2 ^ 154) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`897 / 1000 / 2^156` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 10) (r := 6930000)
      { θ := 5 / 2 ^ 132, σ := 406, L := 40 } (897 / 1000 / 2 ^ 156) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`889 / 1000 / 2^149` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 20) (r := 89600)
      { θ := 7 / 2 ^ 125, σ := 799, L := 40 } (889 / 1000 / 2 ^ 149) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`961 / 1000 / 2^151` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 20) (r := 6930000)
      { θ := 3 / 2 ^ 127, σ := 718, L := 40 } (961 / 1000 / 2 ^ 151) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`784 / 1000 / 2^144` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 30) (r := 89600)
      { θ := 3 / 2 ^ 119, σ := 1320, L := 40 } (784 / 1000 / 2 ^ 144) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`546 / 1000 / 2^146` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 30) (r := 6930000)
      { θ := 7 / 2 ^ 122, σ := 1320, L := 40 } (546 / 1000 / 2 ^ 146) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`527 / 1000 / 2^140` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 40) (r := 89600)
      { θ := 3 / 2 ^ 115, σ := 1706, L := 40 } (527 / 1000 / 2 ^ 140) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`603 / 1000 / 2^143` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 40) (r := 6930000)
      { θ := 1 / 2 ^ 116, σ := 1706, L := 40 } (603 / 1000 / 2 ^ 143) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
