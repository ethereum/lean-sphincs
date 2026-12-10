# `Proof/V2`: the second security proof (slice 0, sorried skeleton)

The skeleton of the second proof (BLUEPRINT 2026-12-10; PHASE1A with errata 1–8, PHASE1B-v2, SELECTION,
PHASE2-v2 with the floor de-Poissonization of PHASE2-v3, REVIEW-DELTA). It proves the same headline statements as `Proof/Rom/Security.lean`:

```lean
theorem leanSphincs.standardUsers_rom_v2 : SecurityBits standardUsersKey 143 814
theorem leanSphincs.automatedUsers_rom_v2 : SecurityBits automatedUsersKey 143 814
```

Every non-leaf lemma is proved from the leaves. The `sorry`s are only in leaf statements (and in three data
placeholders, listed below). `#print axioms` on both theorems shows `propext, sorryAx, Classical.choice, Quot.sound`.

Build: `lake build LeanSphincsV2`. This library is not a default target. `leanSphincs.lean`, `AxiomsCheck` and
`StatementsCheck` do not import it.

## Module map

| Module | Lines | Content (paper reference) |
|---|---|---|
| `Lib/Expect` | 117 | `expect`, `unif`, `bern` on `PMF`, with linearity, monotonicity and Fubini (`expect_bind`). |
| `Lib/Bellman` | 86 | `Mdp`, adaptive `Strategy`, `badProb`, and **L1** `Mdp.badProb_le` (BLUEPRINT §6.2). Proved. |
| `Front/State` | 324 | `HState` with errata 1, 2, 4, 5, 8: pending multiset with phantom ids, tagged disclosures, cache, signed set, WOTS depth/marks/tickets, flags, landed counter, `bad`. Also `openedIn`/`labIn`/`availIn` (Lemma S's sibling condition), `Covered`, `Near`, `Revealed`, `Compatible`, the classes `IsBad`/`InA`/`InC`/`InU`, the updates, completions `Addition`/`complete`, and the order `HState.Le` (PHASE1B-v2 §1.4, §1.5, §3). |
| `Front/Rows` | 226 | Rates; `StepClass` (P1A §4 table, Erratum 4); `digestLaw`, `signLaw` (P1A §3.7); `KernelRow` (P1A Theorem 4.1 as a kernel decomposition, Erratum 8). |
| `Front/Sibling` | 34 | Lemma S (sibling condition, single flag). |
| `Front/Interface` | 85 | `epsCtr`; the `FrontEnd` structure (BLUEPRINT §5.1–§5.2, P1A Theorem 5.1, PHASE1B-v2 §7, §8.1); the leaf `frontEnd`. |
| `Core/Params` | 128 | `ν, a_p, f_p, γ_p, γ⋆, r_{p,i}, θ, ζ, κ, m, ρ, E_n, M_n` (PHASE1B-v2 §1.1, §1.3). |
| `Core/Armed` | 85 | `B = budget`, `A_C = bellmanA` reused from `Unified/Bellman`; A1, A2 (proved from the existing lemmas), A5, A6. |
| `Core/Functionals` | 108 | Padded `C`, `Ĉ`, `c`, `ĉ`; Lemma 1.2 (a–c); L-Δc. |
| `Core/Potential` | 96 | Class factor, `Ψ₀`, `g`; (M1)–(M4), F-mono, label invariance. |
| `Core/Steps` | 161 | (Row); L-AC with the step ratios; L-I, L-II, L-II with `m = 0`, II-b; L-K; L-T (three rows); L-Δc row. |
| `Core/Push` | 46 | H_push (PHASE1B-v2 §5); base digest row (BD) (§5.4). |
| `Core/Selection` | 180 | Group law of `T_m` (`LoopWalk.grp`), `tExp`, `N₀` (`idMass`), Lemma N0, `N₀min`, `p_Y`, Lemma GR, EX, MT; the cap `Λ` (`ForsPotential.lam`) with its step identity and start value (SELECTION §2–§4). |
| `Core/Risk` | 191 | Completion operators (`viewsAvg`, `phantomsAvg`, `binomAvg`, `compOp`); Def R (`risk`); the standard potential `riskStd = min(1, R + Λ)`; `HState.WF` and the invariant `Inv`; the structure `Supersolution` (BLUEPRINT §4.1 with Erratum 8, monotone in `n` and `k` only); (M5)–(M7). |
| `Core/Lift` | 263 | `Budget`; **the lift for local steps** (proved from H_push, Fubini, (P1), (M6)); sign and digest rows (leaves); `riskStd_step_of_risk` (proved); `supersolutionAuto`, `supersolutionStd` (assembled). |
| `Core/Obl` | 130 | `P, D, S⁻, κ, m, h, Φ⁺` with a `ν` slot; `φ_ν`, `φ_ε`; F1–F4, Lemma Lip; `oblExp`; **(OBL)** (PHASE1B-v2 §8.2–§8.3). |
| `Core/Closing` | 251 | L1 through the projection (`FrontEnd.badProb_le`, proved); Theorem C steps 1–4 (leaves); step 5 arithmetic (proved); `bits_of_bad`, `theoremC_auto`, `theoremC_std` (proved). |
| `Cert/Defs` | 357 | `Statement` and `statementOk` (PHASE2-v3 §4.1, all preconditions, with `z` and the exact `dP = ⌈z√N⌉`); `autoStatement`/`stdStatement`, with `statementOk … = true` by `decide`; fixed-point `mulUp/Dn`, `divUp/Dn`, `expUp/Dn`, `expNegUp/Dn` (§2.8); `pUp`, `pUpOk` (the tail `p_up`, PHASE2-v3 §2.5, from the statement); `phiUp`, `dphiUp` (§3.1); `phi0Lo` (PHASE2-v3 §2.7); `cellsDominate` (§3.4); `intervalsOk` (PHASE2-v3 §2.8); `LawData`, `Certificate`, `lawOk` (placeholder), `check`. Every rounding is `cert.py`'s. |
| `Cert/Data/{Auto,Std}` | 22 each | Certificate data (placeholders). |
| `Cert/Check/{Auto,Std}` | 23 each | `autoCert_ok`, `stdCert_ok` (leaves; `decide +kernel` once the data exists). |
| `Cert/Sound` | 443 | `fxR`; fixed-point leaves with Lemma R (`phi0Lo_le`); the floor `φ₀` (Lemmas F0ν, F0u, proved); the floor de-Poissonization (`poisViewsAvg`, Lemma C, (M), (F), **Proposition DP** `depoisson_floor`, proved); `LawHolds` ((Law) of PHASE1B-v2 §8.3, Poissonized); `law_sound`, `pUp_sound`, `cellsDominate_sound`, `intervalsOk_sound`; **`check_sound`** (proved: the "(Lemma)" chain of §8.3 with PHASE2-v3 §2.6); `obl_auto`, `obl_std`. |
| `Security` | 59 | `landE_eq_one`; `automated_bits`, `standard_bits` (generic in `Params`, like `kept28_bits`/`kept20_bits`); the two headline theorems. |

Total: 24 modules, 3,460 lines. The largest module has 324 lines.

## Composition status

All proved, with leaves as the only sorries:
- `Mdp.badProb_le` (L1);
- `FrontEnd.badProb_le` (L1 through the projection, with the invariant `Inv`);
- `lift_local`, `riskStd_step_of_risk`, `supersolutionAuto`, `supersolutionStd` (the lift, PHASE1B-v2 §6.5 and SELECTION §4.3 "Combined row");
- `risk_le_one`, `risk_of_bad`, `risk_mono_n`, `risk_mono_k`, `risk_mono_k_le`;
- `closing_arith`, `bits_of_bad`, `theoremC_auto`, `theoremC_std` (Theorem C steps 5–6, both profiles);
- `depoisson_floor` (Proposition DP, PHASE2-v3 §2.5, from (M) `viewsAvg_mono_n`, (F) `const_le_viewsAvg` and Lemma C
  `cR_complete_le`);
- `check_sound`, `obl_auto`, `obl_std` (OBL from a passing certificate);
- `automated_bits`, `standard_bits`, `standardUsers_rom_v2`, `automatedUsers_rom_v2`.

Also proved: `armedA_probe` (A1), `armedA_digest` (A2), `armedA_anti_n`, `armedA_anti_C`, `armedA_le_one`,
`HState.le_complete`, `gfun_*` monotonicity wrappers, `one_le_capLam`, `capLam_mono`, `capLam_start` (from the
existing `ForsPotential`/`H0` lemmas), `Inv.init`, `budget_of_lt`, `pAuto_le_one`, `nu_eq`, `nu_le_epsCert`,
`init_not_bad`, `HState.WF.init`, `landE_eq_one`, `autoStatement_ok`, `stdStatement_ok`, `statementOk_nsig`,
`HState.complete_le_complete_add`, `cR_nonneg`, `viewsAvg_le_add`, `viewsAvg_le_const`, `tsum_ofReal_poisWt`,
`phi0_floor_le` (Lemma F0ν, from (F4)), `PhiPlusAt_zero_eq`, `PhiPlusAt_zero_mono_u` (Lemma F0u).

## Sorry inventory

88 `sorry`s. 40 are on the critical path: reachable from the two headline theorems (computed by a constant
traversal). The other 48 are ingredient leaves: the paper's lemmas that the critical leaves' proofs use (for
example, the §4 step lemmas inside `hpush`). Sizes are estimates in Lean lines: S < 50, M 50–200, L 200–600,
XL > 600.

### Critical path (40)

| Leaf | File | Paper reference | Size |
|---|---|---|---|
| `frontEnd` | Front/Interface | BLUEPRINT §5 (H1–H6), P1A Thms 4.1/5.1, errata 1–8, PHASE1B-v2 §7 | XL (the whole front end, phase 4) |
| `epsCtr_le` | Front/Interface | PHASE1B-v2 §8.1 [num] | S–M |
| `KernelRow.probes_le`, `KernelRow.local_frozen` | Front/Rows | P1A Thm 4.1; PHASE1B-v2 §5.2 (P1) | S each |
| `KernelRow.inv_step` | Core/Risk | BLUEPRINT §5.2 invariants, `HState.WF` | M |
| `KernelRow.sign_landed` | Core/Lift | SELECTION §4.4 | S |
| `HState.isBad_mono` | Front/State | PHASE1B-v2 §3 (M1) | M |
| `compOp_le_one`, `compOp_const`, `compOp_mono`, `compOp_congr` | Core/Risk | PHASE1B-v2 §1.5 | S–M each |
| `expect_compOp` | Core/Risk | Fubini; `LoopWalk.grp_eq_mixAp` | M |
| `compOp_le_succ` | Core/Risk | (M6), (M7) | M |
| `compOp_le_succ_k` | Core/Risk | (M5) | M |
| `psi0_le_one`, `psi0_succ_le`, `gfun_complete_mono` | Core/Potential | §1.5, (M4), (M1)–(M2) | M each |
| `hpush` | Core/Push | PHASE1B-v2 §5.3 (row by row) | L (uses Steps, Sibling, Functionals) |
| `lift_sign` | Core/Lift | PHASE1B-v2 §6.1 + SELECTION §4.4 | L |
| `lift_digest_auto` | Core/Lift | PHASE1B-v2 §6.3, SELECTION §7 (MT, EX, Y, BD) | L |
| `lift_digest_std` | Core/Lift | SELECTION §4.3 (GR, N0, BD, cap) | L |
| `pStd_le_one` | Core/Lift | SELECTION §2.2 | S |
| `closing_auto` | Core/Closing | PHASE1B-v2 §8.1 steps 1–4 [num phantom term] | L |
| `closing_std` | Core/Closing | SELECTION §5 steps 1–3 [num] | L |
| `PhiPlusAt_mem`, `PhiPlusAt_mono` (F1), `PhiPlusAt_mono_e` (F4) | Core/Obl | PHASE1B-v2 §8.2, PHASE2-v2 §2.1 | M each |
| `phiNu_lip` | Core/Obl | Lemma Lip, PHASE2-v2 §3.3 | L |
| `coverC_le_coverHat`, `coverHat_le_flagFree` | Core/Functionals | Lemma 1.2(c) | M each |
| `coverC_mono` | Core/Functionals | Lemma 1.2(b); Lemma C of PHASE2-v3 §2.2 (`cR_complete_le`) | M |
| `law_sound` | Cert/Sound | PHASE2-v2 §2.3–§2.7 (Poisson splitting, Chernoff, compound Poisson, grid) | XL |
| `pUp_sound` | Cert/Sound | PHASE2-v2 §2.2, PHASE2-v3 §2.5 (Robbins tail, roundings of `pUp`) | M |
| `cellsDominate_sound` | Cert/Sound | PHASE2-v2 §3.4 | M |
| `intervalsOk_sound` | Cert/Sound | PHASE2-v3 §2.8 (via `phiUp_ge`, `dphiUp_ge`, `phi0Lo_le`, F0ν, F0u) | M–L |
| `lawOk` (def) | Cert/Defs | PHASE2-v2 §7.1 items 3–7 | L (computable checker) |
| `autoCert`, `stdCert` (defs) | Cert/Data | PHASE2-v2 §4.3, §7.2 | generated data |
| `autoCert_ok`, `stdCert_ok` | Cert/Check | PHASE2-v2 §7.1 | `decide +kernel` |

### Ingredient leaves (48)

| File | Leaves | Paper reference | Size |
|---|---|---|---|
| Core/Params | `theta_ge`, `theta_le_one`, `kappa_nu_le_mPar`, `rho_ge`, `Mfac_succ`, `one_le_Mfac` | PHASE1B-v2 §1.3 | S each |
| Core/Armed | `fPE_eq`, `armedA_step` (A5), `armedA_anti_p`, `armedA_cover_step` (A6) | §2 | S–M |
| Core/Functionals | `landing_covered_le`, `landing_coveredNear_le` (1.2(a)), `coverHat_mono` (1.2(b)), `coverC_flag_le` (L-Δc) | §1.4, §4.6 | M each |
| Core/Potential | `Mfac_anti` (M-c), `psi0_anti` (F-mono), `psi0_phantom_le_tagged` (label invariance) | §3, SELECTION §4.2 (i) | M |
| Core/Steps | `row_AC`, `ratio_probe`, `ratio_digest`, `ratio_other`, `row_I`, `row_II`, `row_II_zero`, `IIb_instances`, `LK`, `LT_create`, `LT_deep`, `LT_use`, `LDc` | §4.1–§4.6 | M each |
| Core/Push | `base_digest_row` (BD) | §5.4 | M |
| Front/Sibling | `sibling_single_flag`, `near_single_flag` | Lemma S | M |
| Core/Selection | `idMass_ge_N0`, `idMass_ge_N0min`, `N0min_ge`, `group_row` (GR), `exchange` (EX), `mass_transfer_auto` (MT), `capLam_step` | SELECTION §3, §4.2, §4.3; PHASE1B-v2 §6.2 | M–L |
| Core/Obl | `PhiPlusAt_mono_u` (F2), `SminusAt_eq_P` (F3), `PhiPlus_lip_ge_two` | §8.2 | M |
| Cert/Sound | `expUp_ge`, `expDn_le`, `phiUp_ge`, `dphiUp_ge`, `phi0Lo_le` (Lemma R) | PHASE2-v2 §2.8, §3.1; PHASE2-v3 §2.7 | M each |

## The VCVio port (BLUEPRINT §6.1)

Slice 0 needs nothing from the port. L1 is proved on an abstract `Mdp` (`Lib/Bellman`), not on
`StateT/Compensated.run_compensated`, and the front end (where OracleComp games meet the `Mdp`) is the single leaf
`frontEnd`.

The port becomes necessary when `frontEnd` is proved:
- `run_compensated` and `RandomOracle/{Traversal, ExpectedPotential}` carry an OracleComp adversary to a `Strategy`;
- `AcceptedScan/*`, `ExpectedHit`, `Presampling`, `MarkedReplies` and `BernoulliMoment` support the scan-signer,
  presampling and hit hops (H1–H5).

These go into `Proof/V2/Lib/` in the core's own namespace (`leanSphincs.V2`), not under VCVio names.

The skeleton imports four existing old-core modules:
- `Proof.Unified.Bellman` (`budget`, `bellmanA`);
- `Proof.ScanSigner.Group` (`LoopWalk.grp`, `idMass`);
- `Proof.CoverPotential.FairCoin` (`ForsPotential.lam`, `H0.LmaxOf`, `lam_start_le_pow`);
- `Proof.LazyRun.Saturation` (`spaceReal`).

It also imports trusted or shared modules: `Proof.Scheme.Lemmas`, `Proof.Rom.Game` and `Proof.Own.Verify`. Before
the old core is deleted (phase 6), the reused definitions must move into `Proof/V2/Lib`.

## Deviations and ambiguities

1. **`lakefile.toml`, existing library globs.** `Proof.+` in the `leanSphincs` library would also have captured
   `Proof/V2`. Its globs now list the 24 folders and 2 files of `Proof/` explicitly.
   - The module set is unchanged: 418 modules, the same as the non-V2 files.
   - The default `lake build` reports 7,955 jobs. With the original lakefile it reports 8,003 jobs, of which 48 are
     `Proof.V2` jobs, so it also gives 7,955 without them.
   - The baseline log's 7,956 came from a from-scratch build, which counts one more job.
2. **`ĉ = 0`.** The digest branch `(2 − c − ν)/ĉ` of `m` is absent on paper (`+∞`). `mBranch` and `mAt` use `1`,
   which the `1/1261` branch dominates.
3. **The cap `Lmax(x)`** is the existing `H0.LmaxOf x = 65⌈x/(64M)⌉ + 2^15`, not SELECTION's
   `⌈(65/64)λx⌉ + 2^15`. They agree up to rounding, and `LmaxOf ≥` the paper's value. `capLam_start` is
   `Λ(0, x) ≤ 2^-512` (the existing `lam_start_le_pow`), not SELECTION's `2^-732.9`. The closing has room for it.
4. **The invariant `Inv`** (`Core/Risk`) is `p + n ≤ x`, `cachedCount σ m + n ≤ x` for every `m` (this gives
   `ω_m < ½` on automated; BLUEPRINT §5.2 lists `|pending| + n ≤ x`), and `HState.WF`:
   - `cachedMsgs` is exactly the set of messages with a cached randomizer (so `liveMsgs` is the unsigned messages
     with a nonempty cache);
   - cached hits and pending elements correspond one to one (`⟨real m R, v⟩ ∈ pending ↔ cache m R = hit v`), so a
     real state has no phantom ids;
   - for every unsigned `m`, `hitCount σ m ≤ L` (SELECTION §2.3; Lemma N0 needs it). It holds on both profiles.

   Without `WF` the sign and digest rows are false (a hit of a non-live message, or hits not counted by `L`).
   `Supersolution.mono_n` and `step` assume `Inv`; `KernelRow.inv_step` (leaf) preserves it; `Inv.init` is
   proved. Completed states carry `PhantomsDisclosed` (each pending phantom has its own disclosure), which
   `psi0_phantom_le_tagged` and `exchange` assume.
5. **Pending elements** are a `Multiset` with phantom ids (`PendingId.phantom`). Phantoms carry no `(m, R)`.
   `|D| ≥ 2` and similar side conditions of P1A are carried by the `bad` flag through the kernel rows.
6. **The front end is one existential leaf** (`frontEnd : Nonempty FrontEnd`). The structure fixes the interface:
   - the projection;
   - the classification, with `cost`/`signs` equal to the class's;
   - kernel rows at non-bad states;
   - the reduction `Adv ≤ ofReal(q/2^256 + ε_ctr) + badProb` for a strategy within `q + verifierHashCalls`
     paid steps and `N` signatures.

   `ε_ctr` is the closed form `2^29(1 − 2^-10.7476)^(2^32) ≈ 2^-3,605,016.5`, not the exact failure probability.
   The exact per-counter success rate is `2^-10.7475045…`, so the exponent `10.7476` (not the paper's rounded
   `10.7475`, which gives a value below the true `P(bad₀) ≈ 2^-3,605,256.1`) makes `ε_ctr` an upper bound.
   `epsCtr_le` (`≤ 2^-3,605,000`) still holds. `frontEnd` assumes only `H = 28`, `k = 16`, `a = 10`:
   `numChains = 36` and hence `neighborBound + 1 = 1261` hold for every key (`numChains_eq`). The `classify`
   docstring requires steps whose named successors coincide (a leaf probe with `t ∈ skH`) to be routed to
   `hitOnly`.
7. **Weakened standard closing terms.** `closing_std` states the `Y` tail as `2u·2^-140` and the phantom term as
   `u·2^-128`, weaker than SELECTION's `2u·2^-146.0` and `u·2^-128.8`. `closing_arith` still closes.
8. **Data placeholders.** `lawOk` (the law recomputation), `autoCert` and `stdCert` are `def … := sorry`. Until
   they are written, `autoCert_ok`, `stdCert_ok` and `law_sound` are statements about opaque functions. The
   checker otherwise exists:
   - statement, fixed point, `φ`/`dφ` bounds, cells, intervals;
   - `statementOk` checks every PHASE2-v3 §4.1 precondition, including the exact `dP = ⌈z√N⌉`
     (`z = 3`: 17,132; `z = 5/2`: 1,458), `Λ > N_sig − 1` and `dP ≤ N_sig − 1`. It passes by `decide`.

   `check` also computes `p_up` from the statement (`pUp`), asserts `p_up < 1` and that the certificate's `tau`
   equals it, and asserts `G ≤ 128`. Only the floor de-Poissonization is implemented; `cert.py`'s `plain` mode is
   the floor with `φ₀_lo = 0`.
9. **Atom positions** are fixed-point at `2^128`, rounded up (PHASE2-v2 keeps geometric-grid positions exact).
   Rounding up preserves tail domination (PHASE2-v2 §2.7).
10. **`set_option exponentiation.threshold 600`** appears on three closing lemmas in `Core/Closing`, so `norm_num`
    can evaluate `(1/2)^302`, `(1/2)^450` and `(1/2)^512`. `CoverPotential/FairCoin` sets the same option.
11. **`Inv`'s cache clause and `Budget`** (`x + 1 ≤ S/2`) replace the paper's `x < S/2`. They are equivalent on
    `x < 2^143`.
12. **`KernelRow` for `noop`/`free`/`signRepeat`** is `PMF.pure σ`. `signRepeat` uses a signature (`signs = 1`),
    and the lift pays it with (M5).
13. **The key's shape is a hypothesis of the rows.** `hpush`, `LDc`, `lift_local`, `lift_sign`, `lift_digest_*`,
    `supersolutionAuto`/`Std` assume `totalHeight = 28`, `forsTrees = 16`, `forsHeight = 10`; the standard-only
    `lift_digest_std`, `supersolutionStd`, `pStd_le_one`, `N0min_ge` also assume `subtreeHeight = 20` (and `N0min_ge`
    `totalHeight = 28`). For general `Params` they are false (e.g. `H = 5, k = 1, a = 2`: one flag raises `C` by
    `2^-7 ≫ ρν`; `N0min_ge` fails at `b = 16`).
14. **Targets in (Row)** (`Core/Steps`). `targetMass μ τ' n` is the mass of non-bad outcomes with `Ψ₀(s, n) <
    Ψ₀(τ', n)`; every other non-bad outcome is a stay (PHASE1B-v2 §4: "the stay state … possibly with one more
    excluded value"). `Outcomes` uses the same split. Counting every outcome `≠ τ'` as a target (the first
    version) made the L-I/L-II hypotheses unattainable for harmless landings. `row_II_zero` needs no condition on
    targets.
15. **Lemma MT** is stated additively (`G' + νF(∅) = G + νF(sel)`), with no misses in `m`'s cache (automated,
    `λ = 1`), avoiding `ℝ≥0∞` truncated subtraction.
16. **`expNegUp`** returns `1` (`2^-128 ≥ e^-x`) for `x ≥ 256`, so that `decide +kernel` never squares huge numbers;
    only `expNegDn` may return `0`.
17. **Notes for later slices (no change now).** `tExp` folds the live messages' groups over `Finset.toList`, so its
    proofs must show the result is independent of the list order (the groups commute: independent draws).
    `LawHolds` quantifies over `φ` at the Poissonized law `poisViewsAvg` (a `Pois(Λ)` mixture of `viewsAvg`);
    `law_sound`'s proof still needs Poisson splitting to reach PHASE2-v2's per-instance iid `Pois(Λ/L)` loads.
18. **Agreement with `cert.py`** (PHASE2-v3 `lab/p2v3/rig`). The fixed-point functions reproduce `cert.py`'s values
    bit for bit: `halvings` is the least `k` with `⌈x/2^k⌉ ≤ 2^122` (`fx._reduce`), `D = e^{−c(1+cε)u}` and
    `c(1+cε)` are rounded once from the exact product (`ccuUp`, `ccuDn`), `dphiUp`'s exponent is
    `⌈⌈κu₁⌉/m⌉`, `intervalOk` asserts `T(u₁) > 0`, `cellsDominate` asserts at least one cell, and `mPos` rejects a
    cell top with `0 < m < 2^-128`, where `cert.py` raises. `expNegUp`'s cap (`1` from `256`) equals `cert.py`'s
    uncapped `⌈2^256/exp_dn(x)⌉` there. The two checkers differ only where `check` is stricter by construction:
    `G ≤ 128`, cell tops on the `2^-G` grid, endpoints on the `2^-40` grid (the JSON format), `slackExp = 109`, and
    no `plain` mode.
