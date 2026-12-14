module

public import Proof.Qrom.Multi.Stable
public import Proof.Qrom.Multi.Fresh
public import Proof.Qrom.Multi.Forecast
public import Proof.Quantum.Multi.Layer

@[expose] public section

/-!
# The concrete reserve book of `n` users

On a committed sector `H` the grouped induction carries, on the one global register `Storeₙ n`,
the record `j : Fin n → Journal` (one journal per user) and the classical context
`(l, t) : Multi.Log n × Keyed.Memo (Keyed.Key n)` (the chronological tagged log of all attempts and
the tagged memo). The book is the forecast-averaged book `tapeBook` of

* the disclosures `seenₙ j` of the journals,
* the bank event `eventₙ p A w H j d`, the frozen global target operator at completed disclosures
  `d` (`evₙ`),
* the rate `6 rateₙ p d` (`rateₙ6`), the fresh rate of one global layer,
* the validity `validₙ`: every user's journal fits its projected log and memo slice (`Fitsₙ`), and
  the register is stable (`Stableₙ`: global hardware, no decompressed `⊥`, the fixed trial
  sector, every page's scan reported),
* verifier coefficient `4096` and fixed terminal amplitude `2^-44`.

`bookOf T res` is the book of any forecast completion; `poolBook` (one pooled residual) and
`sepBook` (one residual per user) are the two forecasts of the **same** pruned process.

* `evₙ_mono`, `rateₙ6_mono`: both payoffs are monotone in the completed disclosures;
* `mass_le_bank`: terminal domination of the current event by the bank;
* `rate_start`: at empty journals the rate is the forecast of the empty disclosures.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Assembly Qrom.Assembly.Staged
  StaticWave.Cut
open scoped ENNReal

section types

variable (p : Profile) (n : ℕ)

/-- The register of the book: the global comparison register. -/
noncomputable abbrev BookD : QReg := (@oracleₙ p.params n).D

/-- The classical context: the chronological tagged log and the tagged memo. -/
abbrev BookC : Type := Multi.Log n × Keyed.Memo (Keyed.Key n)

/-- The record: one journal per user. -/
abbrev BookH : Type := Fin n → @Journal p.params

end types

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
  (H : Address → DigestResponse)

/-- **The bank event family**: the mass of the frozen global target event of the record at the
completed disclosures. -/
noncomputable def evₙ : BookH p n → (Fin n → Multiset (@ForsPrice.View p.params)) →
    ∀ {B : QReg}, SubState (B × BookD p n) → ℝ≥0∞ :=
  letI := p.params
  massEv fun j d ↦ eventₙ p A w H j d

/-- **The rate**: six times the global fresh rate of the completed disclosures. -/
noncomputable def rateₙ6 (d : Fin n → Multiset (@ForsPrice.View p.params)) : ℝ≥0∞ :=
  6 * rateₙ p d

/-- **Validity** of a record, a context and a register state; the residual capacity is unused. -/
def validₙ {Q : Type} : ∀ {B : QReg}, BookH p n → BookC n → (Q → ℕ) →
    SubState (B × BookD p n) → Prop :=
  fun j cl _ ρ ↦
    @Fitsₙ p.params n (fun u ↦ pageValid p (A u) (w u) H) (fun u ↦ pageReply p (A u) (w u)) j
      cl.1 cl.2 ∧ Stableₙ p A w H j ρ

/-- **The book of a forecast completion** `T` at residual map `res`. -/
noncomputable def bookOf {Q : Type} (T : Tapes n (@ForsPrice.View p.params))
    (res : (Q → ℕ) → T.Res) : ReserveBook (BookD p n) (BookC n) (BookH p n) Q :=
  tapeBook T res (@seenₙ p.params n) (evₙ p A w H) (rateₙ6 p) (validₙ p A w H) 4096 (2 ^ 44)⁻¹

/-- **The pooled book**: one residual capacity for all users. -/
noncomputable def poolBook : ReserveBook (BookD p n) (BookC n) (BookH p n) Unit :=
  letI := p.params
  bookOf p A w H (Tapes.pooled n ForsPrice.View) pooledRes

/-- **The separate book**: one residual capacity per user. -/
noncomputable def sepBook : ReserveBook (BookD p n) (BookC n) (BookH p n) (Fin n) :=
  letI := p.params
  bookOf p A w H (Tapes.separate n ForsPrice.View) separateRes

variable {p A w H}

section laws

variable {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res}

theorem bookOf_valid {B : QReg} {j : BookH p n} {cl : BookC n} {cap : Q → ℕ}
    {ρ : SubState (B × BookD p n)} :
    (bookOf p A w H T res).valid j cl cap ρ ↔
      @Fitsₙ p.params n (fun u ↦ pageValid p (A u) (w u) H) (fun u ↦ pageReply p (A u) (w u)) j
        cl.1 cl.2 ∧ Stableₙ p A w H j ρ :=
  Iff.rfl

theorem bookOf_bank {B : QReg} (j : BookH p n) (cap : Q → ℕ) (ρ : SubState (B × BookD p n)) :
    (bookOf p A w H T res).bank j cap ρ =
      T.expect (res cap) (@seenₙ p.params n j) fun d ↦ evₙ p A w H j d ρ :=
  rfl

theorem bookOf_rate (j : BookH p n) (cap : Q → ℕ) :
    (bookOf p A w H T res).rate j cap = T.expect (res cap) (@seenₙ p.params n j) (rateₙ6 p) :=
  rfl

theorem bookOf_verify : (bookOf p A w H T res).verify = 4096 := rfl

theorem bookOf_fixed : (bookOf p A w H T res).fixed = (2 ^ 44)⁻¹ := rfl

end laws

theorem evₙ_eq {B : QReg} (j : BookH p n) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (ρ : SubState (B × BookD p n)) :
    evₙ p A w H j d ρ = letI := p.params; mass (eventₙ p A w H j d) ρ :=
  rfl

/-- The event is monotone in the completed disclosures. -/
theorem evₙ_mono {B : QReg} (j : BookH p n) (ρ : SubState (B × BookD p n)) :
    Monotone fun d ↦ evₙ p A w H j d ρ := fun _ _ h ↦ by
  let _ := p.params
  exact mass_subset _ ρ (eventₙ_mono fun u ↦ h u)

theorem rateₙ6_mono : Monotone (rateₙ6 p (n := n)) := fun _ _ h ↦ by
  unfold rateₙ6
  gcongr
  exact rateₙ_mono p fun u ↦ h u

theorem rateₙ6_ne_top (d : Fin n → Multiset (@ForsPrice.View p.params)) : rateₙ6 p d ≠ ⊤ :=
  ENNReal.mul_ne_top (by norm_num) (rateₙ_ne_top p d)

/-- The rate is the fresh rate of `Forecast` at `x = 2^-160`. -/
theorem rateₙ6_eq_freshRate (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    rateₙ6 p d = @freshRate p.params n (2 ^ 160)⁻¹ d :=
  rfl

section terminal

variable {Q : Type} {T : Tapes n (@ForsPrice.View p.params)} {res : (Q → ℕ) → T.Res}

/-- **Terminal domination**: the current global event is below the bank. -/
theorem mass_le_bank {B : QReg} (j : BookH p n) (cap : Q → ℕ) (ρ : SubState (B × BookD p n)) :
    (letI := p.params; mass (eventₙ p A w H j (@seenₙ p.params n j)) ρ) ≤
      (bookOf p A w H T res).bank j cap ρ :=
  let _ := p.params
  current_le_tapeBank (evₙ_mono j ρ)

/-- The current rate is below the forecast rate. -/
theorem rateₙ6_le_rate (j : BookH p n) (cap : Q → ℕ) :
    rateₙ6 p (@seenₙ p.params n j) ≤ (bookOf p A w H T res).rate j cap :=
  let _ := p.params
  current_le_tapeRate rateₙ6_mono j cap

/-- **The rate at empty journals** is the forecast of the empty disclosures. -/
theorem rate_start (cap : Q → ℕ) :
    (bookOf p A w H T res).rate (fun _ ↦ @Journal.start p.params) cap =
      T.expect (res cap) 0 (rateₙ6 p) :=
  rfl

end terminal

end leanSphincs.QuantumGame.Multi.Shared

end
