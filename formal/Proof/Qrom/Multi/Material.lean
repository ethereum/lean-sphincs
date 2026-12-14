module

public import Model.Quantum.Multi.SufCma
public import Proof.Qrom.Material
public import Proof.Quantum.Multi.Products

@[expose] public section

/-!
# Private material of all users from uniform oracle rows

The extracted expansion rows of the `n` users, `v : Fin n → Option Slot → ExpansionResponse`,
decode to independent uniform public fields `W : Fin n → Word`, PRF keys `k : Fin n → Seed` and
private expansion tables `T : Fin n → Table` (`avg_keys`), so the per-user extracted honest
algorithms have the law of the per-user middle algorithms (`middle_eq`). The PRF rows of the
pair keys, `w : Fin n × Req → DigestResponse`, decode through `Function.curry` to a uniform
vector of private bases `Fin n → Bases` (`avg_bases`).
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Private QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable {n : ℕ}

/-- One extracted row decodes to a uniform triple `(P, k, T)`. -/
theorem avg_keys_triple (f : Word × Seed × Table → ℝ≥0∞) :
    avg (fun v : Option Slot → ExpansionResponse ↦
      f (Qrom.Pof (v none), Qrom.Kof (v none), Qrom.Tof v)) = avg f := by
  rw [Qrom.avg_keys fun P k T ↦ f (P, k, T), avg_prod f]
  exact avg_congr fun P ↦ (avg_prod fun s : Seed × Table ↦ f (P, s)).symm

/-- **All users' keys.** The extracted rows of every user decode to independent uniform public
fields, PRF keys and private expansion tables. -/
theorem avg_keys (f : (Fin n → Word) → (Fin n → Seed) → (Fin n → Table) → ℝ≥0∞) :
    avg (fun v : Fin n → Option Slot → ExpansionResponse ↦
      f (fun u ↦ Qrom.Pof (v u none)) (fun u ↦ Qrom.Kof (v u none)) fun u ↦ Qrom.Tof (v u)) =
      avg fun W ↦ avg fun k ↦ avg fun T ↦ f W k T := by
  have decode := avg_fun (ι := Fin n)
    (fun v : Option Slot → ExpansionResponse ↦ (Qrom.Pof (v none), Qrom.Kof (v none), Qrom.Tof v))
    avg_keys_triple fun c ↦ f (fun u ↦ (c u).1) (fun u ↦ (c u).2.1) fun u ↦ (c u).2.2
  have fields := avg_pi_prod (ι := Fin n)
    fun W (c : Fin n → Seed × Table) ↦ f W (fun u ↦ (c u).1) fun u ↦ (c u).2
  exact decode.trans (fields.trans (avg_congr fun W ↦ avg_pi_prod (ι := Fin n) (f W)))

/-- Exchange the decoded key material of all users for their full extracted expansion rows,
for any payoff. -/
theorem middle_eq (p : Profile) (F : Qrom.Digests → Qrom.Expansions → Honest n → ℝ≥0∞) :
    (avg fun X : Qrom.Expansions ↦ avg fun W : Fin n → Word ↦ avg fun T : Fin n → Table ↦
      avg fun H : Qrom.Digests ↦ avg fun k : Fin n → Seed ↦
        F H X fun u ↦ middle p (Qrom.publicH H) (W u) (k u) (T u)) =
      avg fun H ↦ avg fun X ↦ avg fun v : Fin n → Option Slot → ExpansionResponse ↦
        F H X fun u ↦ Qrom.extracted p (v u) H := by
  conv_rhs => rw [avg_comm]
  refine avg_congr fun X ↦ ?_
  let G := fun H (W : Fin n → Word) (k : Fin n → Seed) (T : Fin n → Table) ↦
    F H X fun u ↦ middle p (Qrom.publicH H) (W u) (k u) (T u)
  have eq (H : Qrom.Digests) :
      (avg fun v : Fin n → Option Slot → ExpansionResponse ↦
        F H X fun u ↦ Qrom.extracted p (v u) H) =
      avg fun W ↦ avg fun T ↦ avg fun k ↦ G H W k T :=
    (avg_keys (G H)).trans (avg_congr fun W ↦ avg_comm _)
  rw [avg_congr eq]
  conv_rhs => rw [avg_comm]
  exact avg_congr fun W ↦ avg_comm _

/-- The PRF rows of every user decode to a uniform vector of private bases. -/
theorem avg_bases_pi (f : (Fin n → Bases) → ℝ≥0∞) :
    avg (fun w : Fin n → Req → DigestResponse ↦ f fun u ↦ Qrom.Rof (w u)) = avg f :=
  avg_fun Qrom.Rof Qrom.avg_bases f

/-- **Bases of all users.** The PRF table on pair keys `(u, m)`, read per user through
`Function.curry`, decodes to a uniform vector of private bases. -/
theorem avg_bases (f : (Fin n → Bases) → ℝ≥0∞) :
    avg (fun w : Fin n × Req → DigestResponse ↦ f fun u ↦ Qrom.Rof (Function.curry w u)) =
      avg f :=
  (avg_curry fun w ↦ f fun u ↦ Qrom.Rof (w u)).trans (avg_bases_pi f)

end leanSphincs.QuantumGame.Multi
