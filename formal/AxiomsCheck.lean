import leanSphincs

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanSphincs`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.unforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/-- info: 'leanSphincs.fixedCostsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsStandardUsers

/-- info: 'leanSphincs.fixedCostsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.signingCostStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostStandardUsers

/-- info: 'leanSphincs.signingCostAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostAutomatedUsers

/-- info: 'leanSphincs.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv

/-- info: 'leanSphincs.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv_prEvent

/-- info: 'leanSphincs.seedRecoveryStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryStandardUsers

/-- info: 'leanSphincs.seedRecoveryAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryAutomatedUsers

/-- info: 'leanSphincs.qromUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityStandard

/-- info: 'leanSphincs.qromUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityAutomated

/-- info: 'leanSphincs.romWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_le

/-- info: 'leanSphincs.romWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_half

/-- info: 'leanSphincs.romChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_le

/-- info: 'leanSphincs.romChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_half

/-- info: 'leanSphincs.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.permutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_le

/-- info: 'leanSphincs.permutationWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_half

/-- info: 'leanSphincs.rpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_le

/-- info: 'leanSphincs.rpmChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_half

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityStandard

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityAutomated

/-- info: 'leanSphincs.romWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_standard_le

/-- info: 'leanSphincs.romChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_standard_le

/-- info: 'leanSphincs.romWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_automated_le

/-- info: 'leanSphincs.romChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_automated_le

/-- info: 'leanSphincs.permutationWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_standard_le

/-- info: 'leanSphincs.rpmChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_standard_le

/-- info: 'leanSphincs.permutationWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_automated_le

/-- info: 'leanSphincs.rpmChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_automated_le

/-- info: 'leanSphincs.parallelSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelSecure_one

/-- info: 'leanSphincs.parallelRomAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomAt_one

/-- info: 'leanSphincs.parallelRomChoiceAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoiceAt_one

/-- info: 'leanSphincs.qromParallelChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelChoiceUnforgeability

/-- info: 'leanSphincs.qromParallelUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelUnforgeability

/-- info: 'leanSphincs.qromParallelUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelUnforgeabilityStandard

/-- info: 'leanSphincs.qromParallelUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelUnforgeabilityAutomated

/-- info: 'leanSphincs.qromParallelChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.qromParallelChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromParallelChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelRomAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomAt_le

/-- info: 'leanSphincs.parallelRomChoiceAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoiceAt_le

/-- info: 'leanSphincs.parallelRomWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomWin_le

/-- info: 'leanSphincs.parallelRomChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoiceWin_le

/-- info: 'leanSphincs.parallelRom_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_standard_closed

/-- info: 'leanSphincs.parallelRom_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_automated_closed

/-- info: 'leanSphincs.parallelRomChoice_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_standard_closed

/-- info: 'leanSphincs.parallelRomChoice_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_automated_closed

/-- info: 'leanSphincs.parallelRom_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_grid

/-- info: 'leanSphincs.parallelRomChoice_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_grid

/-- info: 'leanSphincs.parallelRom_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_work_half

/-- info: 'leanSphincs.parallelRomChoice_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_work_half

/-- info: 'leanSphincs.parallelRom_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRom_depth40_half

/-- info: 'leanSphincs.parallelRomChoice_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRomChoice_depth40_half

/-- info: 'leanSphincs.parallelWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelWidth_boundary

/-- info: 'leanSphincs.QuantumGame.Parallel.Choice.secure_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Parallel.Choice.secure_choice

/-- info: 'leanSphincs.QuantumGame.Parallel.secure_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.Parallel.secure_widen

/-- info: 'leanSphincs.parallelPermutationWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_one

/-- info: 'leanSphincs.parallelRpmChoiceWin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_one

/-- info: 'leanSphincs.parallelQrpmSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmSecure_one

/-- info: 'leanSphincs.parallelQrpmChoiceSecure_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceSecure_one

/-- info: 'leanSphincs.parallelQrpmUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmUnforgeability

/-- info: 'leanSphincs.parallelQrpmChoiceUnforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceUnforgeability

/-- info: 'leanSphincs.parallelQrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmUnforgeabilityStandard

/-- info: 'leanSphincs.parallelQrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelQrpmChoiceUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceUnforgeabilityStandard

/-- info: 'leanSphincs.parallelQrpmChoiceUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelQrpmChoiceUnforgeabilityAutomated

/-- info: 'leanSphincs.parallelRpmWin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmWin_eq

/-- info: 'leanSphincs.parallelPermutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_le

/-- info: 'leanSphincs.parallelRpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_le

/-- info: 'leanSphincs.parallelPermutationWin_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_standard_closed

/-- info: 'leanSphincs.parallelPermutationWin_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_automated_closed

/-- info: 'leanSphincs.parallelRpmChoiceWin_standard_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_standard_closed

/-- info: 'leanSphincs.parallelRpmChoiceWin_automated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_automated_closed

/-- info: 'leanSphincs.parallelPermutationWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_grid

/-- info: 'leanSphincs.parallelRpmChoiceWin_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_grid

/-- info: 'leanSphincs.parallelRpmWidth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmWidth_boundary

/-- info: 'leanSphincs.parallelPermutationWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_work_half

/-- info: 'leanSphincs.parallelRpmChoiceWin_work_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_work_half

/-- info: 'leanSphincs.parallelPermutationWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelPermutationWin_depth40_half

/-- info: 'leanSphincs.parallelRpmChoiceWin_depth40_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.parallelRpmChoiceWin_depth40_half

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanSphincs || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"

/-!
## Statement closure

Starting from the type of every theorem of the three quantum statement modules, never from a proof,
the audit below follows every constant through types and definition data, and the module of every
constant from the header of the environment. It fails if a statement depends on a declaration of a
`Proof` module or on a charge predicate, or if a reachable definition belongs to a module outside
`Model`, `Scheme` and `Statements.QuantumBounds`. It also checks imports, direct or not and used or
not: within the library, `Model` and `Scheme` modules may import only `Model` and `Scheme` modules,
and `Statements.QuantumBounds` modules only these and each other. The required theorems of each
statement module are listed by name.
-/

namespace ClosureAudit

open Lean

/-- Roots of the modules of the library. Every other module is external. -/
def libraryRoots : List Name :=
  [`Model, `Scheme, `Statements, `Proof, `Tests, `leanSphincs, `StatementsCheck, `AxiomsCheck]

/-- Statement modules with the theorems each must contain, and the boundary of their closure. -/
structure Config where
  statements : Array (Name × Array Name)
  /-- The module prefixes that may own a definition reachable from a statement. -/
  owners : Array Name := #[`Model, `Scheme, `Statements.QuantumBounds]
  /-- For each definition module prefix, the prefixes of the library modules it may import,
  directly or not. -/
  imports : Array (Name × Array Name) := #[
    (`Model, #[`Model, `Scheme]),
    (`Scheme, #[`Model, `Scheme]),
    (`Statements.QuantumBounds, #[`Model, `Scheme, `Statements.QuantumBounds])]
  /-- The charge predicates, on which no statement may depend. -/
  forbidden : Array Name :=
    #[``leanSphincs.QuantumGame.Bounded, ``leanSphincs.QuantumGame.Parallel.Bounded,
      ``IPFunctor.IFreeM.IsChargeBound]

def isLibrary (m : Name) : Bool := libraryRoots.contains m.getRoot

def Config.isOwner (cfg : Config) (m : Name) : Bool := cfg.owners.any (·.isPrefixOf m)

/-- The imported module defining `n`. -/
def ownerOf? (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n)]?

def arrow (names : List String) : String := " → ".intercalate names

/-- For each imported module, a chain of imports from it to a module satisfying `bad`. -/
def importChains (env : Environment) (bad : Name → Bool) : CoreM (Array (Option (List Name))) := do
  let names := env.header.moduleNames
  let mut chains : Array (Option (List Name)) := #[]
  for i in [0:names.size] do
    let mut chain := none
    for imp in env.header.moduleData[i]!.imports do
      let some j := env.getModuleIdx? imp.module | throwError "{imp.module} is not loaded"
      unless j.toNat < i do throwError "{names[i]!} precedes its import {imp.module}"
      if chain.isNone then
        if bad imp.module then chain := some [names[i]!, imp.module]
        else if let some c := chains[j.toNat]! then chain := some (names[i]! :: c)
    chains := chains.push chain
  return chains

/-- Collects the constants, and the structures of projections, occurring in an expression. -/
partial def collect (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, ns) => (seen.insert e, ns)
  match e with
  | .const n _ => modify fun (seen, ns) => (seen, ns.insert n)
  | .proj s _ b => modify (fun (seen, ns) => (seen, ns.insert s)); collect b
  | .app f a => collect f; collect a
  | .lam _ t b _ | .forallE _ t b _ => collect t; collect b
  | .letE _ t v b _ => collect t; collect v; collect b
  | .mdata _ b => collect b
  | _ => pure ()

/-- What a constant depends on: its type and the data of a definition, never a proof. -/
def references (c : ConstantInfo) : Array Name :=
  let (exprs, names) : Array Expr × List Name := match c with
    | .defnInfo v => (#[v.type, v.value], v.all)
    | .opaqueInfo v => (#[v.type, v.value], v.all)
    | .inductInfo v => (#[v.type], v.all ++ v.ctors)
    | .ctorInfo v => (#[v.type], [v.induct])
    | .recInfo v => (#[v.type] ++ v.rules.toArray.map (·.rhs), v.all)
    | c => (#[c.type], [])
  (exprs.forM collect |>.run ({}, names.foldl NameSet.insert {})).2.2.toArray

/-- Why a constant may not occur in the closure of a statement, if it may not. -/
def violation (cfg : Config) (env : Environment) (external : Array (Option (List Name)))
    (statementModules : Array Name) (n : Name) : Option String := Id.run do
  if cfg.forbidden.contains n then return some "charge predicate"
  let some c := env.find? n | return some "unknown constant"
  let some i := env.getModuleIdxFor? n | return some "not owned by an imported module"
  let o := env.header.moduleNames[i]!
  if !isLibrary o then
    return external[i.toNat]!.map fun chain =>
      s!"external module importing the library: {arrow (chain.map toString)}"
  if o.getRoot == `Proof then return some "owned by a Proof module"
  match c with
  | .thmInfo _ =>
    if cfg.isOwner o || statementModules.contains o then return none
    return some "theorem outside the definition and statement modules"
  | .axiomInfo _ => return some "declaration without a body"
  | _ =>
    if cfg.isOwner o then return none
    return some s!"definition outside {cfg.owners.toList}"

/-- The chain of `parent` links ending at `n`. -/
partial def ancestry (parent : NameMap Name) (n : Name) (acc : List Name := []) : List Name :=
  match parent.find? n with
  | some p => ancestry parent p (n :: acc)
  | none => n :: acc

/-- The chain of constants from an audited theorem to `n`, with their modules. -/
def pathTo (env : Environment) (parent : NameMap Name) (n : Name) : String :=
  arrow <| (ancestry parent n).map fun n => s!"{n} [{(ownerOf? env n).getD `none}]"

/-- Fails unless the statements are closed; returns the numbers of audited theorems and of
reachable constants. -/
def audit (cfg : Config) : CoreM (Nat × Nat) := do
  let env ← getEnv
  unless !env.header.isModule && env.header.modules.all (·.importAll) do
    throwError "the closure audit needs every imported declaration: run it outside the module system"
  let names := env.header.moduleNames
  let mut errors : Array String := #[]
  let external ← importChains env isLibrary
  for (scope, allowed) in cfg.imports do
    let outside ← importChains env fun m => isLibrary m && !allowed.any (·.isPrefixOf m)
    for i in [0:names.size] do
      if scope.isPrefixOf names[i]! then
        if let some c := outside[i]! then
          errors := errors.push s!"{arrow (c.map toString)}: imported outside {allowed.toList}"
  let mut roots : Array Name := #[]
  for (m, inventory) in cfg.statements do
    let some i := env.getModuleIdx? m
      | errors := errors.push s!"{m}: statement module not imported"; continue
    for imp in env.header.moduleData[i]!.imports do
      if imp.module.getRoot == `Proof && imp.isExported then
        errors := errors.push s!"{m}: public import of {imp.module}; import proof modules privately"
    let mut listed : NameSet := {}
    for n in inventory do
      if listed.contains n then errors := errors.push s!"{n}: listed twice for {m}"
      listed := listed.insert n
      match env.find? n, ownerOf? env n with
      | some (.thmInfo _), some o =>
        unless o == m do errors := errors.push s!"{n} [{o}]: required in {m}"
      | some _, _ => errors := errors.push s!"{n}: required theorem of {m} is not a theorem"
      | none, _ => errors := errors.push s!"{n}: required theorem missing from {m}"
    let theorems := env.header.moduleData[i]!.constNames.filter fun n =>
      env.find? n matches some (.thmInfo _)
    if theorems.isEmpty then errors := errors.push s!"{m}: no theorems"
    roots := roots ++ theorems
  -- Every reference to a forbidden constant is reported; allowed constants are expanded once,
  -- library ones through their data, external ones not at all.
  let violation := violation cfg env external (cfg.statements.map (·.1))
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for n in roots do
    if let some why := violation n then
      errors := errors.push s!"{pathTo env parent n}: {why}"
    else
      seen := seen.insert n
      queue := queue.push n
  let mut head := 0
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    let some c := env.find? n | continue
    unless (env.getModuleIdxFor? n).any (isLibrary names[·]!) do continue
    for r in references c do
      if seen.contains r then continue
      if let some why := violation r then
        let owner := (ownerOf? env r).getD `none
        errors := errors.push s!"{pathTo env parent n} → {r} [{owner}]: {why}"
      else
        seen := seen.insert r
        parent := parent.insert r n
        queue := queue.push r
  unless errors.isEmpty do
    throwError "statement closure: {errors.size} violations\n{"\n".intercalate errors.toList}"
  return (roots.size, queue.size)

/-- The three quantum statement modules and their public theorems. -/
def statements : Config where
  statements := #[
    (`Statements.QuantumSecurity, #[`qromUnforgeabilityStandard, `qromUnforgeabilityAutomated,
      `romWin_le, `romWin_half, `romChoiceWin_le, `romChoiceWin_half, `qrpmUnforgeabilityStandard,
      `qrpmUnforgeabilityAutomated, `permutationWin_le, `permutationWin_half, `rpmChoiceWin_le,
      `rpmChoiceWin_half, `rpmMeasuredUnforgeabilityStandard, `rpmMeasuredUnforgeabilityAutomated,
      `romWin_standard_le, `romChoiceWin_standard_le, `romWin_automated_le,
      `romChoiceWin_automated_le, `permutationWin_standard_le, `rpmChoiceWin_standard_le,
      `permutationWin_automated_le, `rpmChoiceWin_automated_le]),
    (`Statements.QuantumParallelSecurity, #[`parallelSecure_one, `parallelRomAt_one,
      `parallelRomChoiceAt_one, `qromParallelChoiceUnforgeability, `qromParallelUnforgeability,
      `qromParallelUnforgeabilityStandard, `qromParallelUnforgeabilityAutomated,
      `qromParallelChoiceUnforgeabilityStandard, `qromParallelChoiceUnforgeabilityAutomated,
      `parallelRomAt_le, `parallelRomChoiceAt_le, `parallelRomWin_le, `parallelRomChoiceWin_le,
      `parallelRom_standard_closed, `parallelRom_automated_closed,
      `parallelRomChoice_standard_closed, `parallelRomChoice_automated_closed, `parallelRom_grid,
      `parallelRomChoice_grid, `parallelRom_work_half, `parallelRomChoice_work_half,
      `parallelRom_depth40_half, `parallelRomChoice_depth40_half, `parallelWidth_boundary]),
    (`Statements.QuantumParallelRpmSecurity, #[`parallelPermutationWin_one,
      `parallelRpmChoiceWin_one, `parallelQrpmSecure_one, `parallelQrpmChoiceSecure_one,
      `parallelQrpmUnforgeability, `parallelQrpmChoiceUnforgeability,
      `parallelQrpmUnforgeabilityStandard, `parallelQrpmUnforgeabilityAutomated,
      `parallelQrpmChoiceUnforgeabilityStandard, `parallelQrpmChoiceUnforgeabilityAutomated,
      `parallelRpmWin_eq, `parallelPermutationWin_le, `parallelRpmChoiceWin_le,
      `parallelPermutationWin_standard_closed, `parallelPermutationWin_automated_closed,
      `parallelRpmChoiceWin_standard_closed, `parallelRpmChoiceWin_automated_closed,
      `parallelPermutationWin_grid, `parallelRpmChoiceWin_grid, `parallelRpmWidth_boundary,
      `parallelPermutationWin_work_half, `parallelRpmChoiceWin_work_half,
      `parallelPermutationWin_depth40_half, `parallelRpmChoiceWin_depth40_half])
  ].map fun (m, ns) => (m, ns.map (`leanSphincs ++ ·))

end ClosureAudit

run_cmd discard <| Lean.Elab.Command.liftCoreM (ClosureAudit.audit ClosureAudit.statements)
