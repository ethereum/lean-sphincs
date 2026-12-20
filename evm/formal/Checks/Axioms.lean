module

public import LeanSphincsFv
public import Checks.Bytecode
-- Every module of the proof, and the pins of the bytecode, with their private declarations: an
-- `import all` loads them for the module it names only, so the last check below needs each line.
import all LeanSphincsFv
import all LeanSphincsFv.Body
import all LeanSphincsFv.Body.Chains
import all LeanSphincsFv.Body.Climb
import all LeanSphincsFv.Body.Digest
import all LeanSphincsFv.Body.Fors
import all LeanSphincsFv.Body.ForsAll
import all LeanSphincsFv.Body.Gas
import all LeanSphincsFv.Body.Grow
import all LeanSphincsFv.Body.Ladder
import all LeanSphincsFv.Body.Layers
import all LeanSphincsFv.Body.Level
import all LeanSphincsFv.Body.Levels.Fors0
import all LeanSphincsFv.Body.Levels.Fors1
import all LeanSphincsFv.Body.Levels.Fors2
import all LeanSphincsFv.Body.Levels.Fors3
import all LeanSphincsFv.Body.Levels.Fors4
import all LeanSphincsFv.Body.Levels.Fors5
import all LeanSphincsFv.Body.Levels.Fors6
import all LeanSphincsFv.Body.Levels.Fors7
import all LeanSphincsFv.Body.Levels.Fors8
import all LeanSphincsFv.Body.Levels.Fors9
import all LeanSphincsFv.Body.Levels.Fors10
import all LeanSphincsFv.Body.Levels.Fors11
import all LeanSphincsFv.Body.Levels.Fors12
import all LeanSphincsFv.Body.Levels.Fors13
import all LeanSphincsFv.Body.Levels.Fors14
import all LeanSphincsFv.Body.Levels.Fors15
import all LeanSphincsFv.Body.Levels.Fors16
import all LeanSphincsFv.Body.Levels.Path0
import all LeanSphincsFv.Body.Levels.Path1
import all LeanSphincsFv.Body.Levels.Path2
import all LeanSphincsFv.Body.Sites.Sites0
import all LeanSphincsFv.Body.Sites.Sites1
import all LeanSphincsFv.Body.Sites.Sites2
import all LeanSphincsFv.Body.Sites.Sites3
import all LeanSphincsFv.Body.Sites.Sites4
import all LeanSphincsFv.Body.Sites.Sites5
import all LeanSphincsFv.Body.Sites.Sites6
import all LeanSphincsFv.Body.Sites.Sites7
import all LeanSphincsFv.Body.Stages
import all LeanSphincsFv.Body.Trees.Tree0
import all LeanSphincsFv.Body.Trees.Tree1
import all LeanSphincsFv.Body.Trees.Tree2
import all LeanSphincsFv.Body.Trees.Tree3
import all LeanSphincsFv.Body.Trees.Tree4
import all LeanSphincsFv.Body.Trees.Tree5
import all LeanSphincsFv.Body.Trees.Tree6
import all LeanSphincsFv.Body.Trees.Tree7
import all LeanSphincsFv.Body.Trees.Tree8
import all LeanSphincsFv.Body.Trees.Tree9
import all LeanSphincsFv.Body.Trees.Tree10
import all LeanSphincsFv.Body.Trees.Tree11
import all LeanSphincsFv.Body.Trees.Tree12
import all LeanSphincsFv.Body.Trees.Tree13
import all LeanSphincsFv.Body.Trees.Tree14
import all LeanSphincsFv.Body.Trees.Tree15
import all LeanSphincsFv.Body.Trees.Tree16
import all LeanSphincsFv.Body.Wots
import all LeanSphincsFv.Body.WotsAll
import all LeanSphincsFv.Bridge.Base
import all LeanSphincsFv.Bridge.Climb
import all LeanSphincsFv.Bridge.Fors
import all LeanSphincsFv.Bridge.Path
import all LeanSphincsFv.Bridge.Verify
import all LeanSphincsFv.Bridge.Words
import all LeanSphincsFv.Bridge.Wots
import all LeanSphincsFv.Bytes
import all LeanSphincsFv.Calls
import all LeanSphincsFv.Code
import all LeanSphincsFv.Constructor
import all LeanSphincsFv.Decode
import all LeanSphincsFv.Dispatch
import all LeanSphincsFv.Keccak
import all LeanSphincsFv.Keccak.Permutation
import all LeanSphincsFv.Keccak.Sponge
import all LeanSphincsFv.Layout
import all LeanSphincsFv.Lists
import all LeanSphincsFv.Main
import all LeanSphincsFv.Run
import all LeanSphincsFv.Spec
import all LeanSphincsFv.Steps
import all LeanSphincsFv.Supported
import all LeanSphincsFv.Swar
import all LeanSphincsFv.Words
import all Checks.Bytecode

/-!
# The axioms of the main theorems

- The build fails if a main theorem or a pin of the bytecode rests on anything but Lean's three
  standard axioms: `propext`, `Classical.choice` and `Quot.sound`.
- The last check walks every declaration of every module of `LeanSphincsFv` and of the pins of the
  bytecode, private ones included, so no `sorry` (`sorryAx`), no `native_decide`
  (`Lean.ofReduceBool`) and no other axiom hides anywhere in the proof.
- The `import all` lines above are the list of those modules. The check fails if a module of the
  proof is not on it, since only its exported declarations would be loaded.
-/

/--
info: 'LeanSphincsFv.answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.answers

/--
info: 'LeanSphincsFv.keccak256_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.keccak256_eq

/--
info: 'LeanSphincsFv.decode_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.decode_eq_some

/--
info: 'LeanSphincsFv.processMessage_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.processMessage_answers

/--
info: 'LeanSphincsFv.meets_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.meets_answers

/--
info: 'LeanSphincsFv.supportedCode_CODE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.supportedCode_CODE

/--
info: 'LeanSphincsFv.meets_answers_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.meets_answers_meter

/--
info: 'LeanSphincsFv.initcode_returns_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.initcode_returns_code

/--
info: 'LeanSphincsFv.initcode_reverts_of_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.initcode_reverts_of_value

/--
info: 'LeanSphincsFv.verdictW_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.verdictW_eq

/--
info: 'LeanSphincsFv.body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.body

/--
info: 'LeanSphincsFv.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.dispatch

/--
info: 'LeanSphincsFv.run_wotsPkFromSig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.run_wotsPkFromSig

/--
info: 'LeanSphincsFv.top20_forsPkW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.top20_forsPkW

/--
info: 'LeanSphincsFv.top20_pathRootW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.top20_pathRootW

/--
info: 'LeanSphincsFv.chainsGas_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.chainsGas_le

/--
info: 'LeanSphincsFv.Swar.swar_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.Swar.swar_sum

/--
info: 'LeanSphincsFv.CODE_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.CODE_size

/--
info: 'LeanSphincsFv.INITCODE_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.INITCODE_size

/--
info: 'LeanSphincsFv.CODE_keccak256' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.CODE_keccak256

/--
info: 'LeanSphincsFv.INITCODE_keccak256' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanSphincsFv.INITCODE_keccak256

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut unlisted : Array Name := #[]
  let mut count : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m.getRoot == `LeanSphincsFv || m == `Checks.Bytecode do continue
    -- Without its `import all` line, the private declarations of the module are not loaded.
    unless env.header.modules[i]!.importAll do
      unlisted := unlisted.push m
      continue
    for name in env.header.moduleData[i]!.constNames do
      count := count + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless unlisted.isEmpty do
    throwError m!"modules of the proof without an `import all` line above: {unlisted.toList}"
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
  if count < 1000 then
    throwError m!"only {count} declarations were checked"
