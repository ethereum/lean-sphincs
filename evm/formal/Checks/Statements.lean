module

public import LeanSphincsFv
public import Checks.Bytecode

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of its statement is not the one written here:
  the headline theorems, the gas bound, the decoder, the answer, the ABI encoder, the oracles over
  Keccak-f[1600], and the sizes and Keccak-256 digests of the runtime and of the initcode.
-/

/--
info: @LeanSphincsFv.answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
      message.calldata.size < 2 ^ 64 →
        LeanSphincsFv.GAS_BOUND ≤ gas →
          EthLib.Execution.Evm.Logic.Spec fork
            (EthLib.Execution.Evm.Logic.At LeanSphincsFv.CODE message 0 [] ByteArray.empty gas state substate
              returnData)
            fun evm =>
            EthLib.Execution.Blocks.SystemContract.Answer state (LeanSphincsFv.answer message) evm ∧
              evm.state = state ∧ evm.substate = substate ∧ gas - LeanSphincsFv.GAS_BOUND ≤ evm.gas
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.answers

/--
info: LeanSphincsFv.keccak256_eq : ∀ (data : List UInt8),
  (EthLib.Cryptography.Hash.Keccak.keccak256 { data := data.toArray }).toList =
    leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 data)
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.keccak256_eq

/--
info: @LeanSphincsFv.decode_eq_some : ∀ {data : ByteArray} {c : LeanSphincsFv.Call},
  LeanSphincsFv.decode data = some c ↔
    c.pk.length = 40 ∧
      c.message.length = 40 ∧ c.sig.length = 6772 ∧ data.toList = LeanSphincsFv.abiEncode c.pk c.message c.sig
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.decode_eq_some

/--
info: @LeanSphincsFv.processMessage_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = LeanSphincsFv.CODE →
        message.calldata.size < 2 ^ 64 →
          LeanSphincsFv.GAS_BOUND ≤ message.gas →
            ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
              EthLib.Execution.Evm.precompileAddress fork message = none →
                ∃ stopped,
                  (EthLib.Execution.Blocks.SystemContract.Answer (EthLib.Execution.Evm.startState fork message state)
                        (LeanSphincsFv.answer message) stopped ∧
                      stopped.state = EthLib.Execution.Evm.startState fork message state ∧
                        stopped.substate = substate ∧ message.gas - LeanSphincsFv.GAS_BOUND ≤ stopped.gas) ∧
                    Except.map Subtype.val
                        (EthLib.Execution.Evm.processMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯) =
                      Except.ok (EthLib.Execution.Evm.rollbackOnError state stopped)
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.processMessage_answers

/--
info: @LeanSphincsFv.meets_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAs LeanSphincsFv.CODE LeanSphincsFv.Covers LeanSphincsFv.Stops)
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.meets_answers

/--
info: LeanSphincsFv.supportedCode_CODE : EthLib.Execution.Evm.Logic.SupportedCode LeanSphincsFv.CODE = true
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.supportedCode_CODE

/--
info: @LeanSphincsFv.meets_answers_meter : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAsMeter LeanSphincsFv.CODE LeanSphincsFv.Covers LeanSphincsFv.Stops)
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.meets_answers_meter

/--
info: @LeanSphincsFv.initcode_returns_code : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value = 0 →
      LeanSphincsFv.INITCODE_GAS ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At LeanSphincsFv.INITCODE message 0 [] ByteArray.empty gas state substate
            returnData)
          (EthLib.Execution.Evm.Logic.Halted false LeanSphincsFv.CODE (gas - LeanSphincsFv.INITCODE_GAS) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.initcode_returns_code

/--
info: @LeanSphincsFv.initcode_reverts_of_value : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value ≠ 0 →
      20 ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At LeanSphincsFv.INITCODE message 0 [] ByteArray.empty gas state substate
            returnData)
          (EthLib.Execution.Evm.Logic.Halted true ByteArray.empty (gas - 20) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.initcode_reverts_of_value

/--
info: @LeanSphincsFv.verdictW_eq : ∀ {fork : EthLib.Base.Fork} (message : EthLib.Execution.Evm.Message fork),
  LeanSphincsFv.verdictW message = if LeanSphincsFv.accepts (LeanSphincsFv.args message) = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.verdictW_eq

/--
info: @LeanSphincsFv.run_wotsPkFromSig : ∀ {data : ByteArray} {P kp msg so : EthLib.Base.U256} {layer tree leaf : ℕ},
  LeanSphincsFv.AdrsFits (LeanSphincsFv.tailN P) layer tree 0 leaf 0 0 →
    BitVec.toNat kp = LeanSphincsFv.adrsNum (LeanSphincsFv.tailN P) layer tree 0 leaf 0 0 →
      BitVec.toNat so < 2 ^ 32 →
        leanSphincs.Spec.run
            (leanSphincs.Spec.wotsPkFromSig (List.take 20 (EthLib.Execution.Evm.wordBytes P).data.toList) layer tree
              leaf (LeanSphincsFv.top20 msg).data.toList (EthLib.Execution.Evm.bufferRead data (BitVec.toNat so) 804)) =
          if EthLib.Execution.Evm.equal (375#256) (LeanSphincsFv.sumW (LeanSphincsFv.digW data P kp msg so)) = 0 then
            none
          else some (LeanSphincsFv.top20 (LeanSphincsFv.keyW data P kp msg so)).data.toList
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.run_wotsPkFromSig

/--
info: LeanSphincsFv.CODE_size : LeanSphincsFv.CODE.size = 10362
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.CODE_size

/--
info: LeanSphincsFv.INITCODE_size : LeanSphincsFv.INITCODE.size = 10380
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.INITCODE_size

/--
info: LeanSphincsFv.CODE_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256 LeanSphincsFv.CODE).toList =
  [127, 79, 1, 6, 71, 72, 249, 21, 218, 93, 39, 97, 22, 45, 8, 153, 201, 14, 80, 228, 7, 22, 48, 190, 36, 205, 231, 226,
    32, 3, 117, 186]
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.CODE_keccak256

/--
info: LeanSphincsFv.INITCODE_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256 LeanSphincsFv.INITCODE).toList =
  [159, 203, 3, 201, 51, 253, 138, 194, 155, 254, 119, 44, 138, 54, 66, 81, 166, 32, 34, 242, 229, 133, 152, 215, 252,
    103, 208, 41, 133, 74, 5, 140]
-/
#guard_msgs (whitespace := lax) in
#check @LeanSphincsFv.INITCODE_keccak256

/--
info: @[expose] def LeanSphincsFv.GAS_BOUND : ℕ :=
LeanSphincsFv.DISPATCH_GAS + LeanSphincsFv.BODY_GAS
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.GAS_BOUND

/--
info: @[expose] def LeanSphincsFv.DISPATCH_GAS : ℕ :=
LeanSphincsFv.CHECKS_GAS + 10
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.DISPATCH_GAS

/--
info: @[expose] def LeanSphincsFv.CHECKS_GAS : ℕ :=
33 + 6 * 15 + 3 * 15 + 6
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.CHECKS_GAS

/--
info: @[expose] def LeanSphincsFv.BODY_GAS : ℕ :=
80784
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.BODY_GAS

/--
info: @[expose] def LeanSphincsFv.INITCODE_GAS : ℕ :=
2180
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.INITCODE_GAS

/--
info: @[expose] def LeanSphincsFv.REVERT_GAS : ℕ :=
4
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.REVERT_GAS

/--
info: @[expose] def LeanSphincsFv.answer : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → Option EthLib.Base.U256 :=
fun {fork} message =>
  match LeanSphincsFv.decode message.calldata with
  | none => none
  | some call => if message.value = 0 then some (if LeanSphincsFv.accepts call = true then 1 else 0) else none
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.answer

/--
info: @[expose] def LeanSphincsFv.decode : ByteArray → Option LeanSphincsFv.Call :=
fun data =>
  if
      data.size = 7108 ∧
        leanSphincs.Spec.toNat (EthLib.Execution.Evm.bufferRead data 0 4) = LeanSphincsFv.SELECTOR ∧
          leanSphincs.Spec.toNat (LeanSphincsFv.word data 4) = 96 ∧
            leanSphincs.Spec.toNat (LeanSphincsFv.word data 36) = 192 ∧
              leanSphincs.Spec.toNat (LeanSphincsFv.word data 68) = 288 ∧
                leanSphincs.Spec.toNat (LeanSphincsFv.word data 100) = 40 ∧
                  leanSphincs.Spec.toNat (LeanSphincsFv.word data 196) = 40 ∧
                    leanSphincs.Spec.toNat (LeanSphincsFv.word data 292) = 6772 ∧
                      LeanSphincsFv.zeros (EthLib.Execution.Evm.bufferRead data 172 24) = true ∧
                        LeanSphincsFv.zeros (EthLib.Execution.Evm.bufferRead data 268 24) = true ∧
                          LeanSphincsFv.zeros (EthLib.Execution.Evm.bufferRead data 7096 12) = true then
    some
      { pk := EthLib.Execution.Evm.bufferRead data 132 40, message := EthLib.Execution.Evm.bufferRead data 228 40,
        sig := EthLib.Execution.Evm.bufferRead data 324 6772 }
  else none
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.decode

/--
info: @[expose] def LeanSphincsFv.accepts : LeanSphincsFv.Call → Bool :=
fun call => leanSphincs.Spec.run (leanSphincs.Spec.verify call.pk call.message call.sig)
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.accepts

/--
info: @[reducible, expose] def LeanSphincsFv.args : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → LeanSphincsFv.Call :=
fun {fork} message =>
  { pk := EthLib.Execution.Evm.bufferRead message.calldata 132 40,
    message := EthLib.Execution.Evm.bufferRead message.calldata 228 40,
    sig := EthLib.Execution.Evm.bufferRead message.calldata 324 6772 }
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.args

/--
info: structure LeanSphincsFv.Call : Type
number of parameters: 0
fields:
  LeanSphincsFv.Call.pk : List UInt8
  LeanSphincsFv.Call.message : List UInt8
  LeanSphincsFv.Call.sig : List UInt8
constructor:
  LeanSphincsFv.Call.mk (pk message sig : List UInt8) : LeanSphincsFv.Call
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.Call

/--
info: @[expose] def LeanSphincsFv.word : ByteArray → ℕ → List UInt8 :=
fun data start => EthLib.Execution.Evm.bufferRead data start 32
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.word

/--
info: @[expose] def LeanSphincsFv.zeros : List UInt8 → Bool :=
fun bytes => bytes.all fun x => x == 0
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.zeros

/--
info: @[expose] def LeanSphincsFv.SELECTOR : ℕ :=
3733934241
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.SELECTOR

/--
info: @[expose] def LeanSphincsFv.abiWord : ℕ → List UInt8 :=
fun x => leanSphincs.Spec.be 32 x
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.abiWord

/--
info: @[expose] def LeanSphincsFv.abiBytes : List UInt8 → List UInt8 :=
fun b => LeanSphincsFv.abiWord b.length ++ b ++ List.replicate ((32 - b.length % 32) % 32) 0
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.abiBytes

/--
info: @[expose] def LeanSphincsFv.abiEncode : List UInt8 → List UInt8 → List UInt8 → List UInt8 :=
fun pk message sig =>
  have pkAt := 3 * 32;
  have messageAt := pkAt + (LeanSphincsFv.abiBytes pk).length;
  have sigAt := messageAt + (LeanSphincsFv.abiBytes message).length;
  leanSphincs.Spec.be 4 LeanSphincsFv.SELECTOR ++ LeanSphincsFv.abiWord pkAt ++ LeanSphincsFv.abiWord messageAt ++
          LeanSphincsFv.abiWord sigAt ++
        LeanSphincsFv.abiBytes pk ++
      LeanSphincsFv.abiBytes message ++
    LeanSphincsFv.abiBytes sig
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.abiEncode

/--
info: @[expose] def LeanSphincsFv.Answers : {fork : EthLib.Base.Fork} →
  EthLib.Execution.State.TransactionState →
    EthLib.Execution.Evm.Substate → Option EthLib.Base.U256 → ℕ → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} state substate result low evm =>
  EthLib.Execution.Blocks.SystemContract.Answer state result evm ∧
    evm.state = state ∧ evm.substate = substate ∧ low ≤ evm.gas
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.Answers

/--
info: @[reducible, expose] def LeanSphincsFv.Stops : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork →
    EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} message state substate evm =>
  EthLib.Execution.Blocks.SystemContract.Answer (EthLib.Execution.Evm.startState fork message state)
      (LeanSphincsFv.answer message) evm ∧
    evm.state = EthLib.Execution.Evm.startState fork message state ∧
      evm.substate = substate ∧ message.gas - LeanSphincsFv.GAS_BOUND ≤ evm.gas
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.Stops

/--
info: @[reducible, expose] def LeanSphincsFv.Covers : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → Prop :=
fun {fork} message x x_1 => message.calldata.size < 2 ^ 64 ∧ LeanSphincsFv.GAS_BOUND ≤ message.gas
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.Covers

/--
info: @[expose] def LeanSphincsFv.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat LeanSphincsFv.CODE_NUMBER LeanSphincsFv.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.CODE

/--
info: @[expose] def LeanSphincsFv.CODE_SIZE : ℕ :=
10362
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.CODE_SIZE

/--
info: @[expose] def LeanSphincsFv.INITCODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat LeanSphincsFv.INITCODE_NUMBER LeanSphincsFv.INITCODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.INITCODE

/--
info: @[expose] def LeanSphincsFv.INITCODE_SIZE : ℕ :=
10380
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.INITCODE_SIZE

/--
info: @[expose] def leanSphincs.Spec.run : {α : Type} → leanSphincs.Spec.Perm α → α :=
fun {α} x => (simulateQ leanSphincs.Spec.keccakF x).run
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.run

/--
info: @[expose] def leanSphincs.Spec.keccakF : QueryImpl leanSphincs.Model.RandomPermutationOracles Id :=
fun x =>
  match x with
  | Sum.inl n => 0
  | Sum.inr (leanSphincs.Model.PermutationQuery.forward x) => leanSphincs.Keccak.keccakF1600 x
  | Sum.inr (leanSphincs.Model.PermutationQuery.inverse y) => y
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.keccakF

/--
info: @[expose] def LeanSphincsFv.verdictW : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Base.U256 :=
fun {fork} message =>
  if EthLib.Execution.Evm.equal (375#256) (LeanSphincsFv.sumW (LeanSphincsFv.dig0W message)) = 0 then 0
  else
    if EthLib.Execution.Evm.equal (375#256) (LeanSphincsFv.sumW (LeanSphincsFv.dig1W message)) = 0 then 0
    else
      if EthLib.Execution.Evm.equal (375#256) (LeanSphincsFv.sumW (LeanSphincsFv.dig2W message)) = 0 then 0
      else LeanSphincsFv.rootWord message.calldata (LeanSphincsFv.root2W message)
-/
#guard_msgs (whitespace := lax) in
#print LeanSphincsFv.verdictW

/-! ## The numbers -/

/-- The gas bound of a call, written out: 184 for the dispatcher and 80,784 for the body. -/
example : LeanSphincsFv.GAS_BOUND = 80968 ∧ LeanSphincsFv.DISPATCH_GAS = 184 ∧
    LeanSphincsFv.BODY_GAS = 80784 := by
  decide

/-- The gas of a deployment, written out. -/
example : LeanSphincsFv.INITCODE_GAS = 2180 := rfl

/-- The sizes of the codes, written out. -/
example : LeanSphincsFv.CODE_SIZE = 10362 ∧ LeanSphincsFv.INITCODE_SIZE = 10380 := ⟨rfl, rfl⟩
