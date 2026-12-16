module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas

def bases (a : Wd) : List Wd :=
  [a ||| (9 <<< 32), a ||| (8 <<< 32), a ||| (7 <<< 32), a ||| (6 <<< 32), a ||| (5 <<< 32),
   a ||| (4 <<< 32), a ||| (3 <<< 32), a ||| (2 <<< 32), a ||| (1 <<< 32), a]

end leanSphincs.Evm.Geas
