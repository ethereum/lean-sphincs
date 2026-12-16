module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas

def hot (d : Wd) : List Wd :=
  [0x030c16202a343e48525c66707a848e9800000000000000000000000000000000, 62, 42, 41,
   (d >>> 96) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,
   (d >>> 100) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f]

end leanSphincs.Evm.Geas
