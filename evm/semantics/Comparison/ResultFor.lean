module

public import Statements.Evm

@[expose] public section
namespace Comparison
open leanSphincs leanSphincs.Evm Spec

def resultFor (H : Hashes Id) (c : Input) : Option Bool :=
  (decode c).map fun sig => Evm.verify H sig (load c.data 4) (load c.data 36)
    (load c.data 68) (load c.data 100)

end Comparison
