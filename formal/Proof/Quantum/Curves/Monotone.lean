module

public import Proof.Quantum.Curves.TablesQrom
public import Proof.Quantum.Curves.TablesQrpm

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec

theorem qrom_mono (p : Profile) {q n : ℕ} (h : q ≤ n) (hn : n ≤ 2^65) :
    Curves.Qrom.curve p q ≤ Curves.Qrom.curve p n := by
  rw [Curves.Qrom.curve_eq p (h.trans hn), Curves.Qrom.curve_eq p hn]
  exact Curves.Qrom.raw_mono p h

theorem qrpm_mono (p : Profile) {q n : ℕ} (h : q ≤ n) (hn : n ≤ 2^65) :
    Curves.Qrpm.curve p q ≤ Curves.Qrpm.curve p n := by
  rw [Curves.Qrpm.curve_eq p (h.trans hn), Curves.Qrpm.curve_eq p hn]
  exact Curves.Qrpm.raw_mono p h

end leanSphincs.QuantumGame
