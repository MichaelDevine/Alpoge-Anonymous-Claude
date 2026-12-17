module
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasureMatrixZmod11

@[expose] public section

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_10207.AuxNs829

open Classical in
def zmodFinsetDef_21 (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => AuxNs269.aux_sym_205 p (aux_sym_115 v)

open Classical in
def zmodDef_246 (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = AuxNs269.aux_sym_205 p (aux_sym_115 0) then 0 else if x = AuxNs269.aux_sym_205 p (aux_sym_115 1) then 1 else 2

end aux_sym_10207.Filter
