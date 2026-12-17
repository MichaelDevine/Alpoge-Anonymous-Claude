module
public import Proofs.General.Nnreal47
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasurePrimeFilter20
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]

theorem of_finset_lem_225 {I : Finset aux_sym_247} {u : W.M.F} (h : AuxNs6681 I u) :
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) u :=
  (aux_iff_lem_232 (of_finset_lem_244 I)).1 h.aux_sym_10934

end aux_sym_9833
