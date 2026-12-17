module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureIntegralGalois19
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_2836 {h : AuxStruct6 L} (ν : h.AuxNs3) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p)

end aux_sym_9833.Field.AuxNs305
