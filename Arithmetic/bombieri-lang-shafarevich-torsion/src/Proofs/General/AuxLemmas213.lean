module
public import Proofs.Measure.MeasureIntegralIntermediateField
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def auxDef_8399 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), numberFieldMvpolyMatrixDef_8 g M hM → numberFieldMvpolyMatrixDef_4 g M hM

end aux_sym_5167.aux_sym_6953
