module
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_10985 : algHomDef_193 := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.aux_sym_198
  rw [AuxNs1953.aux_sym_198, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end aux_sym_5167.aux_sym_6953
