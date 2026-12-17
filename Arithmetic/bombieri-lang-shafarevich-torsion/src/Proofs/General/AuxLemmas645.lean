import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Matrix.MatrixDetFinrankEq5

namespace aux_sym_7646.aux_sym_8701
open aux_sym_4033.aux_sym_8701

theorem aux_lem_13547 : matrixDetSubmoduleDef_5 → matrixDetFinrankDef_3 := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := AuxNs3485.aux_decl_21 gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end aux_sym_7646.aux_sym_8701
