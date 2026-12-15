import Proofs.ConvexMeasure.CoreArithmeticNs248IdealNormIdeal
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart12
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart20

theorem CoreArithmeticNs248.core_arithmetic_eq_lem_366 (H : Deduction.MatrixLinearNs104) : ZetaLSeriesNs22.CoreArithmeticNs2660 := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.val_fld_3698 K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, CoreArithmeticNs248.tensor_liouville_prop_lem_114 (Deduction.core_arithmetic_eq_lem_2580 H)⟩
theorem CoreArithmeticNs248.both : ZetaLSeriesNs22.CoreArithmeticNs2660 := CoreArithmeticNs248.core_arithmetic_eq_lem_366 Deduction.TensorLiouvilleTellNs.core_arithmetic_eq_lem_24742
