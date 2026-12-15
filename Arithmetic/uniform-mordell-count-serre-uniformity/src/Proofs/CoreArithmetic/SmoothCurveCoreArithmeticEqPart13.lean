import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem core_arithmetic_eq_lem_20516 : IsCoreArithmeticEqPred418 := by
  intro h_step_hyp_46506 h_step_hyp_59878 F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := h_step_hyp_46506 F K t matrix_linear_exists_lem_1318
  obtain ⟨C, -, -, hC, -⟩ := h_step_hyp_59878 F K t G hK ht
  exact ⟨C, hC⟩

end Arithmetic2.SmoothCurve
