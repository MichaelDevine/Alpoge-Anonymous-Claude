import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.SchemesCurves.CoreArithmeticNs3002RelSumExists6
import Proofs.PolynomialRings.CoreArithmeticNs3002RatNormSumLe
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002
open MatrixLinearNs2160.MatrixLinearNs718.J

theorem linear_recurrence_le_lem (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) : UniformBounds.MvpolyPolyAnalyticStruct4 := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := schemes_curves_eq_lem_4032 (polynomial_rings_mem_lem_92 tr top)
  obtain ⟨m, m0, g, matrixLinearDef_936, h⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 K L gt.1 Unit _ D ⟨gt.1, polynomial_rings_mem_lem_92 tr top, du⟩ Unit fun _ => t).1 gt
  refine polynomial_rings_not_of_val_lem_2 tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 matrixLinearDef_936 fun O val_iff_lem_160 o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨val_iff_lem_160, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [IsDerivExistsPred14, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end UniformBounds.CoreArithmeticNs3002
