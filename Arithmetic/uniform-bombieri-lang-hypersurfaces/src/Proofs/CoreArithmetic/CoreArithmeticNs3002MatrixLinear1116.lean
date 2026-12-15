import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.SchemesCurves.CoreArithmeticNs3002RelSumExists6
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002

theorem matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60 := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := schemes_curves_eq_lem_4032 tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => schemes_curves_eq_lem_2846 tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨mvpoly_poly_matrix_exists_lem_12 tb h.dual, fun D' h' u => schemes_curves_eq_lem_2586 tb h'.dual E u⟩⟩

end UniformBounds.CoreArithmeticNs3002
