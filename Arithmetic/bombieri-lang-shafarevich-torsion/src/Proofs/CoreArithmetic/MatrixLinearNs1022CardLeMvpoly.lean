import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.MatrixLinearNs1022ProdMemSubmodule

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs1022
theorem card_le_of_mvpoly_poly_lem_20 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) : UniformPoints2.TensorLiouvilleNs22 := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((coreArithmeticDef_926 id _).2 Computable.id ((coreArithmeticDef_926 _ id).2 ((coreArithmeticDef_926 id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 hs ι _ x l u b J polynomial_rings_exists_lem_180 y _ j ideal_zmod_eventually_lem t mt t' mt'
  have p := UniformBounds.MatrixLinearNs1374.artin_galois_exists_lem_16.1 polynomial_rings_exists_lem_180.2.2.1
  have f := fun m => (matrix_linear_eq_lem_10882 k K fg σ z D polynomial_rings_iff_lem_218 m).1
  by_cases matrix_linear_eq_lem_4104 : x b = 0
  · exact matrix_linear_prop_of_matrix_lem f hs polynomial_rings_exists_lem_180.2.2.2 (mul_ne_zero polynomial_rings_exists_lem_180.2.1 one_ne_zero) (p none) (fun i => by simp [y, matrix_linear_eq_lem_4104]) ideal_zmod_eventually_lem mt mt'
  · refine matrix_linear_prop_of_matrix_lem f hs polynomial_rings_exists_lem_180.2.2.2 (mul_ne_zero polynomial_rings_exists_lem_180.2.1 matrix_linear_eq_lem_4104) (p (some b)) (fun i => ?_) ideal_zmod_eventually_lem mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ matrix_linear_eq_lem_4104]
    exact p (some (J i))
end UniformPoints2.MatrixLinearNs1022
