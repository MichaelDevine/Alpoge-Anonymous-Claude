import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.YEvLift
set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs762.Y
open MvPolynomial Set IntermediateField GT UniformBounds
theorem artin_galois_eq_lem_3756 (val_iff_lem_160 : UniformBounds.IsValExistsPred78) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (sub : UniformBounds.IsMatrixLinearEqPred912) (deriv_norm_integral_le_lem_2 : UniformBounds.MatrixLinearNs2428) (mvpoly_poly_le_of_submodule_lem : UniformBounds.IsSurjExistsPred12) : UniformPoints2.Y.IsMvpolyPolyDegNeZeroPred2 := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' h_step_hyp_48148 h_step_hyp_41066 le h_step_hyp_14856 h_step_hyp_59626 polynomial_rings_eq_lem_3548 h_eq_hyp_7474 separable_eq_lem_16 h_step_hyp_45960 combinatoricsGraphDef_88 hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := PolynomialRingsNs176.matrix_linear_eq_of_mvpoly_poly_lem p h_step_hyp_41066
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_636 sub deriv_norm_integral_le_lem_2 h_step_hyp_41066 h0 h_step_hyp_14856 h_step_hyp_59626 polynomial_rings_eq_lem_3548 h_eq_hyp_7474 separable_eq_lem_16 h_step_hyp_45960 combinatoricsGraphDef_88 hd gt hY e
  · push_neg at e
    exact polynomial_rings_prop_of_mvpoly_poly_lem_238 val_iff_lem_160 val_abs_ne_zero_lem_4 sub deriv_norm_integral_le_lem_2 mvpoly_poly_le_of_submodule_lem h_step_hyp_48148 h_step_hyp_41066 h0 h_step_hyp_14856 h_step_hyp_59626 polynomial_rings_eq_lem_3548 h_eq_hyp_7474 separable_eq_lem_16 h_step_hyp_45960 combinatoricsGraphDef_88 hd gt hY e
end UniformPoints2.ArtinGaloisNs762.Y
