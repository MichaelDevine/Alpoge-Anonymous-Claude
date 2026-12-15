import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.CoreArithmeticNs3646MvpolyPolyExists

set_option autoImplicit false
namespace UniformBounds.CoreArithmeticNs3646
theorem sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144 := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := PolynomialRingsStruct100 fg
    have polynomial_rings_eq_lem_3548 := polynomial_rings_prop_lem_1586 j hz fr.1 fr.2
    exact ⟨polynomial_rings_eq_lem_2166 hg j hz polynomial_rings_eq_lem_3548 fr.1, fun ι ψ h => IsSumLtPred hg j hz polynomial_rings_eq_lem_3548 h, fun F' L' _ _ _ _ _ _ j' s fr' => matrix_linear_eq_of_mvpoly_poly_lem_8 hg j hz polynomial_rings_eq_lem_3548 fr.1 j' s (polynomial_rings_prop_lem_1586 j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := PolynomialRingsStruct100 fg
    exact PolynomialRingsStruct354 hz F
end UniformBounds.CoreArithmeticNs3646
