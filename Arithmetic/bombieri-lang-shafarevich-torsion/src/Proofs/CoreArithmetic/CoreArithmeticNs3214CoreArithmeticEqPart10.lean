import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
import Proofs.PolynomialRings.CoreArithmeticNs3214MvpolyPolyDeriv
set_option autoImplicit false

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_18934 : IsTendstoCoeffNormIffPred → MvpolyPolyMatrixStruct4 → IsMatrixTendstoEqPred2 := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, artinGaloisDef_1108⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : MatrixLinearNs2040 n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨ArtinGaloisNs1548.matrix_linear_eq_lem_6810 hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, ArtinGaloisNs1548.convexMeasureDef_2 hs' hg h⟩,
    fun g Y Φ η t₀ h v => ArtinGaloisNs1548.deriv_sum_eq_of_coeff_lem hs' g Y h v ((artinGaloisDef_1108 Φ t₀ h).2.2 η v).1⟩

end SmoothHypersurfaces.CoreArithmeticNs3214
