import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920
import Proofs.MatrixLinear.EuclideanPlaneR2PolynomialRingsEq

set_option autoImplicit false
noncomputable section
open Complex
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_12156 : IsContDetNormEqPred → IsSumEqZeroPred20 → IsConvexMeasureEqZeroPred2 → IsDerivEqPred10 := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.IsConvexMeasureEqPred148 f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact EuclideanPlaneR2.polynomial_rings_eq_of_mvpoly_poly_lem_4 D G.e G.Γ G.deg_prod_eq_lem G.cyc G.prop_fld_1386 G.prop_fld_206 (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end ProjectiveVarieties.CoreArithmeticNs3214
