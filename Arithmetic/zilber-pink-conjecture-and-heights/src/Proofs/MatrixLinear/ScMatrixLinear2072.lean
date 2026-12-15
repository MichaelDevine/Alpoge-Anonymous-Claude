import Proofs.MatrixLinear.ScProdNeZero
import Proofs.MatrixLinear.MixedShimuraMatrixAbsExists
import Proofs.MatrixLinear.MatrixLinearNs1582MatrixLinearLt

set_option autoImplicit false
namespace MixedShimura.Sc
open PureShimura MixedShimura.PolynomialRingsNs8 MixedShimura.ConvexMeasureNs386 Set
theorem matrix_linear_prop_lem_2072 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (surjDef_24 : MvpolyPolyStruct30) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (gp : IsMatrixLinearExistsPred648)
    (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (em : IsComplexAnalyticExistsPred32) : IsCoreArithmeticEqPred1386 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, norm_sum_eq_lem_28, -, primeSpectrumIdealPrimeSpectrumDef_10⟩ := ArtinGaloisJoinNs.matrix_linear_eq_lem_8620 a n D μ₀ h₀ g r B 𝔲 e U μ m u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  refine matrix_linear_prop_lem_782 a y surjDef_24 d t lc core_arithmetic_eq_lem_23704 al artinGaloisDef_260 gp deriv_norm_integral_le_lem_2 fx im mvpolyPolyIdealDef_138 h₀ e norm_sum_eq_lem_28 (fun _ u => u.1) primeSpectrumIdealPrimeSpectrumDef_10 ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((artinGaloisDef_260 n D μ₀ h₀).2.1 p v.1).1 s (submodule_mem_lem_122 u), ?_⟩) ar
  rw [MatrixLinearNs1582.mvpoly_poly_eq_lem_4 v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono core_arithmetic_eq_lem_20322) u)
end MixedShimura.Sc
