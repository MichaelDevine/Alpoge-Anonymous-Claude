import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.PolynomialRings.BCoreArithmeticLe
import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.CoreArithmetic.MatrixLinearNs2644NormIntegralEq
import Proofs.ArtinGalois.ComplexAnalyticNs34MvpolyPolyEq
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.MatrixLinear.PolynomialRingsNs58CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs2150Indicator
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding MatrixLinearNs1568
open MatrixLinearNs2372 (ArtinGaloisNs1088 MatrixLinearNs1568 artinGaloisDef_1040 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ConvexMeasureCellNs8 IsCoreArithmeticIffPred24)
open OptimalSubvarieties (co absDef_574 matrixLinearDef_1370 tau_2 tensorLiouvilleDef_74 complexAnalyticDef_96)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem core_arithmetic_eq_zero_lem_48 (l : ConvexMeasureCellNs8 g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ absDef_314 g,
    (‖∏ c ∈ U, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => det_norm_le_of_mvpoly_poly_lem l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (MatrixLinearNs1568 g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem card_ne_zero_lem_14 (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g M)).factorial) := by
  rw [show Fintype.card (MatrixLinearNs1568 g M) = M ^ (g + g) by simp]
  exact .mul (.mul .abelian_heights_le_lem_14 (.pow (.coreArithmeticDef_56 m) .abelian_heights_le_lem_14)) (.core_arithmetic_eq_lem_178 (.pow (.coreArithmeticDef_56 m) (.add (.coreArithmeticDef_56 h) (.coreArithmeticDef_56 h))))
theorem polynomial_rings_ne_zero_lem_18 {b : ℕ} (h : g ≤ R) (m : b ≤ R) : OptimalSubvarieties.ComplexAnalyticNs34.mvpoly_poly_eq_zero_of_prime_val_lem g b ≠ 0 ∧ Le 30 R (OptimalSubvarieties.ComplexAnalyticNs34.mvpoly_poly_eq_zero_of_prime_val_lem g b) :=
  have c : ∀ {j}, Le j R b := .coreArithmeticDef_56 m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .abelian_heights_le_lem_14 (.mul .abelian_heights_le_lem_14 (.add c (.mul (.pow .abelian_heights_le_lem_14 (.coreArithmeticDef_56 h)) c)))) c
  ⟨by unfold OptimalSubvarieties.ComplexAnalyticNs34.mvpoly_poly_eq_zero_of_prime_val_lem; positivity,
    .add f.mono (.mul .abelian_heights_le_lem_14 (.add (.add (.add .abelian_heights_le_lem_14 (.mul .abelian_heights_le_lem_14 (.add c c))) (.add .abelian_heights_le_lem_14 (.mul .abelian_heights_le_lem_14 c))) (.mul c (.add .abelian_heights_le_lem_14 f.mono))))⟩
theorem prod_le_lem_78 {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end MixedShimuraBounds.ArtinGaloisNs78
