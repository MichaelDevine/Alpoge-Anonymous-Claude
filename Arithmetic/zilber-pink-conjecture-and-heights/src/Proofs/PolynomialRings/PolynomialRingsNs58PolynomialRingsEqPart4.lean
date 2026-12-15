import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsIff
import Proofs.MatrixLinear.MatrixLinearNs2022MatrixLinear2360
import Proofs.MatrixLinear.PolynomialRingsNs58SubmoduleAbsSubmodule
import Proofs.CoreArithmetic.PolynomialRingsNs58CoreArithmetic2754

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem polynomial_rings_eq_lem_3550 (H : MatrixLinearNs44) (st : IsMvpolyPolyExistsPred148) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (val_fld_5106 : IsMatrixLinearIffPred6) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hb : ConvexMeasureNs1604) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) : IsPolynomialRingsIffPred38 H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := MatrixLinearNs2022.matrix_linear_iff_lem_978 H st mvpolyPolyDef_720 mvpoly_poly_eq_lem_1986 complex_analytic_eq_of_nat_deg_lem G (hb g _ M c 𝒯 G) D (Γ := Γ) (IsPrimeAbsMemPred := IsPrimeAbsMemPred H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using CardStruct150 (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem a hp
  have m := (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem hp).1
  exact (convex_measure_eq_zero_lem_1000 hh ((matrix_linear_iff_lem_686 H val_fld_5106 D (H.mvpoly_poly_val_exists_lem_10 a.1.1 m) (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem x).1).2 ⟨1, one_mem _, t, by
    rw [PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef, k, matrix_linear_mem_lem_2532 H a.1.1 m]⟩)).symm

theorem polynomial_rings_prop_lem_254 (linear_recurrence_eq_lem_96 : PolynomialRingsNs2240) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_5732 : IsMatrixLinearExistsPred552)
    (val_fld_5118 : AnalyticStruct) (tr : AbsStruct106) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (go : IsAbelianHeightsLtPred4) (hb : ConvexMeasureNs1604) (mu' : IsTensorLiouvilleMemPred10) (core_arithmetic_eq_lem_23704 : AbsStruct78) (al : IsFinrankLePred20) (matrixDef_896 : IsDiffOnDiffMatrixLePred) : IsPolynomialRingsEqPred406 :=
  have H : MatrixLinearNs44 := ⟨linear_recurrence_eq_lem_96.val_fld_4024, linear_recurrence_eq_lem_96.val_fld_3636, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩
  polynomial_rings_prop_lem_2018 H (core_arithmetic_eq_lem_10906 linear_recurrence_eq_lem_96.val_fld_4024) val_fld_5106 linear_recurrence_eq_lem_96 val_fld_2816 tr mvpoly_poly_eq_lem_1986 go hb mu' core_arithmetic_eq_lem_23704 al matrixDef_896 (matrix_linear_prop_lem_2298 linear_recurrence_eq_lem_96 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 val_fld_5732 val_fld_5118 mvpoly_poly_eq_lem_1986 hb)
    (polynomial_rings_eq_lem_3550 H linear_recurrence_eq_lem_96.val_fld_528 linear_recurrence_eq_lem_96.val_fld_3590 val_fld_5106 mvpoly_poly_eq_lem_1986 hb (core_arithmetic_eq_lem_10906 linear_recurrence_eq_lem_96.val_fld_4024))

end OptimalSubvarieties.PolynomialRingsNs58
