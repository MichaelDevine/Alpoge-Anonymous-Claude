import Proofs.MatrixLinear.ESubmoduleExistsPrime
import Proofs.MatrixLinear.WittSubspaceNs1172MatrixLinearExists
import Proofs.ArtinGalois.BArtinGaloisExistsPart2
import Proofs.ArtinGalois.ArtinGaloisNs1758ArtinGalois1206
import Proofs.MatrixLinear.ArtinGaloisNs896MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticEqPart58
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmetic2490

set_option autoImplicit false
namespace PureShimuraBounds.ArtinGaloisNs2270
open PureShimura ArtinGaloisNs896 PolynomialRingsNs606
theorem core_arithmetic_eq_lem_2182 : IsCoreArithmeticEqPred1218 := fun lv core_arithmetic_le_lem_6338 val_fld_3346 _ _ _ _ p r sum_eq_lem_1098 S x rk ty => by
  have ne := CoreArithmeticNs2858.core_arithmetic_eq_lem_2216
  have h_step_hyp_24102 := polynomial_rings_eq_lem_5314; have polynomial_rings_eventually_lem_80 := B.polynomial_rings_eventually_lem_80; have core_arithmetic_le_lem_4662 := B.core_arithmetic_le_lem_4662; have mvpoly_poly_eq_lem_1152 := linear_recurrence_eq_lem_364; have mk := matrix_linear_eq_lem_9598; have h_step_hyp_59162 := linear_recurrence_eq_lem_692
  have := linear_recurrence_eq_lem_944; have := ArtinGaloisNs896.A.poly_mem_lem_26; have := ArtinGaloisNs896.A.witt_subspace_eq_lem_654; have := ArtinGaloisNs896.A.artin_galois_exists_lem_670; have := ArtinGaloisNs896.A.finrank_abs_eq_lem_8; have := WittSubspaceNs1172.inj_exists_lem_44; have := PolynomialRingsNs402.poly_exists_lem_4; have log := artin_galois_eq_lem_3230
  have polynomialRingsDef_452 := CoreArithmeticNs2568.PolynomialRingsNs402.artin_galois_eq_lem_918; have := linear_recurrence_eq_lem_86
  have : MvpolyPolyMatrixStruct6 := matrix_eq_lem_1504 mvpoly_poly_eq_lem_1152
  have artin_galois_eq_lem_5126 : IsAbsMemPred40 := by apply IsMatrixLinearEqPred868 <;> with_reducible assumption
  have gen : PolynomialRingsNs1888 := by apply IsMatrixLinearEqPred454 <;> with_reducible assumption
  have ta : combinatoricsGraphDef_604 := by apply MatrixLinearNs462.core_arithmetic_eq_lem_246 <;> with_reducible assumption
  have prod_mem_of_submodule_lem_12 : ArtinGaloisNs896.IsMvpolyPolyExistsPred266 := by apply WittSubspaceNs1172.prod_mem_of_submodule_lem_12 <;> with_reducible assumption
  have witt_subspace_eq_lem_2366 : IsSeparableLePred2 := by apply WittSubspaceNs1172.linear_recurrence_eq_lem_20 <;> with_reducible assumption
  have coreArithmeticDef_610 : IsArtinGaloisEqPred928 := by apply WittSubspaceNs1172.linear_recurrence_eq_lem_148 <;> with_reducible assumption
  have diff_matrix_det_eq_lem : IsArtinGaloisExistsPred580 := by apply ArtinGaloisNs678.matrix_linear_eq_lem_376 <;> with_reducible assumption
  have IsNormAbsLtPred : IsDetNormExistsPred := by apply CoreArithmeticNs1426.linear_recurrence_lt_lem_22 <;> with_reducible assumption
  have ch : ∀ {R}, ArtinGaloisNs2270.IsSumExistsPred4 R → ∃ c ≤ A 9 R, primeDef_12 c := fun a => artin_galois_exists_lem_556 a.1 a.2.1 p a.2.2 r
  have supp_coeff_eq_lem_2 : ∀ {D U₀ R}, ArtinGaloisNs2270.IsSumExistsPred4 R → PrimeStruct102 S D U₀ R → ∃ c ≤ A 80 R, coreArithmeticDef_966 S D c := fun a i => mvpoly_poly_le_of_submodule_lem (E.ArtinGaloisNs210.artin_galois_exists_lem_882 a.1 S _ i.finrankDef_12.2)
  have core_arithmetic_eq_lem_13686 : ∀ {D U₀ R}, PrimeStruct102 S D U₀ R → ∃ c ≤ A 9 R, ∃ n ≤ A 9 R, coreArithmeticDef_176 S D c n := fun i => i.matrix_linear_ne_zero_lem_412.imp fun _ h => ⟨IsIdealAbsExistsPred h.1, convexMeasureDef_642 h.2⟩
  have pl : ∀ {D U₀ D' h_step_hyp_51246 R}, ArtinGaloisNs2270.IsSumExistsPred4 R → PrimeStruct102 S D U₀ R → PrimeStruct102 S D' h_step_hyp_51246 R → ∃ c ≤ A 80 R, coreArithmeticDef_1220 S D D' c := fun a i i' =>
    IsMatrixLinearLePred (B.matrix_linear_exists_lem_24 (matrix_linear_mem_of_mvpoly_poly_lem_134 a.1) (ch a) h_step_hyp_24102 ne mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 (IsIdealAbsExistsPred i.sz.1) (IsIdealAbsExistsPred i'.sz.1) (core_arithmetic_eq_lem_13686 i) (core_arithmetic_eq_lem_13686 i'))
  have core_arithmetic_le_lem_4224 : ∀ {D U₀ R}, ArtinGaloisNs2270.IsSumExistsPred4 R → PrimeStruct102 S D U₀ R → ∃ N ≤ A 80 R, ∃ ζ, PolynomialRingsNs410 (A 80 R) ζ ∧ ∃ c ≤ A 80 R, coreArithmeticDef_918 S D U₀ c N ζ := fun a i => by
    have : E.PolynomialRingsMapsNs → FinrankSubmoduleStruct2 := fun _ => (ch a).imp fun _ h => h.2
    obtain ⟨r₀, b, _, r2, abs_lt_lem_418, ⟨c, c', b', ζ, z, abs_exists_lem_148⟩, -⟩ := i.abs_exists_lem_148
    exact ⟨r₀, IsIdealAbsExistsPred b, ζ, core_arithmetic_eq_lem_17296 z (IsIdealAbsExistsPred le_rfl), IsMatrixLinearLePred (B.artin_galois_exists_of_prime_lem_12 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 15) a.1) val_fld_3346 PolynomialRingsNs402.polynomial_rings_eq_lem_3050 mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 core_arithmetic_le_lem_4662 artin_galois_eq_lem_5126 witt_subspace_eq_lem_2366
      (by apply B.artin_galois_eq_lem_6664 <;> with_reducible assumption) x rk i.IsCoreArithmeticExistsPred526 r2 abs_lt_lem_418 (IsIdealAbsExistsPred b') abs_exists_lem_148 (mvpoly_poly_le_of_submodule_lem (E.ArtinGaloisNs210.ideal_det_prime_exists_lem a.1 S _ i.finrankDef_12.1))
        (IsMatrixLinearLePred (WittSubspaceNs1172.matrix_linear_exists_of_det_lem_4 (matrix_linear_mem_of_mvpoly_poly_lem_134 a.1) h_step_hyp_59162 _ (IsIdealAbsExistsPred i.sz.1) (det_le_lem_40 a.1 i.sz))))⟩
  refine ⟨fun D U₀ R a i => IsMatrixLinearLePred (ArtinGaloisNs1758.matrix_linear_eq_lem_7704 (matrix_linear_mem_of_mvpoly_poly_lem_134 a.1) h_step_hyp_24102 mk polynomialRingsDef_452 artin_galois_eq_lem_5126 log core_arithmetic_le_lem_6338 ty (supp_coeff_eq_lem_2 a i) (pl a i i) (core_arithmetic_le_lem_4224 a i)
    (IsMatrixLinearLePred (WittSubspaceNs1172.matrix_linear_exists_lem_1108 (matrix_linear_mem_of_mvpoly_poly_lem_134 a.1) val_fld_3346 D (IsIdealAbsExistsPred i.sz.1) (det_le_lem_40 a.1 i.sz)))), fun D D' U₀ h_step_hyp_51246 f R a i ⟨cr, matrix_linear_le_lem_2338, lm, _⟩ i' hf => ?_⟩
  have c : E.PolynomialRingsMapsNs → FinrankSubmoduleStruct2 := fun _ => (ch a).imp fun _ h => h.2
  have : E.PolynomialRingsMapsNs → IsPrimeExistsPred34 := fun h => CombinatoricsGraphNs618.artin_galois_eq_lem_1438 linear_recurrence_eq_lem_944 (c h) h_step_hyp_24102 polynomial_rings_eventually_lem_80
  have st : ArtinGaloisNs678.N.IsArtinGaloisEqPred2160 S := by apply ArtinGaloisNs678.N.matrix_linear_eq_lem_13264 <;> with_reducible assumption
  obtain ⟨r₀, b, _, r2, abs_lt_lem_418, -, abs_exists_lem_148⟩ := i.abs_exists_lem_148
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', b', abs_exists_lem_148⟩ := abs_exists_lem_148 ⟨by_contra fun e => d.cut.matrix_linear_eq_lem_14106.1.1 (funext fun i => absurd i.pos e), d.cut.matrix_linear_eq_lem_14106.1.2⟩
  have mvpoly_poly_le_lem_86 : CoreArithmeticNs3352.complexAnalyticDef_6 D.n ≤ A 4 R := core_arithmetic_le_lem_90 a.1 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a.1 (tensorPower a.1 (ArtinGaloisNs2270.ad a.1 (IsIdealAbsExistsPred i.sz.1) (IsAbelianHeightsLePred24 a.1 (by decide))) (IsIdealAbsExistsPred i.sz.1))) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a.1 (IsIdealAbsExistsPred i.sz.1))
  have t := MatrixLinearNs462.matrix_linear_exists_lem_1204 a.1 D i.sz lm
  exact IsMatrixLinearLePred (ArtinGaloisNs1758.artin_galois_prop_lem_1206 (matrix_linear_mem_of_mvpoly_poly_lem_134 a.1) h_step_hyp_24102 mk polynomialRingsDef_452 (st x.ar.2.1 rk ty) (supp_coeff_eq_lem_2 a i) (supp_coeff_eq_lem_2 a i') (pl a i i') (core_arithmetic_le_lem_4224 a i) (core_arithmetic_le_lem_4224 a i') (IsIdealAbsExistsPred b)
    (IsMatrixLinearLePred (ArtinGaloisNs1758.artin_galois_exists_of_prime_lem_14 (matrix_linear_mem_of_mvpoly_poly_lem_134 a.1) coreArithmeticDef_610 matrix_linear_eq_lem_12424 log h_step_hyp_24102 artin_galois_eq_lem_5126 polynomialRingsDef_452 ty (linear_recurrence_eq_zero_of_card_lem a.1 core_arithmetic_le_lem_6338 val_fld_3346 artin_galois_eq_lem_5126 D matrix_linear_le_lem_2338) (IsIdealAbsExistsPred b) r2 abs_lt_lem_418 (IsIdealAbsExistsPred b') abs_exists_lem_148))
    (IsMatrixLinearLePred (ArtinGaloisNs678.artin_galois_exists_lem_358 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 41) a.1) (mvpoly_poly_le_of_submodule_lem (ch a)) h_step_hyp_24102 polynomial_rings_eventually_lem_80 mvpoly_poly_eq_lem_1152 diff_matrix_det_eq_lem core_arithmetic_le_lem_4662 gen artin_galois_eq_lem_5126 linear_recurrence_eq_lem_86 prod_mem_of_submodule_lem_12 ArtinGaloisNs896.A.witt_subspace_eq_lem_654 S ty (IsIdealAbsExistsPred hf) D (IsIdealAbsExistsPred i.sz.1)
      (IsMatrixLinearLePred (CoreArithmeticNs1426.artin_galois_exists_of_det_lem (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 29) a.1) IsNormAbsLtPred core_arithmetic_le_lem_4662 gen artin_galois_eq_lem_5126 S x.ar.2.2.2.2.2.2.2 ty D (IsIdealAbsExistsPred i.sz.1) (up (det_le_lem_40 a.1 i.sz)) (mvpoly_poly_le_of_submodule_lem t)
        (IsMatrixLinearLePred (matrix_linear_exists_lem_1310 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 15) a.1) D (IsIdealAbsExistsPred i.sz.1) (up mvpoly_poly_le_lem_86) (IsMatrixLinearLePred (sum_eq_lem_1098 _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 6) a.1) (core_arithmetic_le_lem_90 a.1 (ArtinGaloisNs2270.ad a.1 mvpoly_poly_le_lem_86 (IsAbelianHeightsLePred24 a.1 (by decide)))
          (ArtinGaloisNs2270.ad a.1 (ArtinGaloisNs2270.ad a.1 (IsAbelianHeightsLePred24 a.1 (by decide)) (IsIdealAbsExistsPred i.sz.1)) (IsIdealAbsExistsPred i.sz.1))))))))) (mvpoly_poly_le_of_submodule_lem t)))
    (ArtinGaloisNs1758.artin_galois_prop_lem_2744 lv val_fld_3346 WittSubspaceNs1172.core_arithmetic_eq_lem_8278 core_arithmetic_eq_lem_16654 core_arithmetic_le_lem_4662 log linear_recurrence_eq_lem_944 ta prod_mem_of_submodule_lem_12 artin_galois_eq_lem_5126 gen polynomialRingsDef_452 x.abs_exists_lem_148.2.2.2.2.1 ty D' D _))
end PureShimuraBounds.ArtinGaloisNs2270
