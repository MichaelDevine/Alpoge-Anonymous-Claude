import Proofs.PolynomialRings.JMatrixEq1402
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.J
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.ArtinGaloisNs2080.P
open PureShimura.W (matrix_eq_lem_36 deriv_eq_zero_lem Int CoreArithmeticNs146 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMvpolyPolyExistsPred54 ComplexAnalyticNs18 CoreArithmeticNs40 norm_integral_eq_of_measurable_lem MatrixLinearReductionNs ConvexMeasureGenNs SchemesCurvesNs450 IsMvpolyPolyIdealMemPred8 WittSubspaceNs386 coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixMatrixExistsPred24)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem)
open PureShimura.N.CoreArithmeticNs322 (coreArithmeticDef_1116)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : PolynomialRingsNs280} {M w : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (c : ComplexAnalyticNs30 D)
omit c in
theorem polynomial_rings_prop_lem_1894 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (fr : Lie.MvpolyPolyCoeffStruct60) (lv : F.CanonicalHeights) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8)
    (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsNormLePred22 : FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (he : IsConvexSumExistsPred) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (dg : IsConvexSumEventuallyPred) (polynomial_rings_eq_lem_2330 : MatrixLinearNs1218) : MatrixLinearNs578 := fun n => by
  obtain ⟨c₁, -, H⟩ := polynomial_rings_eq_lem_2330 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d polynomial_rings_lt_lem_158 fs h k hk y hy g matrix_linear_mem_lem_2394 => ?_⟩
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (artin_galois_ne_zero_lem_200 poly_prop_of_coeff_lem_4 p d h hy)
  obtain ⟨μ, hμ⟩ := combinatorics_graph_le_lem_2872 c hc ce mvpolyPolyDef_182 poly_prop_of_coeff_lem_4 wz he p d polynomial_rings_lt_lem_158 (fun i => (fs i).1.1) h hy n0
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := convex_mem_lem_2 c hy
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 (by positivity) (fun i => by
    have f : D.ArtinGaloisNs1316 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(CoreArithmeticNs3660 D).sub_mem ((CoreArithmeticNs3660 D).smul_mem (fs i).1 _)
      ((CoreArithmeticNs3660 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := submodule_mem_lem_284 ch artinGaloisDef_260 cn coreArithmeticDef_1672 IsNormLePred22 IsMatrixSumEqPred2 p d f
    exact polynomial_rings_eq_of_norm_lem_10 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (matrix_linear_le_lem_14 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := matrix_abs_exists_lem_12 c hy (ComplexAnalyticNs6.MatrixLinearNs984.sum_mem_of_ideal_lem_10 c hc ce fr) g1
  have mG : convexMeasureDef_662 y c G ∈ CoreArithmeticNs3660 D := ⟨polynomial_rings_eq_of_diff_on_diff_lem c g1.1, C, _, hC⟩
  have derivSumDef_2 := (val_iff_lem_414 c mvpolyPolyDef_182 hy g1.1).differentiableAt
  have h_eq_hyp_6418 := ((val_iff_lem_414 c mvpolyPolyDef_182 hy (diff_on_diff_eq_lem_40 c matrix_linear_mem_lem_2394)).differentiableAt.fun_mul ((derivSumDef_2.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => mvpoly_poly_le_of_submodule_lem y c g z * (G z ^ 2)⁻¹) 0 = a at h_eq_hyp_6418
  have dA : Differentiable ℂ fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := core_arithmetic_le_lem_1400.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (polynomial_rings_mem_lem_408 c (x := x) (f := 0) m).1)
  have polynomial_rings_le_lem_1280 : convexMeasureDef_662 y c (fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ CoreArithmeticNs3660 D :=
    ⟨polynomial_rings_eq_of_diff_on_diff_lem c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => deriv_eq_lem_272 c (y := y) (G := fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖convexMeasureDef_662 y c (fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize convexMeasureDef_662 y c (fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at polynomial_rings_le_lem_1280 hA hC'
  have log_height_discr_finrank_exists_lem := mul_mem (_root_.pow_mem mG 2) polynomial_rings_le_lem_1280
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := H D hn M ((deriv_eq_zero_lem D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d log_height_discr_finrank_exists_lem.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (s x) (s y) → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ x ≠ y → convexMeasureDef_662 y c G (arithmeticAction γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) m
    refine coreArithmeticDef_2204 _ (polynomial_rings_mem_lem_408 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(polynomial_rings_mem_lem_408 c m').2, show s (arithmeticAction γ x) j = _ from (fs j).2 γ i x m, show s (arithmeticAction γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have matrix_linear_mem_lem_1776 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, γ ≠ 1 → convexMeasureDef_662 y c G (arithmeticAction γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (ncard_supp_eq_zero_of_lin_indep_lem lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D 1 k f x = f x := fun f x m => by
    rw [CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn m, one_pow, div_one]
  have convexMeasureDef_642 : ∀ f, mvpoly_poly_le_of_submodule_lem y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (polynomial_rings_mem_lem_408 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [matrix_linear_mem_lem_1776 γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← convexMeasureDef_642 A, hA _ core_arithmetic_le_lem_2942, convexMeasureDef_662, sub_self, map_zero, add_zero, convexMeasureDef_642]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce v
    have matrix_linear_le_lem_2338 := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => fun f m => ((core_arithmetic_eq_lem_1398 cn matrix_linear_le_lem_368 lv D).2.2 γ k f (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2)).1 m
    have fd : ∀ f, D.ComplexAnalyticNs154 f → matrix_eq_lem_36 D (c.B *ᵥ u) f y = fderiv ℂ (mvpoly_poly_le_of_submodule_lem y c f) 0 u := fun f o => by rw [deriv_eq_lem_210 c o hy, artin_galois_eq_lem_1962]
    have polynomial_rings_prop_lem_664 := fun f (o : D.ComplexAnalyticNs154 f) => (val_iff_lem_414 c mvpolyPolyDef_182 hy (diff_on_diff_eq_lem_40 c o)).differentiableAt.hasFDerivAt
    refine ((linear_recurrence_eq_lem_228 y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (matrix_linear_le_lem_2338 γ _ log_height_discr_finrank_exists_lem).1, (((polynomial_rings_prop_lem_664 _ (core_arithmetic_mem_lem_998 c (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2) mG).1).pow 2).fun_mul (polynomial_rings_prop_lem_664 _ (matrix_linear_le_lem_2338 γ _ polynomial_rings_le_lem_1280).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (mvpoly_poly_le_of_submodule_lem y c (CombinatoricsGraphNs1064.idealIdealDef D γ k (convexMeasureDef_662 y c G ^ 2 * A))) _ 0).fderiv,
        convexMeasureDef_642, matrix_linear_mem_lem_1776 γ q]
      simp
    rw [fd _ (matrix_linear_le_lem_2338 1 _ log_height_discr_finrank_exists_lem).1, fd _ matrix_linear_mem_lem_2394, ((derivSumDef_2.hasFDerivAt.pow 2).fun_mul h_eq_hyp_6418 |>.congr_of_eventuallyEq
      ((derivSumDef_2.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (mvpoly_poly_le_of_submodule_lem y c g) _ 0).fderiv,
      ((derivSumDef_2.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((matrix_linear_le_lem_2040.eventually_mem core_arithmetic_le_lem_2942).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (deriv_eq_lem_272 c m) (hA z m))) :
          HasFDerivAt (mvpoly_poly_le_of_submodule_lem y c (CombinatoricsGraphNs1064.idealIdealDef D (1 : D.core_arithmetic_eq_of_matrix_lem_476 M) k (convexMeasureDef_662 y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]⟩]
end PureShimura.CoreArithmeticNs3740.J
