import Proofs.CombinatoricsGraph.VDiffOnDiff
import Proofs.CoreArithmetic.AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.VCoreArithmeticNs2662
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.V
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 ConvexMeasureGenNs IsAnalyticNormLePred CoreArithmeticNs3128)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred CoreArithmeticNs1730)
def CombinatoricsGraphNs584 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), CoreArithmeticNs3740.MatrixLinearNs92 D t z → y ∈ SchemesCurvesNs450 D t → D.ComplexAnalyticNs154 f → (∀ x ∈ SchemesCurvesNs450 D t, norm_integral_eq_of_measurable_lem D k f x ≤ 1) →
  c * derivDef_10 D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ SchemesCurvesNs450 D t, ConvexMeasureGenNs D r x z → norm_integral_eq_of_measurable_lem D k f x ≤ ε) →
    norm_integral_eq_of_measurable_lem D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem CombinatoricsGraphNs584.core_arithmetic_eq_lem_15082 : CombinatoricsGraphNs584  → IsDiffOnDiffCardEqZeroPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CombinatoricsGraphNs584.coe : Coe (CombinatoricsGraphNs584 ) (IsDiffOnDiffCardEqZeroPred ) := ⟨CombinatoricsGraphNs584.core_arithmetic_eq_lem_15082⟩
theorem combinatorics_graph_eq_lem_792 (tensorKronecker : ArtinGaloisStruct496) (nm : MatrixLinearNs1174) (artin_galois_eq_lem_5994 : MatrixLinearNs936) (det_eq_lem_342 : MeasurableSubmoduleStruct) : CombinatoricsGraphNs584 := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, artin_galois_eq_lem_5994 n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m core_arithmetic_iff_lem_206 hy hf b hc abelianHeightsDef_526 r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z core_arithmetic_iff_lem_206
  have matrix_linear_mem_lem_1776 := core_arithmetic_iff_lem_206.2.2.2
  have d0 : 0 ≤ derivDef_10 D z y := matrix_linear_le_lem_2120 matrix_linear_mem_lem_1776 _
  have d1 : c₁ * derivDef_10 D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.combinatorics_graph_eq_lem_462.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.combinatorics_graph_eq_lem_462.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have witt_subspace_eq_lem_2272 : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, derivDef_10 D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have artin_galois_prop_lem_1672 : ∀ g, D.ComplexAnalyticNs154 g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := ((tensorKronecker D z matrix_linear_mem_lem_1776).1 g).1 h
    exact (h_mvpoly_poly_hyp_26.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (h_mem_hyp_3796 _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, norm_integral_eq_of_measurable_lem D k f (χ ((4 * s) • a)) ≤ ‖IsNormLePred22 D k f z (χ ((4 * s) • a))‖ ∧
      ‖IsNormLePred22 D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * norm_integral_eq_of_measurable_lem D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have core_arithmetic_le_lem_5742 := witt_subspace_eq_lem_2272 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have core_arithmetic_le_lem_5916 : 0 ≤ derivDef_10 D z x := matrix_linear_le_lem_2120 matrix_linear_mem_lem_1776 _
    obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := h0 D hn x x1 z matrix_linear_mem_lem_1776
    have polynomial_rings_le_lem_1608 : rho D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans polynomial_rings_not_lem_24)
    have polynomial_rings_le_lem_1756 : 1 ≤ 2 ^ (16 * c₁ + c₀) * rho D x z := convexMeasureDef_106.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have polynomial_rings_le_lem_1080 := one_le_pow₀ (n := k) polynomial_rings_le_lem_1756
    have val_fld_6070 : rho D x z ^ k ≤ √(rho D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at polynomial_rings_le_lem_1080
    rw [norm_eq_lem_434 D k f x z ((tensorKronecker D z matrix_linear_mem_lem_1776).2.2.1 x x1).2.1 (norm_pos_iff.2 ((tensorKronecker D z matrix_linear_mem_lem_1776).2.2.1 z matrix_linear_mem_lem_1776).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 polynomial_rings_le_lem_1608), le_mul_of_one_le_right (norm_nonneg _) (polynomial_rings_le_lem_1080.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (det_eq_lem_342 m (fun s => IsNormLePred22 D k f z (χ ((4 * s) • a))) r _ _
    (((artin_galois_prop_lem_1672 f hf).mul ((artin_galois_prop_lem_1672 _ (diff_matrix_det_eq_lem_2 D (CombinatoricsGraphNs1064.tensorKronecker D z))).pow k)).div_const _) abelianHeightsDef_526 r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, witt_subspace_eq_lem_2272 r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem combinatorics_graph_prop_lem_1222 (cn : IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (nm : MatrixLinearNs1174) (artin_galois_eq_lem_5994 : MatrixLinearNs936) (det_eq_lem_342 : MeasurableSubmoduleStruct) (core_arithmetic_eq_lem_10090 : MatrixLinearNs1016) (card_le_of_mvpoly_poly_lem_20 : MatrixLinearNs1592) (dec : MatrixLinearNs2138) (IsSumZmodLePred8 : CoreArithmeticNs3128) (core_arithmetic_ne_zero_lem_632 : MatrixLinearNs954)
    (core_arithmetic_eq_lem_9206 : MatrixLinearNs2832) (matrix_linear_eq_lem_3886 : MatrixLinearNs2184) : MatrixLinearNs1018 := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨artinGaloisDef_92, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨cont_deriv_norm_eq_lem_4, hD⟩, ⟨mvpoly_poly_coeff_le_lem_92, hC⟩, ⟨mvpoly_poly_eq_lem_1628, hP⟩, ⟨artinGaloisDef_1328, hL⟩, ⟨h_mem_hyp_3274, -, hO⟩, h_le_hyp_6934, -, hU⟩ :=
    matrix_linear_eq_lem_3886 D₀ y₀ t₀ C₀ n, core_arithmetic_eq_lem_9206 D₀ y₀ t₀ C₀ n, dec n, card_le_of_mvpoly_poly_lem_20 n, core_arithmetic_eq_lem_1200 core_arithmetic_ne_zero_lem_632 n, IsSumZmodLePred8 n, combinatorics_graph_eq_lem_792 tensorKronecker nm artin_galois_eq_lem_5994 det_eq_lem_342 n, nm n
  obtain ⟨c₁, p1⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + (W ^ cN * 2 ^ h_le_hyp_6934 + W ^ artinGaloisDef_92)) ^ mvpoly_poly_eq_lem_1628 + W := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a, p2⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (artinGaloisDef_1328 * W + 1) * ((W + 1 + (W ^ artinGaloisDef_92 + W ^ cN + h_mem_hyp_3274 + 1)) ^ mvpoly_poly_coeff_le_lem_92 + 3) ^ mvpoly_poly_eq_lem_1628 + (W + (W + 1 + W ^ artinGaloisDef_92) ^ cont_deriv_norm_eq_lem_4) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨c₂, core_arithmetic_ne_zero_lem_70⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun M => (3 * M * a + 1) * (h_mem_hyp_3274 * M + 3 * M * a * (cN * M) + 2 + 1) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ artinGaloisDef_92 + (X + 2) ^ cN + h_mem_hyp_3274 + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (polynomial_rings_prop_lem_952 D)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ h_le_hyp_6934 + (X + 2) ^ artinGaloisDef_92) k₀ ((insert (coreArithmeticDef_224 ι y₀) (S.image (·.2))).filter
    (MatrixLinearReductionNs D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have witt_subspace_eq_lem_2272 := (Finset.card_filter_le (insert (coreArithmeticDef_224 ι y₀) (S.image (·.2))) (MatrixLinearReductionNs D ((X + 2) ^ cN * 2 ^ h_le_hyp_6934 + (X + 2) ^ artinGaloisDef_92))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at wittMvpolyPolyDef_84
  generalize Finset.card _ = N at wittMvpolyPolyDef_84 witt_subspace_eq_lem_2272
  refine ⟨u, ⟨u1, _, matrix_linear_eq_lem_4104.1, artin_galois_exists_lem_382 (wittMvpolyPolyDef_84 _ ⟨.inl rfl, matrix_linear_le_lem_1340 matrix_linear_eq_lem_4104 (by omega)⟩)⟩, core_arithmetic_eq_lem_20322, fun Γ Y k f C i l L mvpoly_poly_le_of_submodule_lem h => ?_⟩
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := (mvpoly_poly_eq_lem_1986 i).2.2.2.2 B l mvpoly_poly_le_of_submodule_lem
  refine ⟨IsMvpolyPolyCardExistsPred10 cn tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec s L core_arithmetic_le_lem_4728 core_arithmetic_le_lem_3670 h (by omega) u1 core_arithmetic_eq_lem_20322, fun linear_recurrence_eq_lem_476 hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (matrix_linear_eq_zero_lem_1386 _ _ _ _))⟩
  obtain ⟨g1, x, x1, core_arithmetic_le_lem_5742⟩ := core_arithmetic_exists_lem_14 hC C0
  have g := core_arithmetic_le_lem_1442 h ((C⁻¹ : ℝ) : ℂ)
  have mvpolyPolyDef_720 := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 linear_recurrence_eq_lem_476 g g1 x x1 n).trans det_eq_lem_278).not_gt core_arithmetic_le_lem_5742
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := hN D ι X t s hn b E B _ k _ linear_recurrence_eq_lem_476 g.1.1 i l mvpoly_poly_le_of_submodule_lem x x1 g1 mvpolyPolyDef_720
  obtain ⟨γ, h_mem_hyp_2934, p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := s2 l y core_arithmetic_le_lem_4728 (matrix_linear_eq_lem_4126 core_arithmetic_le_lem_3670 (by omega)) core_arithmetic_le_lem_1694.2 (matrix_linear_le_lem_1340 y2 (by omega))
  have h_step_hyp_49720 := (D.core_arithmetic_eq_of_matrix_lem_476 3).inv_mem h_mem_hyp_2934
  have matrix_linear_mem_lem_1776 := core_arithmetic_eq_lem_17742 h_step_hyp_49720 (core_arithmetic_eq_lem_25562 core_arithmetic_exists_lem_182) ⟨core_arithmetic_exists_lem_1208.1, matrix_linear_ne_zero_lem_334⟩
  have matrix_linear_ne_zero_lem_38 : h_mem_hyp_3274 * derivDef_10 D (arithmeticAction γ⁻¹ p.2) y ≤ 1 := by
    rw [((tensorKronecker D _ matrix_linear_mem_lem_1776.1).2.2.1 y core_arithmetic_le_lem_1694.1).2.2.1, ← core_arithmetic_mem_lem_396 h_mem_hyp_2934, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, mul_inv_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]
    refine (mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_1208.2 h_mem_hyp_3274.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show h_mem_hyp_3274 ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have matrix_linear_mem_lem_616 := wittMvpolyPolyDef_84 p.2 ⟨.inr ⟨p, witt_subspace_eq_lem_336, rfl⟩, matrix_linear_le_lem_1340 (T := (X + 2) ^ cN * 2 ^ h_le_hyp_6934) ⟨core_arithmetic_exists_lem_1208.1, fun v o => ((core_arithmetic_ne_zero_lem_298 h_mem_hyp_2934 y2).2 v o).trans (by
    have w := (hU D hn _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h_mem_hyp_2934) core_arithmetic_le_lem_1694.1) _ core_arithmetic_exists_lem_1208.1).2.2.2.1 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v))
    have abelianHeightsDef_260 := matrix_linear_exists_lem_464 core_arithmetic_exists_lem_1208
    have complexAnalyticDef_38 := matrix_linear_le_lem_2120 core_arithmetic_exists_lem_1208.1 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v))
    rw [((tensorKronecker D _ core_arithmetic_exists_lem_1208.1).2.2.1 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h_mem_hyp_2934) core_arithmetic_le_lem_1694.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ complexAnalyticDef_38)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← core_arithmetic_eq_lem_5260 cn h_step_hyp_49720 core_arithmetic_exists_lem_1208.1 (matrix_linear_eq_lem_7204 u1 h_step_hyp_49720 core_arithmetic_exists_lem_1208.1)] at matrix_linear_mem_lem_616
  generalize arithmeticAction γ⁻¹ p.2 = z at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := card_prod_le_lem_38 X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left val_fld_1812 a)
  have hM := core_arithmetic_ne_zero_lem_70 M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) artinGaloisDef_92
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have matrix_linear_le_lem_238 : (artinGaloisDef_1328 * k₀ + 1) * (N + 2) ^ mvpoly_poly_eq_lem_1628 ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (witt_subspace_eq_lem_2272.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have matrix_linear_le_lem_1950 : X + 2 + (X + Y + (X + B + 2) ^ artinGaloisDef_92 + k + 1 + 2) ^ cont_deriv_norm_eq_lem_4 ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ artinGaloisDef_92 + k + 1 + 2) ^ cont_deriv_norm_eq_lem_4 = Z at matrix_linear_le_lem_1950 h_val_hyp_172
  generalize (N + 2) ^ mvpoly_poly_eq_lem_1628 = H at matrix_linear_le_lem_238 matrix_linear_mem_lem_616
  obtain ⟨m, em⟩ : ∃ m, m = h_mem_hyp_3274 * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have val_fld_864 : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg abelian_heights_eq_lem_2914 _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have CoreArithmeticNs3418 : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨mvpoly_poly_tot_deg_exists_lem_18 core_arithmetic_le_lem_4728, core_arithmetic_mem_lem_906 core_arithmetic_le_lem_2850, matrix_linear_mem_lem_1776.2, matrix_linear_mem_lem_1776.1⟩ core_arithmetic_le_lem_1694 g.1.1 g1 matrix_linear_ne_zero_lem_38 (by positivity)
    ((div_le_one CoreArithmeticNs3418).2 (one_le_pow₀ one_le_two)) fun x x1 core_arithmetic_le_lem_5742 => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (mvpoly_poly_tot_deg_exists_lem_18 core_arithmetic_le_lem_4728) (core_arithmetic_mem_lem_906 core_arithmetic_le_lem_2850) u1.1.1 (by omega) (by positivity) (fun y m => core_arithmetic_eq_lem_20322 y m.1) x x1 z matrix_linear_mem_lem_1776 core_arithmetic_le_lem_5742)).1
      have v2 := (mul_le_mul_of_nonneg_right val_fld_864 (matrix_linear_eq_zero_lem_1386 _ _ _ _)).trans_lt (H x x1)
      have v3 : ((artinGaloisDef_1328 : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * norm_integral_eq_of_measurable_lem D k₀ u z := (mul_le_mul_of_nonneg_left matrix_linear_mem_lem_616 (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_linear_le_lem_238) (matrix_linear_eq_zero_lem_1386 _ _ _ _)))
      have matrix_linear_le_lem_1238 := mul_le_mul_of_nonneg_left v1 CoreArithmeticNs3418.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ CoreArithmeticNs3418.ne', mul_sub] at matrix_linear_le_lem_1238
      have primeSpectrumIdealPrimeDef_4 := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * norm_integral_eq_of_measurable_lem D k₀ u x by linarith) (matrix_linear_eq_zero_lem_1386 D k f x)
      rw [exp_le_lem_404 C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [matrix_linear_eq_lem_5634, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (h_mem_hyp_3274 * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (core_arithmetic_le_lem_5742.trans_le (h_val_hyp_172.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (matrix_linear_eq_zero_lem_1386 _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) matrix_linear_le_lem_1950
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end PureShimura.MatrixLinearNs1676.V
