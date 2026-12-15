import Proofs.MatrixLinear.JSqrtMem
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.ComplexAnalyticNs10SubmoduleEqZero
import Proofs.CombinatoricsGraph.PolynomialRingsNs1986NormEq428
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
open MatrixLinearNs2372.CurveReduction
open MatrixLinearNs2372 (ex)
variable {D : PolynomialRingsNs280} {M k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_exists_lem_868 (matrix_linear_eq_lem_4540 : PureShimuraBounds.W.ComplexAnalyticNs10.IsSubmoduleEqZeroPred) (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (artin_galois_mem_lem_526 : IsArtinGaloisExistsPred328) (nd : WittSubspaceNs386) {D₀ : PolynomialRingsNs280} (s₀ : IsPolynomialRingsNeZeroPred D₀) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) ι (X Z k : ℕ) f, IsPolynomialRingsNeZeroPred D →
    D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < k → f ∈ D.IsNormAbsExistsPred8 → (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k f y ≤ 1) → ∀ x, MatrixLinearReductionNs D Z x →
      ∃ y, MatrixLinearReductionNs D ((X + 2) ^ c) y ∧ norm_integral_eq_of_measurable_lem D k f x ≤ (X + Z + 2) ^ (c * k) * norm_integral_eq_of_measurable_lem D k f y := .up (.abelianHeightsDef_120 (j := 892) (core_arithmetic_eq_lem_3978 cn tr artin_galois_mem_lem_526 nd s₀ n) fun R _ s =>
  ⟨PureShimuraBounds.A 892 R, le_refl (PureShimuraBounds.A 892 R), PureShimuraBounds.W.ComplexAnalyticNs10.core_arithmetic_eq_lem_3978 matrix_linear_eq_lem_4540 (PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_lem_370.1 s.1) s.2 s₀⟩)
theorem diff_on_diff_card_eq_zero_lem_2 (polynomial_rings_exists_lem_148 : MatrixLinearNs2372.ArtinGaloisNs1548) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1986.sum_eq_zero_of_mvpoly_poly_lem_30 n⟩
theorem matrix_linear_eq_lem_9540 (matrix_linear_eq_lem_4540 : PureShimuraBounds.W.ComplexAnalyticNs10.IsSubmoduleEqZeroPred) (ch : N.PolynomialRingsMapsNs) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsMvpolyPolyCardExistsPred10 : IsArtinGaloisEqPred1510) (co : FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (polynomial_rings_exists_lem_148 : MatrixLinearNs2372.ArtinGaloisNs1548) : IsMatrixLinearEqPred234 := by
  intro tr norm_le_lem_256 _ nu hl artin_galois_mem_lem_526 mvpolyPolyDef_720 supp_coeff_eq_lem_16 nd core_arithmetic_ne_zero_lem_632 matrix_linear_le_lem_368 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := matrix_linear_exists_lem_868 matrix_linear_eq_lem_4540 cn tr artin_galois_mem_lem_526 nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := mvpolyPolyDef_720 n
  obtain ⟨h_step_hyp_20200, h_step_hyp_58202⟩ := supp_coeff_eq_lem_16 n
  obtain ⟨c₆, h_step_hyp_9106⟩ := core_arithmetic_ne_zero_lem_632 n
  obtain ⟨h_le_hyp_1694, h_step_hyp_45728⟩ := matrix_linear_le_lem_368 n
  obtain ⟨h_computable_hyp_50, h_step_hyp_30288⟩ := diff_on_diff_card_eq_zero_lem_2 polynomial_rings_exists_lem_148 n
  obtain ⟨h_le_hyp_4112, h_step_hyp_33276⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => W + (W + 3) ^ h_step_hyp_20200 := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  obtain ⟨e, he⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ h_le_hyp_1694 * h_computable_hyp_50) ^ 2 * ((h_le_hyp_4112 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  refine ⟨e, fun D ι X k j f sum_eq_lem_636 hn complexAnalyticDef_134 a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := complexAnalyticDef_134.2.2.2.2.1
  have core_arithmetic_le_lem_4728 : D.MatrixLinearNs62 D 1 := (show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (D.core_arithmetic_eq_of_matrix_lem_476 3).one_mem)
  have deriv_norm_integral_le_lem_2 : ∀ B, 0 < B → IsMatrixMatrixExistsPred24 B (1 : CoreArithmeticNs1920 D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn sum_eq_lem_636 dt 1 1 _ core_arithmetic_le_lem_4728 (deriv_norm_integral_le_lem_2 1 one_pos) (val_lt_lem_18.ge mvpoly_poly_coeff_le_lem_62)
  beta_reduce
  obtain ⟨u₀, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h_step_hyp_9106 D X hn sum_eq_lem_636 dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have linear_recurrence_eq_lem_486 : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 linear_recurrence_eq_lem_486 ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := wittMvpolyPolyDef_84 y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 linear_recurrence_eq_lem_486) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_lt_hyp_1872 := IsMvpolyPolyCardExistsPred10 D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ matrixMatrixDef_4 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (core_arithmetic_eq_lem_20322 y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_step_hyp_45728 D X hn sum_eq_lem_636 dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, CoreArithmeticNs812 c₃ D 1 p (d := deriv_eq_zero_lem D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have abelianHeightsDef_260 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have complexAnalyticDef_38 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at abelianHeightsDef_260 complexAnalyticDef_38
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, matrix_linear_eq_lem_9940⟩ := h_step_hyp_30288 _ en (((l + 1) * h_le_hyp_4112 * c₁ + c₂ + 1) * (k + k₀))
  refine matrix_linear_le_lem_1556 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ h_le_hyp_1694) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (h_le_hyp_4112 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.ArtinGaloisNs1316 3 k fun x => ∑ i, u i * f i x := core_arithmetic_iff_lem_556.1 (sum_mem_lem_1572 (fun i => combinatorics_graph_le_lem_1354 le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, linear_recurrence_eq_lem_228⟩ := matrix_linear_exists_lem_344 cn (witt_subspace_eq_lem_688 g u1) (core_arithmetic_eq_lem_14290 ch cn coreArithmeticDef_1672 co (witt_subspace_eq_lem_688 g u1) (FinitelyGeneratedOfDegree.matrix_linear_eq_lem_8178 coreArithmeticDef_1672 three_pos g h_lt_hyp_1872)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 linear_recurrence_eq_lem_228 v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F sum_eq_lem_636 hn complexAnalyticDef_134 K0 f1.1 f2 x (by_contra fun mvpoly_poly_eq_lem_1152 => (linear_recurrence_eq_lem_228.trans_le (h_step_hyp_58202 D X hn sum_eq_lem_636 dt _ 1 1 1 _ 1 F l1 core_arithmetic_le_lem_4728
    (mul_one _) (deriv_norm_integral_le_lem_2 1 one_pos) K0 (combinatorics_graph_le_lem_1354 le_rfl f1) (fun y m => f2 y m.1) x (val_lt_lem_18.ge m) mvpoly_poly_eq_lem_1152)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y core_arithmetic_le_lem_4728 (deriv_norm_integral_le_lem_2 _ (by omega)) (val_lt_lem_18.ge t.1).2 (matrix_linear_mem_lem_2484 t (Nat.le_add_right _ _))
  have := core_arithmetic_eq_lem_236 cn norm_le_lem_256 (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => matrix_linear_eq_lem_9940 _ r d
    fun a o => by rw [IsNormLePred22, v0 p hp a o, zero_mul, zero_div]) (polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [core_arithmetic_eq_lem_5260 cn f1 i t.1] at this
  refine (linear_recurrence_eq_lem_228.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (matrix_linear_le_lem_1034 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_step_hyp_33276 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left abelianHeightsDef_260.le _))
end PureShimura.CoreArithmeticNs3740.J
