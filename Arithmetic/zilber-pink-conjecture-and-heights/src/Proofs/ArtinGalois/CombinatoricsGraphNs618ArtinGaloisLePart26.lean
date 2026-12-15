module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3054
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_84 (w : CombinatoricsGraphNs232 L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    norm_integral_eq_of_measurable_lem ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => norm_integral_eq_of_measurable_lem (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_1508 _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_1500 (w : CombinatoricsGraphNs232 L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  refine (artin_galois_le_lem_84 w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => norm_integral_eq_of_measurable_lem (u i)

theorem artin_galois_le_of_log_card_lem_4 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.PolynomialRingsNs1196 sc q a) (ha : ∀ τ', a τ' = 0) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Γ : Type} [Fintype Γ]
    (Z : towerBound → Γ) (IsConvexMeasureExistsPred82 : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 1 / sc.T := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have matrix_eq_zero_lem_168 : ∀ τ', norm_integral_eq_of_measurable_lem ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J τ') hX
    have h_step_hyp_49946 : sumIntegralDef sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [sumIntegralDef]
    rw [h_step_hyp_49946, sub_zero] at hg
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
    refine (sum_le_lem_1500 w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => matrix_eq_zero_lem_168 τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.W Z)), convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]
    exact Real.sqrt_le_sqrt ((AnalyticZeroFree.log_card_sum_le_lem_20 IsConvexMeasureExistsPred82).trans hcard)
  have h_ideal_eq_hyp_18 : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have val_fld_6406 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right val_fld_6406 (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := h_ideal_eq_hyp_18
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ |tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W Z)| := le_abs_self _
    _ ≤ norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J X) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := abs_le_lem_606 _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (convex_measure_eq_zero_lem_728 _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs h_lt_hyp_1728.le
    _ = 1 / sc.T := by field_simp

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3054
