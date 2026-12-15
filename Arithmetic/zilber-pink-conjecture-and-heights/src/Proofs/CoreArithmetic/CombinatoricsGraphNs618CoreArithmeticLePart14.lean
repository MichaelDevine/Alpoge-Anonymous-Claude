module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem core_arithmetic_le_of_log_card_lem_4 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.ConvexMeasureNs1206 sc q a)
    {X X' : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X)) ≤ tensorLiouvilleDef_126 (J'.Y X') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) + 40 * sc.e * √sc.T := by
  have matrix_linear_mem_of_ideal_lem_42 : tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X)) = tensorLiouvilleDef_126 (J.Y X') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) :=
    Eqv.integral_eq_lem_164 (x := J.Y) (y := fun E : towerBound → ZMod q => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ E)) J.eqv
      (fun g E hE => convex_measure_eq_lem_5350 g (hE.1.comp f)) hX' hX
  have hpr : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X' ω ≠ core_arithmetic_iff_lem_206 X' ω) ≤ sc.τ / 2 := by
    have h0 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X' ω ≠ core_arithmetic_iff_lem_206 X' ω) = 0 := by simp [card_abs_prod_le_lem]
    rw [h0]; linarith [sc.core_arithmetic_lt_lem_244]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_118 w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := log_card_sum_le_lem_82 hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.log_le_fld_12
  have val_fld_2864 : 0 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) (J.Y X') - tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) (J'.Y X')| ≤
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) * dist (J.Y X') (J'.Y X') := abs_le_lem_896 _ _ _
  rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (J.Y X'), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul h_step_hyp_16176 hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [matrix_linear_mem_of_ideal_lem_42]
  nlinarith [mul_nonneg he hs]

end AnalyticZeroFree
