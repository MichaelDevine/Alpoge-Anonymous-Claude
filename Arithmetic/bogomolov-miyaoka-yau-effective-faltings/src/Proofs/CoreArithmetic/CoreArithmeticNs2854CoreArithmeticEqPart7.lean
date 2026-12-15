import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspacePoints

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs3908

private theorem core_arithmetic_eq_lem_3290 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) :
    u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_674 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (y : A.M.F) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ 2 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have hg : dist (g • y).matrix_linear_eq_lem_3254 0 = dist y.matrix_linear_eq_lem_3254 0 := by
    change dist (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 0 = _
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]
    change dist (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))) 0 = _
    calc _ = dist (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g 0) := by
          rw [A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490]
      _ = _ := (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq _ _
  have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254 0 0
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hb
  unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
  rw [← core_arithmetic_eq_lem_3290]
  linarith

private theorem core_arithmetic_eq_lem_23510 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end CoreArithmeticNs3908

open CoreArithmeticNs3908 in
theorem core_arithmetic_le_lem_5616 : IsCoreArithmeticEqPred1638 := by
  intro hT h_step_hyp_56438 A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have matrix_linear_eq_lem_4014 : 0 ≤ S.coreArithmeticDef_2634 := by unfold CoreArithmeticNs106.coreArithmeticDef_2634; positivity
  have polynomial_rings_mem_of_separable_val_lem : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.AbelianHeightsNs112 y := ⟨polynomial_rings_eq_lem_7266, ly.mono hρ, by linarith⟩
    have matrix_linear_mem_of_ideal_lem_42 := (h_step_hyp_56438 S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.mvpoly_poly_eq_lem_4 := by linarith
    have hle := hΦ.le y _ low hε fun l => matrix_linear_mem_of_ideal_lem_42 (h l) (keep l)
    have linear_recurrence_eq_lem_486 : a₁ * (2 * δ + 2 * e + S.mvpoly_poly_eq_lem_4) ≤ a₁ * (2 * δ + 2 * (e + S.mvpoly_poly_eq_lem_4)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
    have CoreArithmeticNs646 : 0 ≤ A.D y := A.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
    have h_le_hyp_13792 : ρ ≤ S.CombinatoricsGraphNs470 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_hyp_5268 : 2 ^ j * (2 * ρ) ≤ S.CombinatoricsGraphNs470 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have val_fld_5152 : 2 ^ j * ((2 * D + S.coreArithmeticDef_2634) + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.coreArithmeticDef_2634) + S.coreArithmeticDef_2634) = 2 ^ (j + 1) * (D + S.coreArithmeticDef_2634) := by ring
      rw [e2]; exact hD
    have h_eq_hyp_8532 : D + S.coreArithmeticDef_2634 ≤ S.AbelianHeightsNs490 := by nlinarith
    have low : S.AbelianHeightsNs112 y := ⟨polynomial_rings_eq_lem_7266, ly.mono h_le_hyp_13792, by linarith⟩
    obtain ⟨⟨g, hoff, h_step_hyp_37800⟩, -⟩ := h_step_hyp_56438 S I₀ I y δ e m hI low hsym
    have fg : A.ConvexMeasureReductionNs2 (g • y) := polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g
    have matrixLinearDef_900 : ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) ρ := Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 ly g
    have Dg : A.D (g • y) = A.D y := A.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    have h_step_hyp_9668 : S.AbelianHeightsNs112 (g • y) := ⟨fg, matrixLinearDef_900.mono h_le_hyp_13792, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low h_step_hyp_9668
    have hb := hΦ.box y (g • y) low h_step_hyp_9668
    have hi := hΦ.inv g y hoff low
    have mvpolyPolyDef_976 : ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box matrixLinearDef_900
    have CombinatoricsGraphNs140 : A.D (y ⊞₂ g • y) ≤ 2 * D + S.coreArithmeticDef_2634 := by linarith
    have matrix_linear_eq_zero_lem_1192 : 0 ≤ 2 * e + S.mvpoly_poly_eq_lem_4 := by linarith
    have prop_fld_1140 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.coreArithmeticDef_1400 + ((j : ℝ) + 1) * S.coreArithmeticDef_1400 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.coreArithmeticDef_2634) (√2 * δ) (2 * e + S.mvpoly_poly_eq_lem_4) (m + S.coreArithmeticDef_1400)
      ⟨polynomial_rings_eq_lem_7266.box fg, mvpolyPolyDef_976, CombinatoricsGraphNs140⟩ h_le_hyp_5268 val_fld_5152 h_step_hyp_37800 prop_fld_1140 matrix_linear_eq_zero_lem_1192 hm'
    rw [core_arithmetic_eq_lem_23510] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254
    have hY : 0 ≤ Y := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have linear_recurrence_eq_lem_486 : (a₀ + j * a') * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_674 g y) hc
    have linear_recurrence_eq_lem_500 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
