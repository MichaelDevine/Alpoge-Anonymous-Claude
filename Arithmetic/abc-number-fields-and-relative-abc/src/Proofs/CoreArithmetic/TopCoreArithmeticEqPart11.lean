import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

open scoped NNReal BigOperators
namespace Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.Top
open Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs48 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_2024 : IsCoreArithmeticEqPred2570 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP h_le_hyp_15198
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem core_arithmetic_le_lem_3464 : IsCoreArithmeticEqPred3018 := by
  intro _ _ _ h_step_hyp_56438 A d n S I Φ a a' μ hΦ ha ha' hμ h_le_hyp_4226 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have matrixDef_284 : 0 ≤ S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have matrix_linear_mem_lem_1702 : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have h_sqrt_le_hyp_54 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m polynomial_rings_eq_lem_7266 ly hD hρ h_eq_hyp_8532 _ _ _
    have hD0 := d.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
    simp only [pow_zero, one_mul] at hρ h_eq_hyp_8532
    have low : S.AbelianHeightsNs112 y := ⟨polynomial_rings_eq_lem_7266, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254
    have h2 : 0 ≤ a' * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m polynomial_rings_eq_lem_7266 ly hD hρ h_eq_hyp_8532 hsym he hm
    have hD0 := d.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
    have h_le_hyp_13792 : ρ ≤ S.CombinatoricsGraphNs470 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_hyp_5268 : 2 ^ j * (2 * ρ) ≤ S.CombinatoricsGraphNs470 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h_eq_hyp_8532
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.coreArithmeticDef_1400 := mul_nonneg (Nat.cast_nonneg j) h_le_hyp_4226
    have h_eq_hyp_594 : D + 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ S.AbelianHeightsNs490 := by nlinarith
    have low : S.AbelianHeightsNs112 y := ⟨polynomial_rings_eq_lem_7266, ly.mono h_le_hyp_13792, by linarith⟩
    have exp_eventually_lem_18 : m + 2 * S.coreArithmeticDef_1400 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, h_step_hyp_37800⟩ := h_step_hyp_56438 S I y e m low hsym he exp_eventually_lem_18
    have fg : A.ConvexMeasureReductionNs2 (g • y) := polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g
    have matrixLinearDef_900 : ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) S.CombinatoricsGraphNs470 := CoreArithmeticNs1618.convex_measure_le_lem_210 (ly.mono h_le_hyp_13792) g
    have h_step_hyp_7124 : ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) ρ := CoreArithmeticNs1618.convex_measure_le_lem_210 ly g
    have Dg : d.D (g • y) = d.D y := d.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    have h_step_hyp_9668 : S.AbelianHeightsNs112 (g • y) := ⟨fg, matrixLinearDef_900, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low h_step_hyp_9668
    have hi := hΦ.inv g y hoff low
    have abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 (y ⊞₂ g • y) := polynomial_rings_eq_lem_7266.box fg
    have mvpolyPolyDef_976 : ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box h_step_hyp_7124
    have prod_prop_lem := CoreArithmeticNs1618.convex_measure_le_lem_4284 d c0 S.hA.box S.one_le polynomial_rings_eq_lem_7266 fg (ly.mono h_le_hyp_13792) matrixLinearDef_900
    have CombinatoricsGraphNs140 : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 := by linarith
    have h_step_hyp_61758 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) + 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) ≤
        S.AbelianHeightsNs490 := by linarith
    have matrix_linear_eq_zero_lem_1192 : 0 ≤ 2 * e + S.mvpoly_poly_eq_lem_4 := by linarith
    have prop_fld_1942 : m + S.coreArithmeticDef_1400 + 2 * (j : ℝ) * S.coreArithmeticDef_1400 < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) (2 * e + S.mvpoly_poly_eq_lem_4)
        (m + S.coreArithmeticDef_1400)
      abelianHeightsDef_16 mvpolyPolyDef_976 CombinatoricsGraphNs140 h_le_hyp_5268 h_step_hyp_61758 h_step_hyp_37800 matrix_linear_eq_zero_lem_1192 prop_fld_1942
    have polynomial_rings_eq_lem_774 : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have polynomial_rings_eq_lem_1442 : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have h_norm_le_hyp_118 : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha polynomial_rings_eq_lem_774
    have matrix_linear_exists_lem_1318 : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with h_step_hyp_60652
    set s := Real.sqrt 2 with hs
    set Y := norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 with h_step_hyp_54166
    set Z := norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 with h_step_hyp_32496
    have hY : 0 ≤ Y := convex_measure_eq_zero_lem_728 _
    have h_step_hyp_50432 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.mvpoly_poly_eq_lem_4 := by linarith
    have linear_recurrence_eq_lem_500 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.mvpoly_poly_eq_lem_4)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have linear_recurrence_eq_lem_320 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_step_hyp_50432
    have linear_recurrence_eq_lem_844 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_sqrt_le_hyp_54 hY) ha'
    have linear_recurrence_eq_lem_372 : t * (4 * e + S.mvpoly_poly_eq_lem_4) ≤ a * (4 * e + S.mvpoly_poly_eq_lem_4) := mul_le_mul_of_nonneg_right h_norm_le_hyp_118 hc
    have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.mvpoly_poly_eq_lem_4) := mul_nonneg (by linarith) (by linarith)
    have core_arithmetic_eq_lem_21820 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have core_arithmetic_eq_lem_17608 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.mvpoly_poly_eq_lem_4) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.Top
