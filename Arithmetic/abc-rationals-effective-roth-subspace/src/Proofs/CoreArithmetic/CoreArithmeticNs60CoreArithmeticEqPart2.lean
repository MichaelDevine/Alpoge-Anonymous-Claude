import Proofs.CombinatoricsGraph.CoreArithmeticNs60CombinatoricsGraphMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs60
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_998 : IsCoreArithmeticLePred430 := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP h_le_hyp_15198
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem core_arithmetic_lt_lem_562 (hR : CoreArithmeticNs3958.IsCoreArithmeticEqPred1134) : IsCoreArithmeticLePred166 := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ h_le_hyp_4226 j
  have c0 : 0 ≤ S.schemesCurvesDef_788 := S.finrank_lt_lem_104.nonneg
  have matrixDef_284 : 0 ≤ S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 := by positivity
  have matrix_linear_mem_lem_1702 : 0 ≤ S.coreArithmeticDef_2036 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h_sqrt_le_hyp_54 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m polynomial_rings_eq_lem_7266 ly hD hρ h_eq_hyp_8532 _ _ _
    simp only [pow_zero, one_mul] at hρ h_eq_hyp_8532
    have h1 := hΦ.le y ⟨polynomial_rings_eq_lem_7266, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg ha' (convex_measure_eq_zero_lem_728 _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m polynomial_rings_eq_lem_7266 ly hD hρ h_eq_hyp_8532 hsym he hm
    have hD0 := d.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
    have h_le_hyp_13792 : ρ ≤ S.core_arithmetic_le_lem_1038 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_hyp_5268 : 2 ^ j * (2 * ρ) ≤ S.core_arithmetic_le_lem_1038 := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at h_eq_hyp_8532
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.coreArithmeticDef_304 := mul_nonneg (Nat.cast_nonneg j) h_le_hyp_4226
    have h_eq_hyp_594 : D + 2 * S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ S.abelianHeightsDef_622 := by nlinarith
    have low : S.ArtinGaloisNs2078 y := ⟨polynomial_rings_eq_lem_7266, ly.mono h_le_hyp_13792, by linarith⟩
    obtain ⟨g, hoff, hnorm, h_step_hyp_37800⟩ := combinatorics_graph_eq_lem_4204 hR S I y e m low hsym he (by linarith)
    have fg : A.ConvexMeasureReductionNs2 (g • y) := polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g
    have matrixLinearDef_900 : ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) S.core_arithmetic_le_lem_1038 := CoreArithmeticNs1618.convex_measure_le_lem_210 (ly.mono h_le_hyp_13792) g
    have Dg : d.D (g • y) = d.D y := d.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    have h_step_hyp_9668 : S.ArtinGaloisNs2078 (g • y) := ⟨fg, matrixLinearDef_900, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low h_step_hyp_9668
    have hi := hΦ.inv g y hoff low
    have mvpolyPolyDef_976 : ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (CoreArithmeticNs1618.convex_measure_le_lem_210 ly g)
    have prod_prop_lem := CoreArithmeticNs1618.convex_measure_le_lem_4284 d c0 S.finrank_lt_lem_104.box S.prop_fld_876 polynomial_rings_eq_lem_7266 fg (ly.mono
        h_le_hyp_13792) matrixLinearDef_900
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2) (2 *
        e + S.coreArithmeticDef_2036)
      (m + S.coreArithmeticDef_304) (polynomial_rings_eq_lem_7266.box fg) mvpolyPolyDef_976 (by linarith) h_le_hyp_5268 (by linarith) h_step_hyp_37800 (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have h_norm_le_hyp_118 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have matrix_linear_exists_lem_1318 : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254
    set Z := norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254
    have hY : 0 ≤ Y := convex_measure_eq_zero_lem_728 _
    have h_step_hyp_50432 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.coreArithmeticDef_2036 := by linarith
    have linear_recurrence_eq_lem_500 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.coreArithmeticDef_2036)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have linear_recurrence_eq_lem_320 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_step_hyp_50432
    have linear_recurrence_eq_lem_844 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_sqrt_le_hyp_54 hY) ha'
    have linear_recurrence_eq_lem_372 : t * (4 * e + S.coreArithmeticDef_2036) ≤ a * (4 * e + S.coreArithmeticDef_2036) :=
        mul_le_mul_of_nonneg_right h_norm_le_hyp_118 hc
    have core_arithmetic_eq_lem_17608 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.coreArithmeticDef_2036) := by positivity
    nlinarith

end ExplicitBounds.CoreArithmeticNs60
