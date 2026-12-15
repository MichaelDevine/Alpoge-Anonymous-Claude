module

public import Proofs.ComplexAnalytic.ArtinDedekindLSeriesComplexAnalytic142
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
import Proofs.ConvexMeasure.ArtinDedekindLSeriesNormLe286
import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart4

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace ConvexMeasureNs1138

theorem convex_measure_eq_lem_7212 (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    IsLogPrimeSumLePred sh σ s pj = (IsLogPrimeSumLePred10 sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold IsLogPrimeSumLePred IsLogPrimeSumLePred10
  split_ifs with hp
  · congr
  · simp

theorem convex_measure_eq_lem_4546 (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem norm_eq_lem_364 (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖IsLogPrimeSumLePred sh σ (2 + t * I) pj‖ = ‖IsLogPrimeSumLePred sh σ 2 pj‖ := by
  rw [convex_measure_eq_lem_7212, convex_measure_eq_lem_7212, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : IsLogPrimeSumLePred10 sh σ pj = 0
    · simp [hc]
    · have coeff_ne_zero_of_val_lem : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold IsLogPrimeSumLePred10; exact if_neg coeff_ne_zero_of_val_lem) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem norm_eq_lem_248 (D : ConvexMeasureNs50 sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖IsLogPrimeSumLePred sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.core_arithmetic_eq_lem_24118 σ 2 (by norm_num)).summable

theorem convex_measure_eq_of_measurable_lem_122 (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => IsLogPrimeSumLePred sh σ (2 + t * I) pj := by
  simp only [convex_measure_eq_lem_7212]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem norm_le_lem_714 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖complexAnalyticDef_84 ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : (2 + t * I : ℂ).re = 2 := by simp
  have hle := norm_le_lem_286 hξ hh (s := 2 + t * I) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; norm_num)
  rw [core_arithmetic_eq_of_has_deriv_lem_2] at hle
  have matrix_linear_eq_lem_2406 : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have polynomial_rings_eq_lem_496 : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have h_lt_hyp_1894 : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖complexAnalyticDef_84 ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos h_lt_hyp_1894
    _ = _ := div_eq_mul_inv _ _

theorem convex_measure_eq_of_cont_lem_34 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => complexAnalyticDef_84 ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := diff_prop_lem_16 hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem convex_measure_eq_of_integrable_lem_26 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => complexAnalyticDef_84 ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (convex_measure_eq_of_cont_lem_34 hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => norm_le_lem_714 hξ hh t)

theorem convex_measure_eq_of_integral_lem_10 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I) =
      ((IsLogPrimeSumLePred10 sh σ pj * complexAnalyticDef_142 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I) =
        (IsLogPrimeSumLePred10 sh σ pj : ℂ) *
          (complexAnalyticDef_84 ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [convex_measure_eq_lem_7212, convex_measure_eq_lem_4546]
      ring
    have convexMeasureDef_126 := convex_measure_eq_of_integral_lem_16 hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at convexMeasureDef_126
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, convexMeasureDef_126]
    push_cast
    ring
  · have h0 : IsLogPrimeSumLePred10 sh σ pj = 0 := by unfold IsLogPrimeSumLePred10; exact if_neg hp
    have e : ∀ t : ℝ, IsLogPrimeSumLePred sh σ (2 + t * I) pj = 0 := fun t => by rw [convex_measure_eq_lem_7212, h0]; simp
    simp [e, h0]

end ConvexMeasureNs1138

theorem ConvexMeasureNs50.has_sum_integral_eq_lem (D : ConvexMeasureNs50 sh) (h_coeff_eq_hyp_48 : AnalyticZeroFree.ConvexMeasureNs2038 sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((IsLogPrimeSumLePred10 sh σ pj * complexAnalyticDef_142 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.cardSumDef_6 σ ξ h (2 + t * I)) := by
  have hW := ConvexMeasureNs1138.convex_measure_eq_of_integrable_lem_26 hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I)‖ =
        ‖IsLogPrimeSumLePred sh σ 2 pj‖ * ‖complexAnalyticDef_84 ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, ConvexMeasureNs1138.norm_eq_lem_364]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖IsLogPrimeSumLePred sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (ConvexMeasureNs1138.convex_measure_eq_of_measurable_lem_122 σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I)‖) =
          fun pj => ‖IsLogPrimeSumLePred sh σ 2 pj‖ * ∫ t : ℝ, ‖complexAnalyticDef_84 ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (ConvexMeasureNs1138.norm_eq_lem_248 D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have matrix_linear_exists_lem_288 : ∀ t : ℝ, ∑' pj : ℕ × ℕ, IsLogPrimeSumLePred sh σ (2 + t * I) pj * complexAnalyticDef_84 ξ h (2 + t * I) =
      D.cardSumDef_6 σ ξ h (2 + t * I) := by
    intro t
    have hs := D.core_arithmetic_eq_lem_24118 σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [ConvexMeasureNs50.cardSumDef_6, logDeriv_apply]
  simp_rw [matrix_linear_exists_lem_288] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (ConvexMeasureNs1138.convex_measure_eq_of_integral_lem_10 hξ hh σ pj).symm

end ArtinDedekindLSeries
