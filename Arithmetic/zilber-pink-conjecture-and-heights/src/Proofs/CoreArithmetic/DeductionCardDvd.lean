import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ComplexAnalytic.DeductionAnalyticOrderNe
import Proofs.CoreArithmetic.DeductionAnalyticOrderNorm
import Proofs.CoreArithmetic.DeductionNormEqSum
import Proofs.CoreArithmetic.DeductionAnalyticOrderSum

namespace Deduction
namespace Core
namespace CoreArithmeticNs140

open Complex Filter Topology Metric

private lemma card_dvd_lem (F : ℂ → ℂ) (hF : Continuous F) (a : ℂ) (ha : F a ≠ 0) :
    ∃ ε > 0, ∀ ρ : ℂ, F ρ = 0 → ε ≤ ‖a - ρ‖ := by
  have hU : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  by_contra h
  have h' := not_le.mp h
  have hm : ρ ∈ ball a ε := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact h'
  exact hball hm hρ

private lemma analytic_order_norm_eq_zero_of_diff_lem_2 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F)
    (s₀ : ℂ) (hs₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := analytic_order_norm_eq_zero_of_diff_lem_4 F hF hG s₀ hs₀
  refine norm_eq_of_sum_lem_4 (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map (Function.Embedding.subtype _)) (by
    intro ρ hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hρ
    exact ⟨x.2, hT x hx⟩)
  rwa [Finset.sum_map] at h

private lemma norm_le_lem_194 (w ρ s₀ : ℂ) (δ δ₀ M : ℝ) (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hw : ‖w‖ ≤ M) (h1 : δ ≤ ‖w - ρ‖) (h2 : δ₀ ≤ ‖s₀ - ρ‖) :
    ‖1 / (w - ρ) - 1 / (s₀ - ρ)‖ ≤
      (M + ‖s₀‖) * ((1 + M) / δ + 1) * ((1 + ‖s₀‖) / δ₀ + 1) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have ha : 0 < ‖w - ρ‖ := hδ.trans_le h1
  have hb : 0 < ‖s₀ - ρ‖ := hδ₀.trans_le h2
  have hne1 : w - ρ ≠ 0 := norm_pos_iff.mp ha
  have hne2 : s₀ - ρ ≠ 0 := norm_pos_iff.mp hb
  have heq : 1 / (w - ρ) - 1 / (s₀ - ρ) = (s₀ - w) / ((w - ρ) * (s₀ - ρ)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have h_lt_hyp_894 := norm_nonneg ρ
  have hs0 := norm_nonneg s₀
  have h_le_hyp_10326 : ‖ρ‖ ≤ ‖w‖ + ‖w - ρ‖ := by
    have h := norm_sub_le w (w - ρ); rwa [sub_sub_cancel] at h
  have h_le_hyp_5268 : ‖ρ‖ ≤ ‖s₀‖ + ‖s₀ - ρ‖ := by
    have h := norm_sub_le s₀ (s₀ - ρ); rwa [sub_sub_cancel] at h
  obtain ⟨A, combinatoricsGraphDef_90⟩ : ∃ A : ℝ, A = (1 + M) / δ + 1 := ⟨_, rfl⟩
  obtain ⟨B, h_step_hyp_16512⟩ : ∃ B : ℝ, B = (1 + ‖s₀‖) / δ₀ + 1 := ⟨_, rfl⟩
  rw [← combinatoricsGraphDef_90, ← h_step_hyp_16512]
  have h_ne_zero_hyp_1368 : 0 < A := by rw [combinatoricsGraphDef_90]; positivity
  have hB0 : 0 < B := by rw [h_step_hyp_16512]; positivity
  have hA : 1 + ‖ρ‖ ≤ A * ‖w - ρ‖ := by
    have h : 1 + M ≤ (1 + M) / δ * ‖w - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
    have he : A * ‖w - ρ‖ = (1 + M) / δ * ‖w - ρ‖ + ‖w - ρ‖ := by rw [combinatoricsGraphDef_90]; ring
    linarith
  have hB : 1 + ‖ρ‖ ≤ B * ‖s₀ - ρ‖ := by
    have h : 1 + ‖s₀‖ ≤ (1 + ‖s₀‖) / δ₀ * ‖s₀ - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀]; nlinarith
    have he : B * ‖s₀ - ρ‖ = (1 + ‖s₀‖) / δ₀ * ‖s₀ - ρ‖ + ‖s₀ - ρ‖ := by rw [h_step_hyp_16512]; ring
    linarith
  have h_step_hyp_14074 : ‖s₀ - w‖ ≤ M + ‖s₀‖ := by have h := norm_sub_le s₀ w; linarith
  have hr1 : (1 : ℝ) ≤ 1 + ‖ρ‖ := by linarith
  have norm_le_lem_480 : (1 + ‖ρ‖) ^ 2 ≤ A * B * (‖w - ρ‖ * ‖s₀ - ρ‖) := by
    have h := mul_le_mul hA hB (by linarith) (by positivity)
    nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : ((1 + ‖ρ‖) ^ 2)⁻¹ ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hr1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
    rwa [Real.rpow_neg (by linarith), Real.rpow_two] at h
  calc ‖s₀ - w‖ / (‖w - ρ‖ * ‖s₀ - ρ‖) ≤ (M + ‖s₀‖) / (‖w - ρ‖ * ‖s₀ - ρ‖) := by gcongr
    _ ≤ (M + ‖s₀‖) * (A * B * ((1 + ‖ρ‖) ^ 2)⁻¹) := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        nlinarith
    _ = ((M + ‖s₀‖) * A * B) * ((1 + ‖ρ‖) ^ 2)⁻¹ := by ring
    _ ≤ ((M + ‖s₀‖) * A * B) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (by positivity)

private lemma has_deriv_prop_lem_14 (n ρ c w : ℂ) (hw : w - ρ ≠ 0) :
    HasDerivAt (fun v : ℂ => n * (1 / (v - ρ) - c)) (-(n / (w - ρ) ^ 2)) w := by
  have h1 : HasDerivAt (fun v : ℂ => (v - ρ)⁻¹) (-1 / (w - ρ) ^ 2) w :=
    ((hasDerivAt_id' w).sub_const ρ).inv hw
  have h2 := (h1.sub_const c).const_mul n
  convert h2 using 1
  · funext v; simp only [one_div]
  · ring

private lemma artin_galois_prop_of_galois_matrix_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F) (s₀ : ℂ)
    (hs₀ : F s₀ ≠ 0) (z₁ : ℂ) (hz₁ : F z₁ ≠ 0) :
    ∃ δ > 0, (∀ w ∈ ball z₁ δ, ∀ ρ : ℂ, F ρ = 0 → δ ≤ ‖w - ρ‖) ∧
      ∃ u : {ρ : ℂ // F ρ = 0} → ℝ, Summable u ∧
        ∀ (ρ : {ρ : ℂ // F ρ = 0}) (w : ℂ), w ∈ ball z₁ δ →
          ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))‖ ≤ u ρ := by
  obtain ⟨ε, hε, hsep⟩ := card_dvd_lem F hF.continuous z₁ hz₁
  obtain ⟨ε₀, hε₀, h_eq_hyp_8016⟩ := card_dvd_lem F hF.continuous s₀ hs₀
  have hdist : ∀ w ∈ ball z₁ (ε / 2), ∀ ρ : ℂ, F ρ = 0 → ε / 2 ≤ ‖w - ρ‖ := by
    intro w hw ρ hρ
    have h1 := hsep ρ hρ
    have h2 : ‖z₁ - w‖ < ε / 2 := by
      rw [mem_ball, dist_eq_norm] at hw; rwa [norm_sub_rev]
    have h3 : ‖z₁ - ρ‖ ≤ ‖z₁ - w‖ + ‖w - ρ‖ := norm_sub_le_norm_sub_add_norm_sub z₁ w ρ
    linarith
  refine ⟨ε / 2, by positivity, hdist, ?_⟩
  obtain ⟨M, h_log_hyp_324⟩ : ∃ M : ℝ, M = ‖z₁‖ + ε / 2 := ⟨_, rfl⟩
  obtain ⟨C, h_eq_hyp_7304⟩ : ∃ C : ℝ,
      C = (M + ‖s₀‖) * ((1 + M) / (ε / 2) + 1) * ((1 + ‖s₀‖) / ε₀ + 1) := ⟨_, rfl⟩
  refine ⟨fun ρ => C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))),
    (analytic_order_norm_eq_zero_of_diff_lem_2 F hF hG s₀ hs₀).mul_left C, ?_⟩
  intro ρ w hw
  have h_mem_hyp_3364 : ‖w‖ ≤ M := by
    have h1 := norm_sub_norm_le w z₁
    have h2 : ‖w - z₁‖ < ε / 2 := by rw [mem_ball, dist_eq_norm] at hw; exact hw
    rw [h_log_hyp_324]; linarith
  have hb := norm_le_lem_194 w ρ s₀ (ε / 2) ε₀ M (by positivity) hε₀ h_mem_hyp_3364
    (hdist w hw ρ ρ.2) (h_eq_hyp_8016 ρ ρ.2)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖1 / (w - ρ) - 1 / (s₀ - ρ)‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ((M + ‖s₀‖) * ((1 + M) / (ε / 2) + 1) *
          ((1 + ‖s₀‖) / ε₀ + 1) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
        rw [h_eq_hyp_7304]; ring

theorem core_arithmetic_eq_of_diff_lem_4 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = analyticOrderSumDef F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  have hUo : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  have hUc : IsPreconnected {z : ℂ | F z ≠ 0} := by
    have h := (abs_eq_zero_of_diff_on_diff_lem_4 F hF s hs).isPathConnected_compl_of_one_lt_rank (by simp)
    have he : {ρ : ℂ | F ρ = 0}ᶜ = {z : ℂ | F z ≠ 0} := by ext z; simp
    rw [he] at h
    exact h.isConnected.isPreconnected
  have key : ∀ z₁ ∈ {z : ℂ | F z ≠ 0},
      DifferentiableAt ℂ (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁ ∧
      deriv (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁ = 0 := by
    intro z₁ hz₁
    obtain ⟨δ, hδ, hdist, u, hu, hle⟩ := artin_galois_prop_of_galois_matrix_lem F hF hG s₀ hs₀ z₁ hz₁
    have coeff_ne_zero_of_val_lem : ∀ (ρ : {ρ : ℂ // F ρ = 0}) (w : ℂ), w ∈ ball z₁ δ → w - (ρ : ℂ) ≠ 0 := by
      intro ρ w hw h
      have h1 := hdist w hw ρ ρ.2
      rw [h, norm_zero] at h1
      linarith
    have hdiff : ∀ ρ : {ρ : ℂ // F ρ = 0}, DifferentiableOn ℂ
        (fun w => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ)))
        (ball z₁ δ) := fun ρ w hw =>
      (has_deriv_prop_lem_14 _ _ _ w (coeff_ne_zero_of_val_lem ρ w hw)).differentiableAt.differentiableWithinAt
    have hz : z₁ ∈ ball z₁ δ := mem_ball_self hδ
    have hT := differentiableOn_tsum_of_summable_norm hu hdiff isOpen_ball hle
    have h_step_hyp_26526 := hasSum_deriv_of_summable_norm hu hdiff isOpen_ball hle hz
    have h_step_hyp_35408 := hT.differentiableAt (isOpen_ball.mem_nhds hz)
    have h_le_hyp_5712 : DifferentiableAt ℂ (logDeriv F) z₁ := by
      have hA := (hF.analyticAt z₁).deriv
      exact hA.differentiableAt.div (hF z₁) hz₁
    refine ⟨h_le_hyp_5712.sub h_step_hyp_35408, ?_⟩
    rw [deriv_fun_sub h_le_hyp_5712 h_step_hyp_35408]
    have h1 : (fun ρ : {ρ : ℂ // F ρ = 0} => deriv
        (fun w => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁) =
        fun ρ : {ρ : ℂ // F ρ = 0} =>
          -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (z₁ - ρ) ^ 2) := by
      funext ρ
      exact (has_deriv_prop_lem_14 _ _ _ z₁ (coeff_ne_zero_of_val_lem ρ z₁ hz)).deriv
    rw [h1] at h_step_hyp_26526
    rw [h_step_hyp_26526.unique (analytic_order_has_sum_eq_zero_of_diff_lem F hF hG z₁ hz₁), sub_self]
  have h_le_hyp_3500 : DifferentiableOn ℂ (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) {z : ℂ | F z ≠ 0} :=
    fun z hz => (key z hz).1.differentiableWithinAt
  have diff_deriv_eq_lem_12 : Set.EqOn (deriv (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ)))) 0
      {z : ℂ | F z ≠ 0} :=
    fun z hz => (key z hz).2
  have hΦ := hUo.is_const_of_deriv_eq_zero hUc h_le_hyp_3500 diff_deriv_eq_lem_12 hs hs₀
  simp only [sub_self, mul_zero, tsum_zero, sub_zero] at hΦ
  simp only [analyticOrderSumDef]
  linear_combination hΦ

end CoreArithmeticNs140
end Core
end Deduction
