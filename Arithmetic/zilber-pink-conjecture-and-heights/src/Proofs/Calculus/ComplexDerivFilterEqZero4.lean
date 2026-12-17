import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Calculus.ComplexDerivFilterNe

namespace AuxNs288
namespace Core
namespace AuxNs4514

open Complex Filter Topology Metric

private lemma complex_norm_eq_zero_of_deriv_lem_6 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s : ℂ)
    (hs : F s ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ ρ : ℂ, F ρ = 0 → 1 + ‖ρ‖ ≤ M * ‖s - ρ‖ := by
  have hopen : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen s hs
  refine ⟨(1 + ‖s‖) / ε + 1, by positivity, fun ρ hρ => ?_⟩
  have hd : ε ≤ ‖s - ρ‖ := by
    by_contra h
    push Not at h
    have hmem : ρ ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h
    exact hball hmem hρ
  have h_step_35581 : ‖ρ‖ ≤ ‖s‖ + ‖s - ρ‖ := by
    have h := norm_sub_norm_le ρ s
    rw [norm_sub_rev] at h
    linarith
  have h1 : 1 + ‖s‖ ≤ (1 + ‖s‖) / ε * ‖s - ρ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [add_mul, one_mul]
  linarith

private lemma complex_norm_eq_zero_of_deriv_lem_2 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s s₁ : ℂ) (hs : F s ≠ 0)
    (hs₁ : F s₁ ≠ 0) :
    ∃ K : ℝ, ∀ ρ : ℂ, F ρ = 0 →
      ‖1 / (s - ρ) - 1 / (s₁ - ρ)‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  obtain ⟨M, hM, hMb⟩ := complex_norm_eq_zero_of_deriv_lem_6 F hF s hs
  obtain ⟨M₁, hM₁, h_step_1012⟩ := complex_norm_eq_zero_of_deriv_lem_6 F hF s₁ hs₁
  refine ⟨‖s₁ - s‖ * M * M₁, fun ρ hρ => ?_⟩
  have aux_sym_8036 : s - ρ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hs (h ▸ hρ)
  have h_step_34968 : s₁ - ρ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hs₁ (h ▸ hρ)
  have heq : 1 / (s - ρ) - 1 / (s₁ - ρ) = (s₁ - s) / ((s - ρ) * (s₁ - ρ)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have hx1 : (1 : ℝ) ≤ 1 + ‖ρ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hxpos : (0 : ℝ) < 1 + ‖ρ‖ := by linarith
  have hA : 0 < ‖s - ρ‖ := norm_pos_iff.mpr aux_sym_8036
  have hB : 0 < ‖s₁ - ρ‖ := norm_pos_iff.mpr h_step_34968
  have h_step_22520 : ((1 + ‖ρ‖) ^ 2)⁻¹ ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    rw [Real.rpow_neg hxpos.le]
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (7 / 4 : ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two] at h
    exact inv_anti₀ (by positivity) h
  have hx2 : (1 + ‖ρ‖) ^ 2 ≤ M * M₁ * (‖s - ρ‖ * ‖s₁ - ρ‖) := by
    have h := mul_le_mul (hMb ρ hρ) (h_step_1012 ρ hρ) hxpos.le (by positivity)
    nlinarith [h]
  calc ‖s₁ - s‖ / (‖s - ρ‖ * ‖s₁ - ρ‖) ≤ ‖s₁ - s‖ * M * M₁ * ((1 + ‖ρ‖) ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h : 1 ≤ M * M₁ * (‖s - ρ‖ * ‖s₁ - ρ‖) * ((1 + ‖ρ‖) ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          linarith
        calc ‖s₁ - s‖ = ‖s₁ - s‖ * 1 := (mul_one _).symm
          _ ≤ ‖s₁ - s‖ * (M * M₁ * (‖s - ρ‖ * ‖s₁ - ρ‖) * ((1 + ‖ρ‖) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h_step_22520 (by positivity)

theorem complex_norm_ne_zero_of_deriv_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + complexSumDef_42 F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  have h2 : F 2 ≠ 0 := by
    intro h
    have h' := hz 2 h
    norm_num at h'
  have h_step_40890 : {t : ℝ | F (1 / 2 + t * I) = 0}.Countable := by
    have hc := AuxNs282.eq_zero_of_complex_deriv_lem_18 F hF 2 h2
    have hpre : {t : ℝ | F (1 / 2 + t * I) = 0} =
        (fun t : ℝ => (1 / 2 : ℂ) + t * I) ⁻¹' {ρ : ℂ | F ρ = 0} := rfl
    rw [hpre]
    refine hc.preimage ?_
    intro a b hab
    have h := congrArg Complex.im hab
    simpa using h
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, F (1 / 2 + t * I) ≠ 0 := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    exact Cardinal.not_countable_real (h_step_40890.mono fun t _ => aux_sym_8036 t)
  set s₁ : ℂ := 1 / 2 + t₀ * I with h_step_3920
  have h_step_7722 : s₁.re = 1 / 2 := by simp [s₁]
  refine ⟨(logDeriv F s₁).re, fun s hs => ?_⟩
  have hsub := eq_of_complex_deriv_lem_24 F hF hG s s₁ hs ht₀
  obtain ⟨K, hK⟩ := complex_norm_eq_zero_of_deriv_lem_2 F hF s s₁ hs ht₀
  have hsum : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (s - ρ) - 1 / (s₁ - ρ))) :=
    complex_eq_zero_of_deriv_norm_lem F hF hG 2 h2 (fun ρ => 1 / (s - ρ) - 1 / (s₁ - ρ)) K hK
  have aux_sym_5417 : logDeriv F s = logDeriv F s₁ + complex_sum_aux F (fun ρ => 1 / (s - ρ) - 1 / (s₁ - ρ)) := by
    rw [← hsub]; ring
  rw [aux_sym_5417, Complex.add_re]
  congr 1
  unfold complex_sum_aux complexSumDef_42
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun ρ => ?_
  have hρ : (ρ : ℂ).re = 1 / 2 := hz _ ρ.2
  rw [show ((analyticOrderNatAt F (ρ : ℂ) : ℕ) : ℂ) =
      (((analyticOrderNatAt F (ρ : ℂ) : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.sub_re, one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.sub_re,
    Complex.sub_re, h_step_7722, hρ, Complex.normSq_eq_norm_sq]
  simp

end AuxNs4514
end Core
end AuxNs288
