module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open MeasureTheory Metric Polynomial

private lemma eq_of_weierstrass_complex_lem_4 (W : WeierstrassCurve ℂ) (u : ℂ) :
    aux_sym_6085 W (u - W.b₂ / 12) = 4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216 := by
  simp only [aux_sym_6085, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma complex_ne_zero_of_weierstrass_lem (W : WeierstrassCurve ℂ) : ∀ᵐ x : ℂ, aux_sym_6085 W x ≠ 0 := by
  set p : ℂ[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with h_step_493
  have hp : p ≠ 0 := by
    intro h
    have h3 := congrArg (fun q : ℂ[X] ↦ q.coeff 3) h
    simp [h_step_493] at h3
  have aux_sym_6647 : {x : ℂ | aux_sym_6085 W x = 0} = {x | IsRoot p x} := by
    ext x
    simp [h_step_493, aux_sym_6085]
  have h_step_30039 : volume {x : ℂ | aux_sym_6085 W x = 0} = 0 := by
    rw [aux_sym_6647]
    exact (finite_setOfPred_isRoot hp).measure_zero _
  rw [ae_iff]
  simpa using h_step_30039

private lemma norm_le_of_weierstrass_complex_lem_4 (W : WeierstrassCurve ℂ) {R : ℝ} (hR : 0 < R)
    (hc₄ : ‖W.c₄‖ ≤ R ^ 2) (h_step_48336 : ‖W.c₆‖ ≤ R ^ 3) {x : ℂ} (hx : x ∈ ball (-(W.b₂ / 12)) R) :
    ‖aux_sym_6085 W x‖ ≤ 5 * R ^ 3 := by
  set u := x + W.b₂ / 12 with h_step_24134
  have hu : ‖u‖ ≤ R := by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx
    exact hx.le
  have hxu : x = u - W.b₂ / 12 := by rw [h_step_24134]; ring
  rw [hxu, eq_of_weierstrass_complex_lem_4]
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hu3 : ‖u‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have h_step_1209 : ‖W.c₄‖ * ‖u‖ ≤ R ^ 2 * R := mul_le_mul hc₄ hu hu0 (by positivity)
  calc ‖4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216‖
      ≤ ‖4 * u ^ 3‖ + ‖W.c₄ / 12 * u‖ + ‖W.c₆ / 216‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = 4 * ‖u‖ ^ 3 + ‖W.c₄‖ * ‖u‖ / 12 + ‖W.c₆‖ / 216 := by
        simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
        ring
    _ ≤ 5 * R ^ 3 := by nlinarith [pow_pos hR 3]

theorem aux_lem_28754 : auxDef_12820 := by
  intro hint W hΔ
  have hS : 0 < auxDef_564 W := by
    by_contra hlt
    have hle := not_lt.1 hlt
    have h₄ : ‖W.c₄‖ ^ 3 = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) (by positivity)
    have h₆ : ‖W.c₆‖ ^ 2 = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) (by positivity)
    have hc₄ : W.c₄ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₄)
    have h_step_48336 : W.c₆ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₆)
    apply hΔ
    have h := W.c_relation
    rw [hc₄, h_step_48336] at h
    linear_combination h / 1728
  set R := auxDef_564 W ^ (1 / 6 : ℝ) with h_step_42806
  have hR : 0 < R := Real.rpow_pos_of_pos hS _
  have h_step_33364 : R ^ 6 = auxDef_564 W := by
    rw [h_step_42806, ← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  have hc₄ : ‖W.c₄‖ ≤ R ^ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, h_step_33364]
    exact le_max_left _ _
  have h_step_48336 : ‖W.c₆‖ ≤ R ^ 3 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, h_step_33364]
    exact le_max_right _ _
  have hinv : auxDef_564 W ^ (-(1 / 6 : ℝ)) = R⁻¹ := Real.rpow_neg hS.le _
  have hf : Integrable fun x : ℂ ↦ ‖aux_sym_6085 W x‖⁻¹ := hint W hΔ
  have hdisc : ∫ _ in ball (-(W.b₂ / 12)) R, (5 * R ^ 3)⁻¹ ≤
      ∫ x in ball (-(W.b₂ / 12)) R, ‖aux_sym_6085 W x‖⁻¹ := by
    refine setIntegral_mono_on_ae (integrableOn_const measure_ball_lt_top.ne) hf.integrableOn
      measurableSet_ball ?_
    filter_upwards [complex_ne_zero_of_weierstrass_lem W] with x hx hxb
    exact inv_anti₀ (norm_pos_iff.2 hx) (norm_le_of_weierstrass_complex_lem_4 W hR hc₄ h_step_48336 hxb)
  have h_step_11647 : ∫ x in ball (-(W.b₂ / 12)) R, ‖aux_sym_6085 W x‖⁻¹ ≤ ∫ x, ‖aux_sym_6085 W x‖⁻¹ :=
    setIntegral_le_integral hf (ae_of_all _ fun x ↦ inv_nonneg.2 (norm_nonneg _))
  rw [setIntegral_const, measureReal_def, Complex.volume_ball, smul_eq_mul] at hdisc
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi] at hdisc
  have aux_sym_1515 : R ^ 2 * Real.pi * (5 * R ^ 3)⁻¹ = Real.pi / 5 * R⁻¹ := by
    field_simp
  rw [aux_sym_1515] at hdisc
  rw [hinv, curveArea_2]
  have h_step_1966 : 0 < R⁻¹ := inv_pos.2 hR
  nlinarith [Real.pi_gt_three]

end AuxNs3019
