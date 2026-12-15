import Mathlib
import Proofs.MatrixLinear.GLArtinGaloisNs2300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.GL.TensorLiouvilleNs40

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem tensor_liouville_eq_lem_242 (a b : ℂ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := by
  unfold complexAnalyticDef_42
  rw [mul_add, Complex.exp_add]

theorem exp_norm_eq_lem_52 : complexAnalyticDef_42 0 = 1 := by
  simp [complexAnalyticDef_42]

theorem exp_norm_eq_lem_42 (w : ℂ) : ‖complexAnalyticDef_42 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold complexAnalyticDef_42
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem tensor_liouville_eq_lem_498 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (polynomial_rings_lt_lem_158 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) polynomial_rings_lt_lem_158 := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt polynomial_rings_lt_lem_158
  exact h

theorem tensor_liouville_eq_lem_464 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (polynomial_rings_lt_lem_158 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => complexAnalyticDef_42 (L w.2.2)) polynomial_rings_lt_lem_158 := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) polynomial_rings_lt_lem_158
  exact (analyticAt_const.mul (tensor_liouville_eq_lem_498 L polynomial_rings_lt_lem_158)).cexp'

theorem tensor_liouville_eq_lem_44 {r p N : ℕ} (i : Fin r)
    (polynomial_rings_lt_lem_158 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) polynomial_rings_lt_lem_158 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt polynomial_rings_lt_lem_158
  exact h

theorem tensor_liouville_eq_lem_46 {r p N : ℕ} (i : Fin p)
    (polynomial_rings_lt_lem_158 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) polynomial_rings_lt_lem_158 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt polynomial_rings_lt_lem_158
  exact h

theorem tensor_liouville_le_of_abs_lem_6 (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def tensorLiouvilleDef_172 {ℓ : ℕ} (h_step_hyp_4124 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : ConvexMeasureNs1122 ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => complexAnalyticDef_42 (h_step_hyp_4124 m)
  κ := fun _ => κ'
  coprime_ne_zero_lem_8 := fun _ _ => Complex.exp_ne_zero _
  tendsto_eventually_lem_16 := tendsto_const_nhds

def tendstoDef_24 {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 PolynomialRingsNs2228 (𝓝 qs)) : ConvexMeasureNs1122 ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  coprime_ne_zero_lem_8 := fun _ _ => one_ne_zero
  tendsto_eventually_lem_16 := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem sum_eq_of_analytic_lem_2 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : MatrixLinearNs1090 T) (S : ArtinGaloisNs56 N ℓ) (hB : Base T S)
    (h_step_hyp_4124 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : ArtinGaloisNs2186 S (fun m x => MatrixLinearNs1324 T m < (h_step_hyp_4124 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => φ (complexAnalyticDef_42 (h_step_hyp_4124 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨tensorLiouvilleDef_172 h_step_hyp_4124 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * complexAnalyticDef_42 (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, h_step_hyp_15360⟩ := hB
    have diff_on_diff_exists_lem_8 : Tendsto (fun m => Real.log (T m)) PolynomialRingsNs2228 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_step_hyp_15360, hI,
      diff_on_diff_exists_lem_8.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m val_fld_3706 hIm h_log_supp_eq_hyp
    intro x hx
    have val_fld_5822 : 1 ≤ T m := hT.2 m
    have h_lt_hyp_1728 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_lt_hyp_1728.le _)]
    intro j
    simp only [ConvexMeasureNs1122.nu_2, tensorLiouvilleDef_172]
    rw [← tensor_liouville_eq_lem_242, exp_norm_eq_lem_42, Real.rpow_def_of_pos h_lt_hyp_1728, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (val_fld_3706 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by linarith))
    have h_le_hyp_12380 : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_eq_hyp_9140 := hIm x hx
    rw [Complex.add_im, Complex.add_im] at h_eq_hyp_9140
    unfold MatrixLinearNs1324 at h_eq_hyp_9140
    exact tensor_liouville_le_of_abs_lem_6 _ _ _ _ _ _ (norm_nonneg _) h_le_hyp_12380 h_log_supp_eq_hyp h_eq_hyp_9140
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * complexAnalyticDef_42 (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((tensor_liouville_eq_lem_46 0 0).mul (tensor_liouville_eq_lem_464 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [ConvexMeasureNs1122.arg, ConvexMeasureNs1122.nu_2, tensorLiouvilleDef_172, one_mul]
      rw [tensor_liouville_eq_lem_242, tensor_liouville_eq_lem_242]
      ring_nf

theorem sum_eq_of_analytic_norm_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : MatrixLinearNs1090 T) (S : ArtinGaloisNs56 N ℓ)
    (h_step_hyp_4124 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in PolynomialRingsNs2228, ‖complexAnalyticDef_42 (h_step_hyp_4124 m)‖ ≤ 1 / 2) :
    IsCoreArithmeticExistsPred364 T S (fun m x => φ (complexAnalyticDef_42 (h_step_hyp_4124 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in PolynomialRingsNs2228, complexAnalyticDef_42 (h_step_hyp_4124 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => complexAnalyticDef_42 (h_step_hyp_4124 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr matrix_linear_eq_of_mvpoly_poly_lem_12))
  have ht : Tendsto (fun m => complexAnalyticDef_42 (h_step_hyp_4124 m)) PolynomialRingsNs2228 (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have h_mem_hyp_1042 : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨tendstoDef_24 (fun m => complexAnalyticDef_42 (h_step_hyp_4124 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * complexAnalyticDef_42 (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h_lt_hyp_1728 : 0 < T m := by linarith [hT.2 m]
    show ‖(tendstoDef_24 (fun m => complexAnalyticDef_42 (h_step_hyp_4124 m)) qs ht).nu_2 m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_lt_hyp_1728.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * complexAnalyticDef_42 (L w.2.2)) 0 = qs := by simp [exp_norm_eq_lem_52]
      exact AnalyticAt.comp_of_eq (hφ qs h_mem_hyp_1042)
        ((analyticAt_const.add (tensor_liouville_eq_lem_44 0 0)).mul (tensor_liouville_eq_lem_464 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [ConvexMeasureNs1122.arg, tendstoDef_24, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [tensor_liouville_eq_lem_242]

end

end TensorLiouvilleNs66.GL.TensorLiouvilleNs40

namespace TensorLiouvilleNs66.GL

open TensorLiouvilleNs66.F

theorem abs_eq_lem_150 : TensorLiouvilleNs66.GL.IsAnalyticNormSumEventuallyPred := by
  intro N ℓ T hT S hB h_step_hyp_4124 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact TensorLiouvilleNs40.sum_eq_of_analytic_norm_lem T hT S h_step_hyp_4124 L φ hφ hq
  · exact TensorLiouvilleNs40.sum_eq_of_analytic_lem_2 T hT S hB h_step_hyp_4124 L κ' φ hφ hI

end TensorLiouvilleNs66.GL
