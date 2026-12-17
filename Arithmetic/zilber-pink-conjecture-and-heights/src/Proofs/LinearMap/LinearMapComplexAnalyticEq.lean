import Mathlib
import Proofs.Scheme.SchemeMvpolyMatrixDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.GL.LinearMapComplexNs

noncomputable section

open Filter Topology aux_sym_2662.F

theorem aux_eq_lem_4171 (a b : ℂ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := by
  unfold aux_sym_2758
  rw [mul_add, Complex.exp_add]

theorem aux_eq_lem_14222 : aux_sym_2758 0 = 1 := by
  simp [aux_sym_2758]

theorem norm_eq_lem_101 (w : ℂ) : ‖aux_sym_2758 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold aux_sym_2758
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem complex_analytic_of_linear_map_lem_5 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (aux_sym_6643 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) aux_sym_6643 := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt aux_sym_6643
  exact h

theorem complex_analytic_of_linear_map_lem_4 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (aux_sym_6643 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => aux_sym_2758 (L w.2.2)) aux_sym_6643 := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) aux_sym_6643
  exact (analyticAt_const.mul (complex_analytic_of_linear_map_lem_5 L aux_sym_6643)).cexp'

theorem complex_analytic_lem_6 {r p N : ℕ} (i : Fin r)
    (aux_sym_6643 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) aux_sym_6643 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt aux_sym_6643
  exact h

theorem complex_analytic_lem_7 {r p N : ℕ} (i : Fin p)
    (aux_sym_6643 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) aux_sym_6643 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt aux_sym_6643
  exact h

theorem aux_le_lem_7341 (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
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

def complexDef_608 {ℓ : ℕ} (h_step_3633 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : aux_sym_5591 ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => aux_sym_2758 (h_step_3633 m)
  κ := fun _ => κ'
  aux_sym_5045 := fun _ _ => Complex.exp_ne_zero _
  aux_sym_4491 := tendsto_const_nhds

def complexTendstoNhdsDef_9 {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 aux_sym_10496 (𝓝 qs)) : aux_sym_5591 ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  aux_sym_5045 := fun _ _ => one_ne_zero
  aux_sym_4491 := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem complex_sum_of_linear_map_lem_2 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : aux_sym_4230 T) (S : AuxNs274 N ℓ) (hB : Base T S)
    (h_step_3633 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : aux_sym_7508 S (fun m x => aux_sym_5128 T m < (h_step_3633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    complexDef_440 T S (fun m x => φ (aux_sym_2758 (h_step_3633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨complexDef_608 h_step_3633 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * aux_sym_2758 (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, h_step_13568⟩ := hB
    have aux_sym_5417 : Tendsto (fun m => Real.log (T m)) aux_sym_10496 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_step_13568, hI,
      aux_sym_5417.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m aux_sym_6184 hIm h_step_9496
    intro x hx
    have aux_sym_9572 : 1 ≤ T m := hT.2 m
    have h_step_41466 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_step_41466.le _)]
    intro j
    simp only [aux_sym_5591.aux_sym_344, complexDef_608]
    rw [← aux_eq_lem_4171, norm_eq_lem_101, Real.rpow_def_of_pos h_step_41466, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (aux_sym_6184 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by linarith))
    have h_step_44441 : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_step_52395 := hIm x hx
    rw [Complex.add_im, Complex.add_im] at h_step_52395
    unfold aux_sym_5128 at h_step_52395
    exact aux_le_lem_7341 _ _ _ _ _ _ (norm_nonneg _) h_step_44441 h_step_9496 h_step_52395
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * aux_sym_2758 (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((complex_analytic_lem_7 0 0).mul (complex_analytic_of_linear_map_lem_4 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [aux_sym_5591.arg, aux_sym_5591.aux_sym_344, complexDef_608, one_mul]
      rw [aux_eq_lem_4171, aux_eq_lem_4171]
      ring_nf

theorem complex_sum_of_linear_map_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : aux_sym_4230 T) (S : AuxNs274 N ℓ)
    (h_step_3633 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in aux_sym_10496, ‖aux_sym_2758 (h_step_3633 m)‖ ≤ 1 / 2) :
    complexDef_440 T S (fun m x => φ (aux_sym_2758 (h_step_3633 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have aux_sym_398 : ∀ᶠ m in aux_sym_10496, aux_sym_2758 (h_step_3633 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => aux_sym_2758 (h_step_3633 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr aux_sym_398))
  have ht : Tendsto (fun m => aux_sym_2758 (h_step_3633 m)) aux_sym_10496 (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have h_step_12916 : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨complexTendstoNhdsDef_9 (fun m => aux_sym_2758 (h_step_3633 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * aux_sym_2758 (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h_step_41466 : 0 < T m := by linarith [hT.2 m]
    show ‖(complexTendstoNhdsDef_9 (fun m => aux_sym_2758 (h_step_3633 m)) qs ht).aux_sym_344 m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_step_41466.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * aux_sym_2758 (L w.2.2)) 0 = qs := by simp [aux_eq_lem_14222]
      exact AnalyticAt.comp_of_eq (hφ qs h_step_12916)
        ((analyticAt_const.add (complex_analytic_lem_6 0 0)).mul (complex_analytic_of_linear_map_lem_4 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [aux_sym_5591.arg, complexTendstoNhdsDef_9, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [aux_eq_lem_4171]

end

end aux_sym_2662.GL.LinearMapComplexNs

namespace aux_sym_2662.GL

open aux_sym_2662.F

theorem aux_lem_3032 : aux_sym_2662.GL.linearMapComplexEventuallyDef := by
  intro N ℓ T hT S hB h_step_3633 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact LinearMapComplexNs.complex_sum_of_linear_map_lem T hT S h_step_3633 L φ hφ hq
  · exact LinearMapComplexNs.complex_sum_of_linear_map_lem_2 T hT S hB h_step_3633 L κ' φ hφ hI

end aux_sym_2662.GL
