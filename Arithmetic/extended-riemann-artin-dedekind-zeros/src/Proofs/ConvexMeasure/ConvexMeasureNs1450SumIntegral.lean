module

public import Proofs.ConvexMeasure.ConvexMeasureNs1450ConvexMeasureDiff
public import Proofs.ConvexMeasure.ConvexMeasureNs1450AbsLe1922

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs1450

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem sum_prop_of_integral_lem (D : ConvexMeasureNs50 sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) :
    ∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) =
      ∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
  classical
  obtain ⟨f, hfd⟩ : ∃ f : ℂ → ℂ, ∀ s, f s = ∑ σ : G, sumDef_638 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s := ⟨_, fun _ => rfl⟩
  have hδ2 : 1 / 2 + δ ≤ 2 := by linarith
  have h_eq_hyp_5348 : ∀ τ, Differentiable ℂ (integralDef_12 T (F τ)) := by
    intro τ
    refine diff_prop_of_measurable_abs_lem hT.le (hF τ).1
      (M := |F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal) fun u hu => ?_
    have h := (hF τ).2.1.dist_le hu (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hpd : ∀ σ, Differentiable ℂ (sumDef_638 T F σ) := by
    intro σ
    unfold sumDef_638
    have := h_eq_hyp_5348
    fun_prop
  have hf : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ f z := by
    intro z h_step_hyp_21172 _
    have h_diff_hyp_84 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
      intro k
      have coeff_ne_zero_of_val_lem : D.fn k z ≠ 0 := D.prop_fld_1352 k z (by linarith)
      exact (((D.poly_nat_deg_le_of_diff_norm_lem k).analyticAt z).deriv.differentiableAt).div ((D.poly_nat_deg_le_of_diff_norm_lem k) z) coeff_ne_zero_of_val_lem
    rw [show f = fun s => ∑ σ : G, sumDef_638 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s from funext hfd]
    fun_prop
  have hint : ∀ c : ℝ, 1 / 2 + δ ≤ c → c ≤ 2 → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc0 hc1
    have e : (fun t : ℝ => f (c + t * I)) = fun t : ℝ => ∑ σ : G, ∑ k, D.coef σ k *
        (sumDef_638 T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I)) := by
      funext t
      rw [hfd]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e2 : ((c : ℂ) + (t : ℂ) * I - (1 / 2 + (δ : ℂ))) = c - (1 / 2 + δ) + t * I := by ring
      rw [e2]
      ring
    rw [e]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun k _ =>
      (convex_measure_eq_of_integrable_lem_20 D hT hδ hδ1 hF σ k hc0 hc1).const_mul _
  choose C hC using fun τ => norm_abs_le_of_measurable_lem hT (hF τ).1 (hF τ).2.1 (-2) 2
  obtain ⟨CoreArithmeticNs2082, -, val_fld_4704⟩ := D.artin_galois_prop_of_galois_matrix_lem
  set CoreArithmeticNs782 : ℝ := ∑ τ : G, |C τ| with prop_fld_2190
  have h_le_hyp_8794 : 0 ≤ CoreArithmeticNs782 := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have h_eq_hyp_8508 : ∀ τ, C τ ≤ CoreArithmeticNs782 := fun τ =>
    (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (C τ)) (Finset.mem_univ τ))
  set A : ℝ := (Fintype.card G : ℝ) * CoreArithmeticNs782 ^ 2 with hA
  set B : ℝ := |CoreArithmeticNs2082| / δ with hB
  set CoreArithmeticNs966 : ℝ := ∑ σ : G, ∑ k, ‖D.coef σ k‖ with h_compact_hyp_6
  set K : ℝ := A * B * CoreArithmeticNs966 with hK
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x y : ℝ, 1 / 2 + δ ≤ x → x ≤ 2 → ‖f (x + y * I)‖ ≤ K / (|y| + 1) := by
    intro x y hx0 hx1
    have hu0 : 0 < |y| + 1 := by positivity
    have h_le_hyp_5712 : ∀ τ, ‖integralDef_12 T (F τ) ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ CoreArithmeticNs782 / (|y| + 1) := by
      intro τ
      have e : ((x : ℂ) + y * I - (1 / 2 + δ)) = ((x - (1 / 2 + δ) : ℝ) : ℂ) + y * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ y (by linarith) (by linarith)).trans ?_
      rw [add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (h_eq_hyp_8508 τ) hu0.le
    have h_ne_zero_hyp_1758 : ∀ τ, ‖integralDef_12 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖ ≤ CoreArithmeticNs782 / (|y| + 1) := by
      intro τ
      have e : -((x : ℂ) + y * I - (1 / 2 + δ)) = ((-(x - (1 / 2 + δ)) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ (-y) (by linarith) (by linarith)).trans ?_
      rw [abs_neg, add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (h_eq_hyp_8508 τ) hu0.le
    have h_step_hyp_18170 : ∀ σ, ‖sumDef_638 T F σ ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ A / (|y| + 1) ^ 2 := by
      intro σ
      unfold sumDef_638
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ : G, ‖integralDef_12 T (F (σ * τ)) ((x : ℂ) + y * I - (1 / 2 + δ)) *
              integralDef_12 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖
          ≤ ∑ τ : G, CoreArithmeticNs782 / (|y| + 1) * (CoreArithmeticNs782 / (|y| + 1)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (h_le_hyp_5712 _) (h_ne_zero_hyp_1758 _) (norm_nonneg _) (by positivity)
        _ = A / (|y| + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
            field_simp
    have core_arithmetic_eq_of_has_deriv_lem_2 : ((x : ℂ) + y * I).re = x := by simp
    have core_arithmetic_eq_of_has_deriv_lem : ((x : ℂ) + y * I).im = y := by simp
    have h_log_le_hyp_998 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have h_log_hyp_282 : Real.log (2 + |y|) ≤ |y| + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |y| by positivity)
      linarith
    have h_diff_hyp_84 : ∀ k, ‖logDeriv (D.fn k) ((x : ℂ) + y * I)‖ ≤ B * (|y| + 1) := by
      intro k
      have h := val_fld_4704 k δ ((x : ℂ) + y * I) hδ (by linarith) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; exact hx0)
        (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; linarith)
      rw [core_arithmetic_eq_of_has_deriv_lem] at h
      refine h.trans ?_
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self CoreArithmeticNs2082) h_log_le_hyp_998).trans
        (mul_le_mul_of_nonneg_left h_log_hyp_282 (abs_nonneg CoreArithmeticNs2082))
    have hB0 : 0 ≤ B := by positivity
    rw [hfd]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : G, ‖sumDef_638 T F σ ((x : ℂ) + y * I - (1 / 2 + δ)) *
            ∑ k, D.coef σ k * logDeriv (D.fn k) ((x : ℂ) + y * I)‖
        ≤ ∑ σ : G, A / (|y| + 1) ^ 2 * ((∑ k, ‖D.coef σ k‖) * (B * (|y| + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul]
          refine mul_le_mul (h_step_hyp_18170 σ) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h_diff_hyp_84 k) (norm_nonneg _)
      _ = K / (|y| + 1) := by
          rw [hK, h_compact_hyp_6, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          field_simp
  have hε : Tendsto (fun y : ℝ => K / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have key := convex_measure_prop_of_diff_integrable_lem (f := f) hδ2 hf (hint _ le_rfl hδ2) (hint 2 hδ2 le_rfl) hε supp_coeff_le_of_mvpoly_poly_lem_80
  have eL : ∀ t : ℝ, f ((2 : ℝ) + t * I) = ∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  have coreArithmeticDef_1016 : ∀ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) = ∑ σ : G, sumDef_638 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  calc _ = ∫ t : ℝ, f ((2 : ℝ) + t * I) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (eL t).symm)
    _ = ∫ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) := key.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => coreArithmeticDef_1016 t)

end ArtinDedekindLSeries.ConvexMeasureNs1450
