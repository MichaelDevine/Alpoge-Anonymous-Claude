import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
private lemma analytic_order_log_norm_eventually_lem {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (coeff_ne_zero_of_val_lem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) : ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      |Real.log (‖f s‖ ^ 2) - (analyticOrderNatAt f 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    obtain ⟨s, hs0, hs⟩ := ((analyticOrderAt_eq_top.1 h).filter_mono nhdsWithin_le_nhds |>.and coeff_ne_zero_of_val_lem).exists
    exact hs hs0
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff htop).1 rfl
  have hcont : ContinuousAt (fun s => Real.log (‖g s‖ ^ 2)) 0 :=
    (hg.continuousAt.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
  have h1 := Metric.tendsto_nhds.1 hcont.tendsto 1 one_pos
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨|Real.log (‖g 0‖ ^ 2)| + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and hfg)), self_mem_nhdsWithin] with s ⟨hs1, det_eq_lem_132, h_le_hyp_13608⟩ hs0
  have h_ne_zero_hyp_1960 : s ≠ 0 := hs0
  have hnorm : ‖f s‖ ^ 2 = (‖s‖ ^ 2) ^ analyticOrderNatAt f 0 * ‖g s‖ ^ 2 := by
    rw [h_le_hyp_13608, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hnorm, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h_ne_zero_hyp_1960)))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 det_eq_lem_132)), Real.log_pow, add_sub_cancel_left]
  rw [Real.dist_eq] at hs1
  have := abs_sub_abs_le_abs_sub (Real.log (‖g s‖ ^ 2)) (Real.log (‖g 0‖ ^ 2))
  linarith

theorem complex_analytic_eq_lem_582 : IsCoreArithmeticEqPred2590 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028 n X _ U T θ a ζ hU hT hθ hζ
  obtain ⟨h_step_hyp_7510, -, h_step_hyp_32804, h_step_hyp_53436, h_mvpoly_poly_eq_hyp_32⟩ := hT
  obtain ⟨hVs, -, ⟨h, -, h_step_hyp_61992, -⟩, absDef_164, -⟩ := h_step_hyp_7510
  obtain ⟨h_norm_lt_hyp_52, -, h_step_hyp_38964⟩ := hζ
  have h_step_hyp_44300 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _ |>.comp h_norm_lt_hyp_52
  have h_step_hyp_47580 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s := h_norm_lt_hyp_52.eventually_analyticAt.mono fun s hs => hs.continuousAt
  have h_step_hyp_2622 : T.V.IsMvpolyPolyCoeffEqZeroPred2 (T.ι ∘ ζ) := by
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [h_step_hyp_38964, nhdsWithin_le_nhds h_step_hyp_47580] with s hs mvpoly_poly_supp_mem_lem_114
      exact ⟨(h_step_hyp_53436.continuousAt (h_step_hyp_32804.mem_nhds hs)).comp mvpoly_poly_supp_mem_lem_114, (h_mvpoly_poly_eq_hyp_32 _ hs).1⟩
    · refine (h_step_hyp_44300 i).meromorphicAt.congr ?_
      filter_upwards [h_step_hyp_38964] with s hs
      simp [(h_mvpoly_poly_eq_hyp_32 _ hs).2]
  have h_subset_hyp_188 : T.V.Ω ⊆ U.Ω := fun x hx => by rw [h_step_hyp_61992] at hx; exact hx.1
  have h_eq_hyp_8384 := (val_fld_4028 n X T.V hVs).1 _ h_step_hyp_2622
  refine ⟨⟨h_step_hyp_2622.1.mono fun s hs => ⟨hs.1, h_subset_hyp_188 hs.2⟩, fun i => ?_⟩, ?_⟩
  · have h_step_hyp_16730 : U.MatrixLinearNs1264 fun x => U.p x i := by
      simpa using (witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1).1 (MvPolynomial.X i)
    exact h_eq_hyp_8384.1 _ (absDef_164 _ h_step_hyp_16730)
  · obtain ⟨C, hC⟩ := hθ
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ i, ζ s i ^ a i ≠ 0 :=
      h_step_hyp_38964.mono fun s hs h0 => (hC _ hs).1 (by simp [h0])
    have hB : ∀ i, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (a i : ℝ) *
        |Real.log (‖ζ s i‖ ^ 2) - (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
      · exact ⟨0, Eventually.of_forall fun s => by simp [h0]⟩
      · obtain ⟨B, hB⟩ := analytic_order_log_norm_eventually_lem (h_step_hyp_44300 i)
          (mvpoly_poly_tot_deg_le_lem_206.mono fun s hs h0 => hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0, hpos.ne'])))
        exact ⟨a i * B, hB.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)⟩
    choose B hB using hB
    refine ⟨C + ∑ i, B i, ?_⟩
    filter_upwards [h_step_hyp_38964, mvpoly_poly_tot_deg_le_lem_206, eventually_all.2 hB] with s hs hp hb
    have hθs := (hC _ hs).2
    have diff_on_diff_exists_lem_8 : Real.log (‖(∏ i, ζ s i ^ a i)⁻¹‖ ^ 2) = -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv, norm_prod, ← Finset.prod_pow, Real.log_prod]
      · exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.log_pow])
      · exact fun i _ => pow_ne_zero 2 (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)))
    simp only [diff_on_diff_exists_lem_8] at hθs
    have key : θ ((T.ι ∘ ζ) s) - (-∑ i, (a i : ℝ) * (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ)) *
        Real.log (‖s‖ ^ 2) = (θ (T.ι (ζ s)) - -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2)) -
          ∑ i, (a i : ℝ) * (Real.log (‖ζ s i‖ ^ 2) -
            (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)) := by
      simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
      ring
    push_cast
    rw [key]
    refine (abs_sub _ _).trans (add_le_add hθs ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul, Nat.abs_cast]
    exact hb i

end Arithmetic2.MilnorWood.WittSubspaceNs138
