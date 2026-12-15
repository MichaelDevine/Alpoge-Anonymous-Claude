import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

private def IsCoreArithmeticExistsPred144 (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ derivDef_38 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def logDef_18 (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma cont_prop_lem_88 {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : IsCoreArithmeticExistsPred144 S ψ) {t0 : ℂ} (matrix_linear_exists_lem_1318 : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, h_step_hyp_26992⟩ := hloc t0 matrix_linear_exists_lem_1318
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, -⟩ := h_step_hyp_26992 t0 (mem_ball_self hr)
  have coeff_ne_zero_of_val_lem : hfin.toFinset.Nonempty := ⟨linear_recurrence_eq_lem_96, hfin.mem_toFinset.2 core_arithmetic_eq_zero_lem_46⟩
  have heq : (fun t => hfin.toFinset.sup' coeff_ne_zero_of_val_lem fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := h_step_hyp_26992 t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply coeff_ne_zero_of_val_lem fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma core_arithmetic_eq_lem_17290 (h_step_hyp_11900 : DiffDerivBijStruct) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : IsCoreArithmeticExistsPred144 S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (h_deriv_sum_hyp_4 : 0 < derivDef_38 G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro h_step_hyp_16920
  obtain ⟨r, hr, 𝓕, -, hbound, h_step_hyp_26992⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := h_step_hyp_26992 z (mem_ball_self hr)
  obtain ⟨h_ne_zero_hyp_1272, h_step_hyp_14480, -⟩ := hbound f hf z (mem_ball_self hr)
  have h_step_hyp_53704 : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [h_step_hyp_16920, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := h_ne_zero_hyp_1272.add (analyticAt_const.mul hG)
  have hneg := h_step_hyp_11900.1 (fun w => f w + ε * G w) z hsum h_step_hyp_53704
  rw [h_step_hyp_11900.2.1 f G ε z h_ne_zero_hyp_1272 hG] at hneg
  nlinarith [mul_pos hε h_deriv_sum_hyp_4]

private lemma core_arithmetic_lt_lem_696 (h_step_hyp_11900 : DiffDerivBijStruct) {S : Finset ℂ} {c z : ℂ} (h_step_hyp_3496 : z ∉ S)
    (deriv_card_coeff_prop_lem : z ≠ c) : AnalyticAt ℝ (logDef_18 S c) z ∧ 0 < derivDef_38 (logDef_18 S c) z := by
  obtain ⟨-, matrixLinearDef_1242, diff_on_diff_exists_lem_8⟩ := h_step_hyp_11900
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        derivDef_38 (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [derivDef_38]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have h_eq_hyp_6356 : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, h_step_hyp_29662⟩ := ih h_eq_hyp_6356
      obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, -, -⟩ := diff_on_diff_exists_lem_8 a z hza
      have h_eq_hyp_9734 : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [h_eq_hyp_9734]
      refine ⟨polynomial_rings_lt_lem_106.add (analyticAt_const.mul hT), ?_⟩
      rw [matrixLinearDef_1242 _ _ _ _ polynomial_rings_lt_lem_106 hT, matrix_linear_eq_lem_2406, h_step_hyp_29662]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S h_step_hyp_3496
  obtain ⟨hc1, norm_le_lem_26, hi1, norm_le_lem_352⟩ := diff_on_diff_exists_lem_8 c z deriv_card_coeff_prop_lem
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have h_eq_hyp_9734 : logDef_18 S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [logDef_18]
    ring
  rw [h_eq_hyp_9734]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [matrixLinearDef_1242 _ _ _ _ hmid hi1, matrixLinearDef_1242 _ _ _ _ hS1 hc1, hS2, norm_le_lem_26]
  linarith

private lemma core_arithmetic_eventually_of_log_norm_lem {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (h_step_hyp_59630 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * logDef_18 S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, logDef_18 S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [logDef_18, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have h_cont_hyp_230 : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (h_cont_hyp_230.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := h_step_hyp_59630 a ha (ε / 2) (half_pos hε)
  have diff_on_diff_exists_lem_8 : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, diff_on_diff_exists_lem_8] with z matrix_linear_eq_lem_13028 hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left matrix_linear_eq_lem_13028 hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma core_arithmetic_eventually_of_log_norm_lem_2 {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (h_log_norm_eventually_hyp : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * logDef_18 S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have diff_on_diff_exists_lem_8 : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [h_log_norm_eventually_hyp (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    diff_on_diff_exists_lem_8.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have h_step_hyp_1454 : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have h_log_hyp_238 : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have mvpoly_poly_ideal_exists_lem_42 : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← h_log_hyp_238]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have deriv_card_coeff_prop_lem : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have h_finrank_le_hyp : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have h_eq_hyp_7226 := mul_le_mul_of_nonneg_left h_finrank_le_hyp hcard
  have h_step_hyp_44462 : logDef_18 S c z ≤ -Real.log ‖z‖ + C := by
    unfold logDef_18
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_44462 hε.le]

private lemma norm_exists_of_log_lem (h_step_hyp_11900 : DiffDerivBijStruct) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : IsCoreArithmeticExistsPred144 S ψ)
    (h_step_hyp_59630 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_log_norm_eventually_hyp : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * logDef_18 S c t ≤ ψ z + ε * logDef_18 S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * logDef_18 S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := core_arithmetic_eventually_of_log_norm_lem hc h_step_hyp_59630 hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ h_lt_hyp_178 hδ using hδ
  obtain ⟨MatrixLinearNs1918, -, h_step_hyp_14068⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (core_arithmetic_eventually_of_log_norm_lem_2 c h_log_norm_eventually_hyp hε M)
  have h_norm_le_hyp_172 : ∀ z, M ≤ Φ z → ‖z‖ ≤ MatrixLinearNs1918 := by
    intro z hz
    by_contra h
    refine (h_step_hyp_14068 ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have h_step_hyp_47996 : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (MatrixLinearNs1918 + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have h_step_hyp_32710 : ∀ z, z ∈ K ↔ ‖z‖ ≤ MatrixLinearNs1918 + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have h_step_hyp_52528 : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, deriv_card_coeff_prop_lem, hza⟩ := (h_step_hyp_32710 z).1 hz
    refine ⟨fun h_step_hyp_3496 => ?_, fun h_ne_zero_hyp_748 => ?_⟩
    · have h := hza z h_step_hyp_3496
      rw [sub_self, norm_zero] at h
      linarith [h_lt_hyp_178 z]
    · rw [h_ne_zero_hyp_748, sub_self, norm_zero] at deriv_card_coeff_prop_lem
      linarith
  have cardSumDef_10 : t ∈ K := by
    refine (h_step_hyp_32710 t).2 ⟨by linarith [h_norm_le_hyp_172 t le_rfl], htc, fun a ha => ?_⟩
    have h := h_step_hyp_47996 t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [h_lt_hyp_178 a]
  have h_compact_hyp_20 : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (MatrixLinearNs1918 + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨h_step_hyp_3496, deriv_card_coeff_prop_lem⟩ := h_step_hyp_52528 z hz
    exact ((cont_prop_lem_88 hloc h_step_hyp_3496).add (continuousAt_const.mul
      (core_arithmetic_lt_lem_696 h_step_hyp_11900 h_step_hyp_3496 deriv_card_coeff_prop_lem).1.continuousAt)).continuousWithinAt
  obtain ⟨z, h_mem_hyp_3330, h_step_hyp_48994⟩ := h_compact_hyp_20.exists_isMaxOn ⟨t, cardSumDef_10⟩ hcont
  have h_ne_zero_hyp_434 : M ≤ Φ z := isMaxOn_iff.1 h_step_hyp_48994 t cardSumDef_10
  obtain ⟨h_step_hyp_3496, deriv_card_coeff_prop_lem⟩ := h_step_hyp_52528 z h_mem_hyp_3330
  obtain ⟨-, h_ne_zero_hyp_1034, -⟩ := (h_step_hyp_32710 z).1 h_mem_hyp_3330
  refine ⟨z, ?_, h_ne_zero_hyp_434⟩
  rcases h_ne_zero_hyp_1034.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (MatrixLinearNs1918 + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [h_norm_le_hyp_172 z h_ne_zero_hyp_434], h⟩, fun a ha => ?_⟩
    have h' := h_step_hyp_47996 z h_ne_zero_hyp_434 a ha (fun hza => h_step_hyp_3496 (hza ▸ ha))
    linarith [h_lt_hyp_178 a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (h_step_hyp_32710 w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have h_step_hyp_32146 : IsLocalMax Φ z :=
    h_step_hyp_48994.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := core_arithmetic_lt_lem_696 h_step_hyp_11900 h_step_hyp_3496 deriv_card_coeff_prop_lem
  exact core_arithmetic_eq_lem_17290 h_step_hyp_11900 hloc h_step_hyp_3496 hG.1 hG.2 hε h_step_hyp_32146

private lemma log_card_norm_le_lem {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    logDef_18 S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold logDef_18
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma core_arithmetic_le_of_log_norm_lem (h_step_hyp_11900 : DiffDerivBijStruct) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : IsCoreArithmeticExistsPred144 S ψ)
    (h_step_hyp_59630 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_log_norm_eventually_hyp : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨abelianHeightsDef_526, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (cont_prop_lem_88 hloc hc) (η / 2) (by positivity)
  obtain ⟨r, h_step_hyp_7974⟩ : ∃ r, r = min (abelianHeightsDef_526 / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := h_step_hyp_7974 ▸ lt_min (by positivity) (by positivity)
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : r ≤ ‖t - c‖ := h_step_hyp_7974 ▸ (min_le_right _ _).trans (by linarith)
  have h_poly_hyp_34 : r < abelianHeightsDef_526 := h_step_hyp_7974 ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, h_step_hyp_33764⟩ : ∃ D, D = |B - logDef_18 S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := h_step_hyp_33764 ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := norm_exists_of_log_lem h_step_hyp_11900 hloc h_step_hyp_59630 h_log_norm_eventually_hyp hc hr hε ht log_height_finrank_eq_zero_of_mvpoly_poly_lem
  have h_lt_hyp_204 : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact h_poly_hyp_34)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * logDef_18 S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ log_card_norm_le_lem hz) hε.le
  have key : η / (2 * D) * (B - logDef_18 S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - logDef_18 S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - logDef_18 S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, h_lt_hyp_204]

theorem core_arithmetic_eq_lem_23526 : IsComplexAnalyticEqPred110 := by
  intro h_step_hyp_11900 S ψ hloc h_step_hyp_59630 h_log_norm_eventually_hyp t ht t' ht'
  exact le_antisymm (core_arithmetic_le_of_log_norm_lem h_step_hyp_11900 hloc h_step_hyp_59630 h_log_norm_eventually_hyp ht ht')
    (core_arithmetic_le_of_log_norm_lem h_step_hyp_11900 hloc h_step_hyp_59630 h_log_norm_eventually_hyp ht' ht)

end MatrixLinearNs2372.MatrixLinearNs1428
