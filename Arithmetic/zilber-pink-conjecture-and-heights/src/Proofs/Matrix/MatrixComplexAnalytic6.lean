import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

private def complexAnalyticDistDef (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ aux_sym_2369 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def aux_sym_1565 (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma continuous_of_complex_finset_lem_2 {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : complexAnalyticDistDef S ψ) {t0 : ℂ} (aux_sym_9449 : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, h_step_23873⟩ := hloc t0 aux_sym_9449
  obtain ⟨aux_sym_1305, aux_sym_706, -⟩ := h_step_23873 t0 (mem_ball_self hr)
  have aux_sym_8036 : hfin.toFinset.Nonempty := ⟨aux_sym_1305, hfin.mem_toFinset.2 aux_sym_706⟩
  have heq : (fun t => hfin.toFinset.sup' aux_sym_8036 fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := h_step_23873 t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply aux_sym_8036 fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma of_complex_analytic_lem_11 (h_step_10484 : normDef_35) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : complexAnalyticDistDef S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (h_step_51591 : 0 < aux_sym_2369 G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro h_step_14903
  obtain ⟨r, hr, 𝓕, -, hbound, h_step_23873⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := h_step_23873 z (mem_ball_self hr)
  obtain ⟨h_step_35405, h_step_12768, -⟩ := hbound f hf z (mem_ball_self hr)
  have h_step_47528 : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [h_step_14903, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := h_step_35405.add (analyticAt_const.mul hG)
  have hneg := h_step_10484.1 (fun w => f w + ε * G w) z hsum h_step_47528
  rw [h_step_10484.2.1 f G ε z h_step_35405 hG] at hneg
  nlinarith [mul_pos hε h_step_51591]

private lemma analytic_lt_of_complex_finset_lem (h_step_10484 : normDef_35) {S : Finset ℂ} {c z : ℂ} (h_step_3067 : z ∉ S)
    (aux_sym_1439 : z ≠ c) : AnalyticAt ℝ (aux_sym_1565 S c) z ∧ 0 < aux_sym_2369 (aux_sym_1565 S c) z := by
  obtain ⟨-, aux_sym_8385, aux_sym_5417⟩ := h_step_10484
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        aux_sym_2369 (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [aux_sym_2369]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have h_step_36618 : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, h_step_26206⟩ := ih h_step_36618
      obtain ⟨aux_sym_4153, aux_sym_2090, -, -⟩ := aux_sym_5417 a z hza
      have h_step_55675 : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [h_step_55675]
      refine ⟨aux_sym_4153.add (analyticAt_const.mul hT), ?_⟩
      rw [aux_sym_8385 _ _ _ _ aux_sym_4153 hT, aux_sym_2090, h_step_26206]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S h_step_3067
  obtain ⟨hc1, aux_sym_514, hi1, aux_sym_3241⟩ := aux_sym_5417 c z aux_sym_1439
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have h_step_55675 : aux_sym_1565 S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [aux_sym_1565]
    ring
  rw [h_step_55675]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [aux_sym_8385 _ _ _ _ hmid hi1, aux_sym_8385 _ _ _ _ hS1 hc1, hS2, aux_sym_514]
  linarith

private lemma eventually_nhds_lt_of_complex_lem {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (h_step_52772 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * aux_sym_1565 S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, aux_sym_1565 S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [aux_sym_1565, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have h_step_45630 : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (h_step_45630.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := h_step_52772 a ha (ε / 2) (half_pos hε)
  have aux_sym_5417 : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, aux_sym_5417] with z aux_sym_10234 hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left aux_sym_10234 hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma complex_eventually_lt_of_norm_lem {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (h_step_41657 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * aux_sym_1565 S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have aux_sym_5417 : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [h_step_41657 (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    aux_sym_5417.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have h_step_1239 : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have h_step_24835 : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have aux_sym_8976 : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have aux_sym_10764 : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← h_step_24835]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have aux_sym_1439 : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have h_step_754 : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have h_step_41487 := mul_le_mul_of_nonneg_left h_step_754 hcard
  have h_step_39268 : aux_sym_1565 S c z ≤ -Real.log ‖z‖ + C := by
    unfold aux_sym_1565
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left h_step_39268 hε.le]

private lemma norm_le_of_complex_eventually_lem (h_step_10484 : normDef_35) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : complexAnalyticDistDef S ψ)
    (h_step_52772 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_step_41657 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * aux_sym_1565 S c t ≤ ψ z + ε * aux_sym_1565 S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * aux_sym_1565 S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := eventually_nhds_lt_of_complex_lem hc h_step_52772 hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ h_step_4630 hδ using hδ
  obtain ⟨aux_sym_7579, -, h_step_12408⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (complex_eventually_lt_of_norm_lem c h_step_41657 hε M)
  have h_step_54295 : ∀ z, M ≤ Φ z → ‖z‖ ≤ aux_sym_7579 := by
    intro z hz
    by_contra h
    refine (h_step_12408 ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have h_step_42453 : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (aux_sym_7579 + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have h_step_28830 : ∀ z, z ∈ K ↔ ‖z‖ ≤ aux_sym_7579 + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have h_step_46499 : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, aux_sym_1439, hza⟩ := (h_step_28830 z).1 hz
    refine ⟨fun h_step_3067 => ?_, fun h_step_21401 => ?_⟩
    · have h := hza z h_step_3067
      rw [sub_self, norm_zero] at h
      linarith [h_step_4630 z]
    · rw [h_step_21401, sub_self, norm_zero] at aux_sym_1439
      linarith
  have aux_sym_9582 : t ∈ K := by
    refine (h_step_28830 t).2 ⟨by linarith [h_step_54295 t le_rfl], htc, fun a ha => ?_⟩
    have h := h_step_42453 t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [h_step_4630 a]
  have h_step_45815 : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (aux_sym_7579 + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨h_step_3067, aux_sym_1439⟩ := h_step_46499 z hz
    exact ((continuous_of_complex_finset_lem_2 hloc h_step_3067).add (continuousAt_const.mul
      (analytic_lt_of_complex_finset_lem h_step_10484 h_step_3067 aux_sym_1439).1.continuousAt)).continuousWithinAt
  obtain ⟨z, h_step_43403, h_step_43353⟩ := h_step_45815.exists_isMaxOn ⟨t, aux_sym_9582⟩ hcont
  have h_step_12873 : M ≤ Φ z := isMaxOn_iff.1 h_step_43353 t aux_sym_9582
  obtain ⟨h_step_3067, aux_sym_1439⟩ := h_step_46499 z h_step_43403
  obtain ⟨-, h_step_28515, -⟩ := (h_step_28830 z).1 h_step_43403
  refine ⟨z, ?_, h_step_12873⟩
  rcases h_step_28515.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (aux_sym_7579 + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [h_step_54295 z h_step_12873], h⟩, fun a ha => ?_⟩
    have h' := h_step_42453 z h_step_12873 a ha (fun hza => h_step_3067 (hza ▸ ha))
    linarith [h_step_4630 a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (h_step_28830 w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have h_step_28353 : IsLocalMax Φ z :=
    h_step_43353.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := analytic_lt_of_complex_finset_lem h_step_10484 h_step_3067 aux_sym_1439
  exact of_complex_analytic_lem_11 h_step_10484 hloc h_step_3067 hG.1 hG.2 hε h_step_28353

private lemma norm_log_le_of_complex_lem_4 {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    aux_sym_1565 S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold aux_sym_1565
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma le_of_complex_eventually_lem_7 (h_step_10484 : normDef_35) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : complexAnalyticDistDef S ψ)
    (h_step_52772 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_step_41657 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨aux_sym_6612, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_of_complex_finset_lem_2 hloc hc) (η / 2) (by positivity)
  obtain ⟨r, h_step_7004⟩ : ∃ r, r = min (aux_sym_6612 / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := h_step_7004 ▸ lt_min (by positivity) (by positivity)
  have aux_sym_1417 : r ≤ ‖t - c‖ := h_step_7004 ▸ (min_le_right _ _).trans (by linarith)
  have h_step_19245 : r < aux_sym_6612 := h_step_7004 ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, h_step_29743⟩ : ∃ D, D = |B - aux_sym_1565 S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := h_step_29743 ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := norm_le_of_complex_eventually_lem h_step_10484 hloc h_step_52772 h_step_41657 hc hr hε ht aux_sym_1417
  have h_step_5275 : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact h_step_19245)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * aux_sym_1565 S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ norm_log_le_of_complex_lem_4 hz) hε.le
  have key : η / (2 * D) * (B - aux_sym_1565 S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - aux_sym_1565 S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - aux_sym_1565 S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, h_step_5275]

theorem aux_lem_30427 : auxDef_4345 := by
  intro h_step_10484 S ψ hloc h_step_52772 h_step_41657 t ht t' ht'
  exact le_antisymm (le_of_complex_eventually_lem_7 h_step_10484 hloc h_step_52772 h_step_41657 ht ht')
    (le_of_complex_eventually_lem_7 h_step_10484 hloc h_step_52772 h_step_41657 ht' ht)

end aux_sym_9078.aux_sym_5475
