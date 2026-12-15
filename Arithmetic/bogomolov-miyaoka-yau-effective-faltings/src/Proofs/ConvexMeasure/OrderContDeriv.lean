import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.MilnorWood.Order

private def contDerivDef (w : ℂ → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := (fderiv ℝ w t).comp (ContinuousLinearMap.mul ℝ ℂ (-I))

private theorem convex_measure_prop_lem_560 {U : Set ℂ} {w : ℂ → ℝ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (contDerivDef w) U :=
  (hw.fderiv_of_isOpen hU (by norm_num)).clm_comp contDiffOn_const

private theorem convex_measure_eq_lem_4968 {U : Set ℂ} {w : ℂ → ℝ} {t : ℂ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    (ht : t ∈ U) : derivDef_116 (contDerivDef w) t = derivDef_38 w t := by
  have hD : DifferentiableAt ℝ (fderiv ℝ w) t :=
    ((hw.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero t ht).differentiableAt
      (hU.mem_nhds ht)
  set Φ := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (ContinuousLinearMap.mul ℝ ℂ (-I))
  have e : contDerivDef w = Φ ∘ fderiv ℝ w := rfl
  have hF : fderiv ℝ (contDerivDef w) t = Φ.comp (fderiv ℝ (fderiv ℝ w) t) := by
    rw [e]
    exact (Φ.hasFDerivAt.comp t hD.hasFDerivAt).fderiv
  simp [derivDef_116, derivDef_38, hF, Φ]

private theorem deriv_eq_lem_38 (w : ℂ → ℝ) :
    core_arithmetic_prop_lem_648 (fun t => contDerivDef w t) = core_arithmetic_prop_lem_648 (fun t v => fderiv ℝ w t (-I * v)) := by
  congr 1

private theorem measurable_mem_lem_6 (S : Finset ℂ) (r : Option ℂ → ℝ) :
    MeasurableSet (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
  measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)

private theorem convex_measure_mem_lem_150 {S : Finset ℂ} {r : Option ℂ → ℝ} (hr : ∀ β, 0 < r β) :
    ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht primeSpectrumIdealPrimeDef =>
  ht.2 (mem_iUnion₂.2 ⟨t, primeSpectrumIdealPrimeDef, mem_ball_self (hr _)⟩)

private theorem log_le_of_norm_lem_2 {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C)
    {b : ℂ} (hb : b ∈ S) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, w (convexMeasureDef_32 (some b) r θ) ≤ 2 * a b * Real.log r + C' := by
  obtain ⟨ρ, h_mem_hyp_3278, hρ⟩ : ∃ ρ : ℝ, (∀ b' ∈ S.erase b, ρ < ‖b' - b‖) ∧ 0 < ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b' ∈ S.erase b, ρ < ‖b' - b‖ := by
      refine (Filter.eventually_all_finset _).2 fun b' hb' => ?_
      have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb'))
      exact nhdsWithin_le_nhds (eventually_lt_nhds this)
    exact (h1.and self_mem_nhdsWithin).exists
  set g : ℂ → ℝ := fun t => ∑ b' ∈ S.erase b, a b' * Real.log (‖t - b'‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2)
  have coeff_ne_zero_of_val_lem : ∀ t ∈ closedBall b ρ, ∀ b' ∈ S.erase b, t - b' ≠ 0 := by
    intro t ht b' hb' h
    rw [sub_eq_zero] at h
    subst h
    have := h_mem_hyp_3278 t hb'
    rw [mem_closedBall, dist_eq_norm] at ht
    linarith
  have hg : ContinuousOn g (closedBall b ρ) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun b' hb' => ?_) ?_
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t ht => ?_)
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (coeff_ne_zero_of_val_lem t ht b' hb'))
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t _ => ?_)
      positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall b ρ).exists_bound_of_continuousOn hg
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  obtain ⟨hr0, h_exp_norm_lt_hyp⟩ := hr
  have h_eq_hyp_1346 : convexMeasureDef_32 (some b) r θ = circleMap b r θ := rfl
  rw [h_eq_hyp_1346]
  set t := circleMap b r θ
  have val_prod_le_lem_4 : ‖t - b‖ = r := by
    simp [t, circleMap_sub_center, abs_of_pos hr0]
  have htS : t ∉ S := by
    intro htS
    by_cases h : t = b
    · rw [h, sub_self, norm_zero] at val_prod_le_lem_4
      linarith
    · have := h_mem_hyp_3278 t (Finset.mem_erase.2 ⟨h, htS⟩)
      linarith
  have h1 := hw t htS
  rw [← Finset.add_sum_erase S _ hb, val_prod_le_lem_4, Real.log_pow] at h1
  have h2 : g t ≤ C₀ := by
    have := hC₀ t (by rw [mem_closedBall, dist_eq_norm, val_prod_le_lem_4]; exact h_exp_norm_lt_hyp.le)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  simp only [g] at h2
  push_cast at h1
  nlinarith [h1, h2]

private theorem log_norm_eq_lem_28 {u c : ℂ} (hu : u ≠ 0) (hc : 1 - c * u ≠ 0) :
    Real.log (‖u⁻¹ - c‖ ^ 2) = Real.log (‖1 - c * u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have e : u⁻¹ - c = (1 - c * u) * u⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [e, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
    (pow_ne_zero _ (norm_ne_zero_iff.2 (inv_ne_zero hu))), norm_inv, inv_pow, Real.log_inv]
  simp only [Real.log_pow]
  push_cast; ring

private theorem log_norm_eq_lem_6 {u : ℂ} (hu : u ≠ 0) :
    Real.log (1 + ‖u⁻¹‖ ^ 2) = Real.log (1 + ‖u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have e : 1 + ‖u⁻¹‖ ^ 2 = (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2)⁻¹ := by
    rw [norm_inv]; field_simp; ring
  rw [e, Real.log_mul (by positivity) (inv_ne_zero (pow_ne_zero _ hn)), Real.log_inv, Real.log_pow]
  push_cast; ring

private theorem log_sum_le_of_norm_lem {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      w (convexMeasureDef_32 none r θ) ≤ 2 * -(δ + ∑ b ∈ S, a b) * Real.log r + C' := by
  set ρ : ℝ := 1 / (1 + ∑ b ∈ S, ‖b‖) with h_step_hyp_49854
  have hsum : 0 ≤ ∑ b ∈ S, ‖b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρ : 0 < ρ := by positivity
  have h_step_hyp_47216 : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → ‖b * u‖ < 1 := by
    intro b hb u hu
    have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun b => ‖b‖) (fun _ _ => norm_nonneg _) hb
    rw [norm_mul]
    calc ‖b‖ * ‖u‖ ≤ ‖b‖ * ρ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ < 1 := by
        rw [h_step_hyp_49854, mul_one_div, div_lt_one (by positivity)]; linarith
  have coeff_ne_zero_of_val_lem : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → 1 - b * u ≠ 0 := by
    intro b hb u hu h0
    have h1 := h_step_hyp_47216 b hb u hu
    have h2 : b * u = 1 := by linear_combination -h0
    rw [h2] at h1
    simp at h1
  set g : ℂ → ℝ := fun u => ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) + δ * Real.log (1 + ‖u‖ ^ 2) with hg
  have matrix_linear_mem_lem_2216 : ContinuousOn g (closedBall 0 ρ) := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro b hb
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u hu
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (coeff_ne_zero_of_val_lem b hb u (mem_closedBall_zero_iff.1 hu)))
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u _; positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn matrix_linear_mem_lem_2216
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  set u := circleMap 0 r θ with hu
  have complex_analytic_ne_zero_lem_68 : ‖u‖ = r := by simp [hu, abs_of_pos hr.1]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, complex_analytic_ne_zero_lem_68]; exact hr.1.ne'
  have h_norm_le_hyp_126 : ‖u‖ ≤ ρ := complex_analytic_ne_zero_lem_68 ▸ hr.2.le
  have h_eq_hyp_1346 : convexMeasureDef_32 none r θ = u⁻¹ := rfl
  have htS : u⁻¹ ∉ S := by
    intro h
    apply coeff_ne_zero_of_val_lem _ h u h_norm_le_hyp_126
    rw [inv_mul_cancel₀ hu0, sub_self]
  have key := hw _ htS
  have h_step_hyp_33036 : ∑ b ∈ S, a b * Real.log (‖u⁻¹ - b‖ ^ 2) =
      ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) - (∑ b ∈ S, a b) * (2 * Real.log ‖u‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [log_norm_eq_lem_28 hu0 (coeff_ne_zero_of_val_lem b hb u h_norm_le_hyp_126)]; ring
  rw [h_eq_hyp_1346]
  rw [h_step_hyp_33036, log_norm_eq_lem_6 hu0, complex_analytic_ne_zero_lem_68] at key
  have hb := hC₀ u (mem_closedBall_zero_iff.2 h_norm_le_hyp_126)
  rw [Real.norm_eq_abs] at hb
  have hbound : g u ≤ C₀ := (le_abs_self _).trans hb
  simp only [hg] at hbound
  rw [complex_analytic_ne_zero_lem_68] at hbound
  linarith

private theorem norm_ne_lem (S : Finset ℂ) : ∃ ρ > 0, ∀ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) →
    ∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b ∈ S, ‖b‖ + ρ < ρ⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → 2 * ρ < ‖b' - b‖ := by
    rw [Filter.eventually_all_finset]
    intro b _
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos, tendsto_inv_nhdsGT_zero.eventually_gt_atTop (‖b‖ + 1)]
        with ρ hρ h_le_hyp_10960
      linarith [hρ.2]
    · rw [Filter.eventually_all_finset]
      intro b' _
      by_cases h_ne_zero_hyp_1932 : b' = b
      · exact Eventually.of_forall fun _ h => absurd h_ne_zero_hyp_1932 h
      · have hpos : 0 < ‖b' - b‖ / 2 := by
          have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 h_ne_zero_hyp_1932)
          positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
        linarith [hρ.2]
  obtain ⟨ρ, hρ, h_lt_hyp_184⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨ρ, h_lt_hyp_184, fun r hr b hb => ⟨?_, fun b' hb' coeff_ne_zero_of_val_lem => ?_⟩⟩
  · have : ρ⁻¹ < (r none)⁻¹ := (inv_lt_inv₀ h_lt_hyp_184 (hr none).1).2 (hr none).2
    linarith [(hρ b hb).1, (hr b).2]
  · linarith [(hρ b hb).2 b' hb' coeff_ne_zero_of_val_lem, (hr b).2, (hr b').2]

private theorem integrable_integral_le_lem_2 (hG : IsIntegrableNormSumNePred) (hE : IsDerivLogFrequentlyPred) {S : Finset ℂ} {w : ℂ → ℝ} {δ : ℝ}
    (h : IsLogNormSumExistsPred S w δ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) ∧
      IntegrableOn (derivDef_38 w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), derivDef_38 w t ≤ 4 * Real.pi * δ + ε := by
  obtain ⟨core_arithmetic_exists_lem_718, -, a, C, hw⟩ := h
  have hS : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hw1 : ContDiffOn ℝ 1 w (↑S)ᶜ := core_arithmetic_exists_lem_718.of_le (by norm_num)
  obtain ⟨ρ₀, h_le_hyp_2296, hsep⟩ := norm_ne_lem S
  set ε' := ε / (S.card + 1) with hε'
  have h_lt_hyp_1218 : 0 < ε' := by positivity
  have h_le_hyp_12318 : 0 < min ρ ρ₀ := lt_min hρ h_le_hyp_2296
  set α : Option ℂ → ℝ := fun β => β.elim (-(δ + ∑ b ∈ S, a b)) a with hα
  have key : ∀ β : Option ℂ, ∃ s, 0 < s ∧ s < min ρ ρ₀ ∧
      (β ∈ S.insertNone → 4 * Real.pi * α β - ε' ≤ core_arithmetic_prop_lem_648 (fun t => contDerivDef w t) β s) := by
    intro β
    by_cases hβ : β ∈ S.insertNone
    · obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          w (convexMeasureDef_32 β r θ) ≤ 2 * α β * Real.log r + C' := by
        cases β with
        | none => exact log_sum_le_of_norm_lem hw
        | some b => exact log_le_of_norm_lem_2 hw (by simpa using hβ)
      have hf := hE S w β (α β) C' ε' hw1 h_lt_hyp_1218 hC'
      obtain ⟨s, hs, h_step_hyp_59778⟩ := (hf.and_eventually (Ioo_mem_nhdsGT h_le_hyp_12318)).exists
      exact ⟨s, h_step_hyp_59778.1, h_step_hyp_59778.2, fun _ => by rw [deriv_eq_lem_38]; exact hs⟩
    · exact ⟨min ρ ρ₀ / 2, by positivity, by linarith, fun h => absurd h hβ⟩
  choose r hr0 h_exp_norm_lt_hyp h_le_hyp_3174 using key
  have h_step_hyp_61926 := hsep r fun β => ⟨hr0 β, (h_exp_norm_lt_hyp β).trans_le (min_le_right _ _)⟩
  obtain ⟨hint, heq⟩ := hG S (contDerivDef w) r (convex_measure_prop_lem_560 hS core_arithmetic_exists_lem_718) hr0 h_step_hyp_61926
  have h_integral_hyp_50 : EqOn (derivDef_116 (contDerivDef w)) (derivDef_38 w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    fun t ht => convex_measure_eq_lem_4968 hS core_arithmetic_exists_lem_718 (convex_measure_mem_lem_150 hr0 ht)
  refine ⟨r, fun β => ⟨hr0 β, (h_exp_norm_lt_hyp β).trans_le (min_le_left _ _)⟩,
    hint.congr_fun h_integral_hyp_50 (measurable_mem_lem_6 S r), ?_⟩
  rw [← setIntegral_congr_fun (measurable_mem_lem_6 S r) h_integral_hyp_50, heq]
  have hsum := Finset.sum_le_sum h_le_hyp_3174
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_insertNone, Finset.sum_insertNone] at hsum
  simp only [hα, Option.elim_none, Option.elim_some, Finset.sum_const, nsmul_eq_mul] at hsum
  have hε : (S.card : ℝ) * ε' + ε' = ε := by
    rw [hε']; field_simp
  linarith

theorem ConvexMeasureEvalNs : IsCoreArithmeticEqPred1552 := by
  intro hG hE S w δ h
  have h_le_hyp_5492 : MeasurableSet ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl.measurableSet
  have hnn : ∀ t ∈ (↑S : Set ℂ)ᶜ, 0 ≤ derivDef_38 w t := fun t ht => h.2.1 t ht
  have hmeas : Measurable (derivDef_38 w) := by
    have h1 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L 1 1 := by fun_prop
    have h2 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L I I := by fun_prop
    exact (h1.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w))).add
      (h2.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w)))
  have hδ : 0 ≤ 4 * Real.pi * δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, -, hle⟩ := integrable_integral_le_lem_2 hG hE h hε one_pos
    have : 0 ≤ ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), derivDef_38 w t :=
      setIntegral_nonneg (measurable_mem_lem_6 S r)
        fun t ht => hnn t (convex_measure_mem_lem_150 (fun β => (hr β).1) ht)
    linarith
  have hseq : ∀ n : ℕ, ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < 1 / ((n : ℝ) + 1)) ∧
      IntegrableOn (derivDef_38 w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), derivDef_38 w t ≤ 4 * Real.pi * δ + 1 / ((n : ℝ) + 1) :=
    fun n => integrable_integral_le_lem_2 hG hE h (by positivity) (by positivity)
  choose r hr hint hle using hseq
  set R : ℕ → Set ℂ := fun n => ball 0 (r n none)⁻¹ \ ⋃ b ∈ S, ball b (r n b) with hR
  set F : ℂ → ENNReal := fun t => ENNReal.ofReal (derivDef_38 w t) with hF
  have hsub : ∀ n, R n ⊆ (↑S)ᶜ := fun n => convex_measure_mem_lem_150 fun β => (hr n β).1
  have h_step_hyp_47216 : ∀ c > 0, ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c := fun c hc =>
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t ∈ (↑S : Set ℂ)ᶜ, ∀ᶠ n in atTop, t ∈ R n := by
    intro t ht
    have hb : ∀ᶠ n in atTop, ∀ b ∈ S, r n (some b) < ‖t - b‖ := by
      rw [Filter.eventually_all_finset]
      intro b hb
      have : 0 < ‖t - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hb))
      filter_upwards [h_step_hyp_47216 _ this] with n hn
      exact (hr n _).2.trans hn
    filter_upwards [hb, h_step_hyp_47216 (1 / (‖t‖ + 1)) (by positivity)] with n hn hn'
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h0 := (hr n none).1
      have h1 : r n none < (‖t‖ + 1)⁻¹ := by simpa [one_div] using (hr n none).2.trans hn'
      have h2 : ‖t‖ + 1 < (r n none)⁻¹ := (lt_inv_comm₀ (by positivity) h0).2 h1
      linarith
    · simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      exact fun b hb => (hn b hb).le
  have h_integral_hyp_52 : ∫⁻ t in (↑S)ᶜ, F t ≤ ENNReal.ofReal (4 * Real.pi * δ) := by
    calc ∫⁻ t in (↑S)ᶜ, F t ≤ ∫⁻ t in (↑S)ᶜ, liminf (fun n => (R n).indicator F t) atTop := by
          refine setLIntegral_mono' h_le_hyp_5492 fun t ht => ?_
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12 t ht] with n hn
          rw [Set.indicator_of_mem hn]
      _ ≤ liminf (fun n => ∫⁻ t in (↑S)ᶜ, (R n).indicator F t) atTop :=
          lintegral_liminf_le fun n => (ENNReal.measurable_ofReal.comp hmeas).indicator
            (measurable_mem_lem_6 S (r n))
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (4 * Real.pi * δ + 1 / ((n : ℝ) + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          calc ∫⁻ t in (↑S)ᶜ, (R n).indicator F t ≤ ∫⁻ t, (R n).indicator F t :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ t in R n, F t := lintegral_indicator (measurable_mem_lem_6 S (r n)) _
            _ = ENNReal.ofReal (∫ t in R n, derivDef_38 w t) :=
                (ofReal_integral_eq_lintegral_ofReal (hint n)
                  ((ae_restrict_iff' (measurable_mem_lem_6 S (r n))).2
                    (Eventually.of_forall fun t ht => hnn t (hsub n ht)))).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (4 * Real.pi * δ) := by
          refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
          simpa using (tendsto_const_nhds (x := 4 * Real.pi * δ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : 0 ≤ᵐ[volume.restrict (↑S : Set ℂ)ᶜ] derivDef_38 w :=
    (ae_restrict_iff' h_le_hyp_5492).2 (Eventually.of_forall hnn)
  have hint' : IntegrableOn (derivDef_38 w) (↑S)ᶜ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (h_integral_hyp_52.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hδ h_integral_hyp_52

end Arithmetic2.MilnorWood.Order
