import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal Real

namespace Arithmetic2.MilnorWood.Order

private lemma measurable_prop_of_cont_lem {S : Finset ℂ} {m : ℂ → ℝ}
    (h : ContinuousOn m (↑S)ᶜ) : Measurable m :=
  measurable_of_restrict_of_restrict_compl S.finite_toSet.measurableSet
    (measurable_of_countable _) h.domRestrict.measurable

private lemma convex_measure_le_lem_2130 (s ρ c : ℝ) (hc : 0 < c) :
    s * ρ ≤ c * ρ ^ 2 * s ^ 2 + 1 / (4 * c) := by
  have h0 : 0 ≤ (2 * c * ρ * s - 1) ^ 2 / (4 * c) := by positivity
  have e : (2 * c * ρ * s - 1) ^ 2 / (4 * c) = c * ρ ^ 2 * s ^ 2 + 1 / (4 * c) - s * ρ := by
    field_simp
    ring
  linarith

private lemma integral_eq_of_integrable_measurable_lem_4 {J : Set ℝ} (h_step_hyp_51740 : MeasurableSet J) (h_lt_hyp_1466 : J ⊆ Ioi 0)
    (matrix_eq_zero_lem_168 : ¬ IntegrableOn (fun x : ℝ => x⁻¹) J) : ∫⁻ ρ in J, ENNReal.ofReal ρ⁻¹ = ∞ := by
  by_contra h
  apply matrix_eq_zero_lem_168
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem h_step_hyp_51740 fun x hx => (inv_pos.2 (h_lt_hyp_1466 hx)).le)]
  exact lt_top_iff_ne_top.2 h

private lemma integral_eq_lem_278 {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ρ in Ioo 0 δ, ENNReal.ofReal ρ⁻¹ = ∞ := by
  refine integral_eq_of_integrable_measurable_lem_4 measurableSet_Ioo Ioo_subset_Ioi_self fun hi => ?_
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).2 hi
  rw [intervalIntegrable_inv_iff] at h
  rcases h with h | h
  · exact hδ.ne h
  · exact h left_mem_uIcc

private lemma integral_eq_lem_176 {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ ρ in Ioi R, ENNReal.ofReal ρ⁻¹ = ∞ :=
  integral_eq_of_integrable_measurable_lem_4 measurableSet_Ioi (Ioi_subset_Ioi hR) not_integrableOn_Ioi_inv

private lemma integral_exists_of_measurable_lem_2 (m : ℂ → ℝ) (hm : Measurable m)
    (hfin : ∫⁻ t, ENNReal.ofReal (m t) ≠ ∞) (b : ℂ) {J : Set ℝ} (h_step_hyp_51740 : MeasurableSet J)
    (h_lt_hyp_1466 : J ⊆ Ioi 0) (matrix_eq_zero_lem_168 : ∫⁻ ρ in J, ENNReal.ofReal ρ⁻¹ = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ J, ∫ θ in (-π)..π, √(m (circleMap b ρ θ)) * ρ ≤ ε := by
  by_contra! h
  set c : ℝ := π / ε with hc
  have hc0 : 0 < c := div_pos Real.pi_pos hε
  set I : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (m (circleMap b ρ θ)) with hI
  have step : ∀ ρ ∈ J, ENNReal.ofReal (ε / (2 * c)) * ENNReal.ofReal ρ⁻¹ ≤
      ENNReal.ofReal ρ * I ρ := by
    intro ρ hρ
    have h_lt_hyp_894 : 0 < ρ := h_lt_hyp_1466 hρ
    have h1 : ENNReal.ofReal (∫ θ in (-π)..π, √(m (circleMap b ρ θ)) * ρ) ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (√(m (circleMap b ρ θ)) * ρ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      by_cases hi : IntegrableOn (fun θ => √(m (circleMap b ρ θ)) * ρ) (Ioo (-π) π)
      · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun θ => by positivity)]
      · rw [integral_undef hi]
        simp
    have h2 : ∀ θ, ENNReal.ofReal (√(m (circleMap b ρ θ)) * ρ) ≤
        ENNReal.ofReal (c * ρ ^ 2) * ENNReal.ofReal (m (circleMap b ρ θ)) +
          ENNReal.ofReal (1 / (4 * c)) := by
      intro θ
      rcases le_or_gt (m (circleMap b ρ θ)) 0 with hy | hy
      · rw [Real.sqrt_eq_zero'.2 hy]
        simp
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := convex_measure_le_lem_2130 (√(m (circleMap b ρ θ))) ρ c hc0
        rwa [Real.sq_sqrt hy.le] at this
    have h3 : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (√(m (circleMap b ρ θ)) * ρ) ≤
        ENNReal.ofReal (c * ρ ^ 2) * I ρ + ENNReal.ofReal (ε / 2) := by
      calc _ ≤ ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal (c * ρ ^ 2) *
              ENNReal.ofReal (m (circleMap b ρ θ)) + ENNReal.ofReal (1 / (4 * c))) :=
            lintegral_mono h2
        _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hc]
          field_simp
          ring
    have h4 : ENNReal.ofReal ε ≤ ENNReal.ofReal (c * ρ ^ 2) * I ρ + ENNReal.ofReal (ε / 2) :=
      (ENNReal.ofReal_le_ofReal (h ρ hρ).le).trans (h1.trans h3)
    have hsplit : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [hsplit] at h4
    have h5 : ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (c * ρ ^ 2) * I ρ :=
      ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h4
    calc ENNReal.ofReal (ε / (2 * c)) * ENNReal.ofReal ρ⁻¹
        = ENNReal.ofReal ((c * ρ)⁻¹) * ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal ((c * ρ)⁻¹) * (ENNReal.ofReal (c * ρ ^ 2) * I ρ) := by gcongr
      _ = ENNReal.ofReal ρ * I ρ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  have hG : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * ENNReal.ofReal (m (circleMap b p.1 p.2)) := by
    have : Continuous fun p : ℝ × ℝ => circleMap b p.1 p.2 := by
      unfold circleMap
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (hm.comp this.measurable))
  have h_measurable_hyp_88 : ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * I ρ = ∫⁻ t, ENNReal.ofReal (m t) := by
    calc _ = ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * ENNReal.ofReal (m (circleMap b ρ θ)) := by
          congr 1
          funext ρ
          rw [hI, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ p in Ioi 0 ×ˢ Ioo (-π) π,
            ENNReal.ofReal p.1 * ENNReal.ofReal (m (circleMap b p.1 p.2)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hG.aemeasurable]
      _ = ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ENNReal.ofReal (m (b + Complex.polarCoord.symm p)) := by
          rw [polarCoord_target]
          congr 1
          funext p
          simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      _ = ∫⁻ z, ENNReal.ofReal (m (b + z)) :=
          Complex.lintegral_comp_polarCoord_symm fun z => ENNReal.ofReal (m (b + z))
      _ = ∫⁻ t, ENNReal.ofReal (m t) := lintegral_add_left_eq_self (fun t => ENNReal.ofReal (m t)) b
  have htop : (∞ : ℝ≥0∞) ≤ ∫⁻ t, ENNReal.ofReal (m t) :=
    calc (∞ : ℝ≥0∞) = ENNReal.ofReal (ε / (2 * c)) * ∫⁻ ρ in J, ENNReal.ofReal ρ⁻¹ := by
          rw [matrix_eq_zero_lem_168, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      _ = ∫⁻ ρ in J, ENNReal.ofReal (ε / (2 * c)) * ENNReal.ofReal ρ⁻¹ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ρ in J, ENNReal.ofReal ρ * I ρ := setLIntegral_mono' h_step_hyp_51740 step
      _ ≤ ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * I ρ := lintegral_mono_set h_lt_hyp_1466
      _ = _ := h_measurable_hyp_88
  exact hfin (top_le_iff.1 htop)

private lemma norm_integral_eq_lem_20 (m : ℂ → ℝ) (b : ℂ) {r : ℝ} (hr : 0 < r) :
    core_arithmetic_prop_lem_648 (fun t v => √(m t) * ‖v‖) (some b) r = ∫ θ in (-π)..π, √(m (circleMap b r θ)) * r := by
  have hp : Function.Periodic (fun θ => √(m (circleMap b r θ)) * r) (2 * π) := fun θ => by
    simp only [periodic_circleMap b r θ]
  have h_eq_hyp_1346 : convexMeasureDef_32 (some b) r = circleMap b r := rfl
  have e : core_arithmetic_prop_lem_648 (fun t v => √(m t) * ‖v‖) (some b) r =
      ∫ θ in (0 : ℝ)..0 + 2 * π, √(m (circleMap b r θ)) * r := by
    simp only [core_arithmetic_prop_lem_648, h_eq_hyp_1346, zero_add, deriv_circleMap, norm_mul, norm_circleMap_zero,
      Complex.norm_I, mul_one, abs_of_pos hr]
  rw [e, hp.intervalIntegral_add_eq 0 (-π)]
  congr 1
  ring

private lemma norm_integral_eq_lem_2 (m : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    core_arithmetic_prop_lem_648 (fun t v => √(m t) * ‖v‖) none r = ∫ θ in (-π)..π, √(m (circleMap 0 r⁻¹ θ)) * r⁻¹ := by
  have h_eq_hyp_1346 : convexMeasureDef_32 none r = fun θ => circleMap 0 r⁻¹ (-θ) := by
    funext θ
    simp [convexMeasureDef_32, circleMap, Complex.exp_neg, mul_comm]
  have hd : ∀ θ, deriv (convexMeasureDef_32 none r) θ = (-1 : ℝ) • (circleMap 0 r⁻¹ (-θ) * I) := fun θ => by
    rw [h_eq_hyp_1346]
    exact ((hasDerivAt_circleMap 0 r⁻¹ (-θ)).scomp θ (hasDerivAt_neg θ)).deriv
  have hp : Function.Periodic (fun θ => √(m (circleMap 0 r⁻¹ θ)) * r⁻¹) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 r⁻¹ θ]
  have e : core_arithmetic_prop_lem_648 (fun t v => √(m t) * ‖v‖) none r =
      ∫ θ in (0 : ℝ)..2 * π, (fun θ => √(m (circleMap 0 r⁻¹ θ)) * r⁻¹) (-θ) := by
    simp only [core_arithmetic_prop_lem_648]
    simp only [hd]
    simp only [h_eq_hyp_1346, norm_smul, norm_neg, norm_one, one_mul, norm_mul,
      norm_circleMap_zero, Complex.norm_I, mul_one, abs_inv, abs_of_pos hr]
  rw [e]
  refine (intervalIntegral.integral_comp_neg fun θ => √(m (circleMap 0 r⁻¹ θ)) * r⁻¹).trans ?_
  rw [neg_zero]
  have := hp.intervalIntegral_add_eq (-(2 * π)) (-π)
  rw [show -(2 * π) + 2 * π = 0 by ring, show -π + 2 * π = π by ring] at this
  exact this

theorem measurable_eq_lem_200 : IsContIntegrableNormFrequentlyPred := by
  intro S m β ε hcont hnn hint hε
  have hm : Measurable m := measurable_prop_of_cont_lem hcont
  have hS0 : volume (S : Set ℂ) = 0 := S.finite_toSet.measure_zero _
  have hfin : ∫⁻ t, ENNReal.ofReal (m t) ≠ ∞ := by
    rw [← lintegral_add_compl _ S.finite_toSet.measurableSet, setLIntegral_measure_zero _ _ hS0,
      zero_add]
    exact hint.lintegral_lt_top.ne
  rw [frequently_iff]
  intro U hU
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  have prop_fld_1244 : (0 : ℝ) < δ := hδ
  cases β with
  | some b =>
    obtain ⟨ρ, h_le_hyp_4602, hρ⟩ := integral_exists_of_measurable_lem_2 m hm hfin b measurableSet_Ioo
      Ioo_subset_Ioi_self (integral_eq_lem_278 prop_fld_1244) hε
    exact ⟨ρ, hsub h_le_hyp_4602, by rw [norm_integral_eq_lem_20 m b h_le_hyp_4602.1]; exact hρ⟩
  | none =>
    obtain ⟨ρ, h_le_hyp_4602, hρ⟩ := integral_exists_of_measurable_lem_2 m hm hfin 0 measurableSet_Ioi
      (Ioi_subset_Ioi (inv_pos.2 prop_fld_1244).le) (integral_eq_lem_176 (inv_pos.2 prop_fld_1244).le) hε
    have h_lt_hyp_894 : 0 < ρ := lt_trans (inv_pos.2 prop_fld_1244) h_le_hyp_4602
    refine ⟨ρ⁻¹, hsub ⟨inv_pos.2 h_lt_hyp_894, ?_⟩, ?_⟩
    · exact (inv_lt_comm₀ h_lt_hyp_894 prop_fld_1244).2 h_le_hyp_4602
    · rw [norm_integral_eq_lem_2 m (inv_pos.2 h_lt_hyp_894), inv_inv]
      exact hρ

end Arithmetic2.MilnorWood.Order
