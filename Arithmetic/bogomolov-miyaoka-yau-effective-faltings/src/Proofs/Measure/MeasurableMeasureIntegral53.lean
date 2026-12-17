import Proofs.General.AuxLemmas772

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.aux_sym_7962.Order

private lemma continuous_of_complex_lem_26 {w : ℂ → ℝ} {s : Set ℂ} (hw : ContDiffOn ℝ 2 w s) (hs : IsOpen s) :
    ContinuousOn (aux_sym_2369 w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma norm_le_of_complex_option_lem_2 (g : ℂ → ℝ) (β : Option ℂ) (r : ℝ) :
    0 ≤ aux_decl_543 (fun t v => √(g t) * ‖v‖) β r :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

private lemma norm_le_of_complex_finset_lem_2 (S : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * η < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine Eventually.and (Iic_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1) ?_
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hb : b' = b
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hd : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
      filter_upwards [Iio_mem_nhds (half_pos hd)] with r hr _
      have hr' : r < ‖b' - b‖ / 2 := hr
      linarith
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ :=
    nhdsWithin_le_nhds h
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h1, h2⟩

theorem aux_lem_4341 : auxDef_7492 := by
  intro h_step_40221 h_step_44589 h_step_41842 S w a m δ K hw ha h_step_40068 hm
  have hSo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hint, h_step_42243⟩ := h_step_44589 S w δ hw
  have h_step_51591 : ∀ t ∉ S, 0 ≤ aux_sym_2369 w t := hw.2.1
  have hcont : ContinuousOn (aux_sym_2369 w) (↑S)ᶜ := continuous_of_complex_lem_26 hw.1 hSo
  obtain ⟨η, hη, h_step_21851, hsep⟩ := norm_le_of_complex_finset_lem_2 S
  have hR : 0 < ∑ b ∈ S, ‖b‖ + 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (S.insertNone.card : ℝ) * |K| + 1 := by positivity
  obtain ⟨ε', hε', h_step_20307⟩ : ∃ ε', 0 < ε' ∧ ((S.insertNone.card : ℝ) * |K| + 1) * ε' = ε :=
    ⟨ε / ((S.insertNone.card : ℝ) * |K| + 1), div_pos hε hc, mul_div_cancel₀ ε hc.ne'⟩
  let ρ : Option ℂ → ℝ := fun β => β.elim (∑ b ∈ S, ‖b‖ + 2)⁻¹ fun _ => η
  have hρ : ∀ β, 0 < ρ β := fun β => by cases β <;> simp [ρ, hη, hR]
  have h_step_43947 : ∀ β, ∃ r, 0 < r ∧ r < ρ β ∧ aux_decl_543 (fun t v => √(aux_sym_2369 w t) * ‖v‖) β r ≤ ε' ∧
      (β ∈ S.insertNone →
        |aux_decl_543 (fun t => a t) β r - m β| ≤ K * aux_decl_543 (fun t v => √(aux_sym_2369 w t) * ‖v‖) β r) := by
    intro β
    have aux_sym_398 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < ρ β) ∧ (β ∈ S.insertNone →
        |aux_decl_543 (fun t => a t) β r - m β| ≤ K * aux_decl_543 (fun t v => √(aux_sym_2369 w t) * ‖v‖) β r) := by
      refine Eventually.and (Ioo_mem_nhdsGT (hρ β)) ?_
      by_cases hβ : β ∈ S.insertNone
      · exact (hm β hβ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hβ
    obtain ⟨r, ⟨⟨h0, h1⟩, h3⟩, h2⟩ :=
      (aux_sym_398.and_frequently (h_step_41842 S (aux_sym_2369 w) β ε' hcont h_step_51591 hint hε')).exists
    exact ⟨r, h0, h1, h2, h3⟩
  choose r hr0 h_step_37628 h_step_1320 hrm using h_step_43947
  have h_step_54523 : ∀ b ∈ S, ‖b‖ + r (some b) < (r none)⁻¹ ∧
      ∀ b' ∈ S, b' ≠ b → r (some b) + r (some b') < ‖b' - b‖ := by
    intro b hb
    have aux_sym_9763 : r (some b) < η := h_step_37628 (some b)
    refine ⟨?_, fun b' hb' aux_sym_8036 => ?_⟩
    · have hn : r none < (∑ b ∈ S, ‖b‖ + 2)⁻¹ := h_step_37628 none
      have hn' : ∑ b ∈ S, ‖b‖ + 2 < (r none)⁻¹ := (lt_inv_comm₀ (hr0 none) hR).1 hn
      have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hb
      linarith
    · have h_step_46059 : r (some b') < η := h_step_37628 (some b')
      have := hsep b hb b' hb' aux_sym_8036
      linarith
  obtain ⟨h_step_44098, h_step_25293⟩ := h_step_40221 S a r ha hr0 h_step_54523
  have hUS : ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht aux_sym_1270 =>
    ht.2 (mem_iUnion₂.2 ⟨t, aux_sym_1270, mem_ball_self (hr0 _)⟩)
  have h_step_14736 : MeasurableSet (ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have hsum : |∑ β ∈ S.insertNone, aux_decl_543 (fun t => a t) β (r β)| ≤ 2 * δ := by
    have h1 : |∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), complexDerivDef_37 a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), |complexDerivDef_37 a t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (complexDerivDef_37 a)
    have h2 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), 2 * Real.pi * |complexDerivDef_37 a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), aux_sym_2369 w t :=
      setIntegral_mono_on (h_step_44098.abs.const_mul _) (hint.mono_set hUS) h_step_14736
        fun t ht => h_step_40068 t (hUS ht)
    have h3 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), aux_sym_2369 w t ≤
        ∫ t in (↑S)ᶜ, aux_sym_2369 w t :=
      setIntegral_mono_set hint ((ae_restrict_iff' hSo.measurableSet).2
        (Eventually.of_forall h_step_51591)) hUS.eventuallyLE
    rw [integral_const_mul] at h2
    rw [h_step_25293, abs_neg] at h1
    have hpi := Real.pi_pos
    nlinarith
  have h_step_12338 : ∀ β ∈ S.insertNone, |m β - aux_decl_543 (fun t => a t) β (r β)| ≤ |K| * ε' := by
    intro β hβ
    have h0 := norm_le_of_complex_option_lem_2 (aux_sym_2369 w) β (r β)
    rw [abs_sub_comm]
    calc _ ≤ K * aux_decl_543 (fun t v => √(aux_sym_2369 w t) * ‖v‖) β (r β) := hrm β hβ
      _ ≤ |K| * aux_decl_543 (fun t v => √(aux_sym_2369 w t) * ‖v‖) β (r β) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * ε' := mul_le_mul_of_nonneg_left (h_step_1320 β) (abs_nonneg K)
  have hdiff : |∑ β ∈ S.insertNone, m β - ∑ β ∈ S.insertNone, aux_decl_543 (fun t => a t) β (r β)| ≤
      S.insertNone.card * (|K| * ε') := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ β ∈ S.insertNone, |m β - aux_decl_543 (fun t => a t) β (r β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β ∈ S.insertNone, |K| * ε' := Finset.sum_le_sum h_step_12338
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub := abs_sub_abs_le_abs_sub (∑ β ∈ S.insertNone, m β)
    (∑ β ∈ S.insertNone, aux_decl_543 (fun t => a t) β (r β))
  have h_step_43112 : 0 ≤ |K| * ε' := by positivity
  nlinarith

end aux_sym_5167.aux_sym_7962.Order
