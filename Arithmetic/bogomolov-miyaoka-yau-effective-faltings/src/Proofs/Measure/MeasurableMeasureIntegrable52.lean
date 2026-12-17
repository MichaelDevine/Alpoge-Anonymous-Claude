import Proofs.General.AuxLemmas772

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.aux_sym_7962.Order

private def complexDerivDef_15 (w : ℂ → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := (fderiv ℝ w t).comp (ContinuousLinearMap.mul ℝ ℂ (-I))

private theorem of_complex_lem_284 {U : Set ℂ} {w : ℂ → ℝ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (complexDerivDef_15 w) U :=
  (hw.fderiv_of_isOpen hU (by norm_num)).clm_comp contDiffOn_const

private theorem eq_of_complex_lem_732 {U : Set ℂ} {w : ℂ → ℝ} {t : ℂ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    (ht : t ∈ U) : complexDerivDef_37 (complexDerivDef_15 w) t = aux_sym_2369 w t := by
  have hD : DifferentiableAt ℝ (fderiv ℝ w) t :=
    ((hw.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero t ht).differentiableAt
      (hU.mem_nhds ht)
  set Φ := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (ContinuousLinearMap.mul ℝ ℂ (-I))
  have e : complexDerivDef_15 w = Φ ∘ fderiv ℝ w := rfl
  have hF : fderiv ℝ (complexDerivDef_15 w) t = Φ.comp (fderiv ℝ (fderiv ℝ w) t) := by
    rw [e]
    exact (Φ.hasFDerivAt.comp t hD.hasFDerivAt).fderiv
  simp [complexDerivDef_37, aux_sym_2369, hF, Φ]

private theorem deriv_eq_of_complex_lem (w : ℂ → ℝ) :
    aux_decl_543 (fun t => complexDerivDef_15 w t) = aux_decl_543 (fun t v => fderiv ℝ w t (-I * v)) := by
  congr 1

private theorem measurable_dist_mem_of_complex_lem (S : Finset ℂ) (r : Option ℂ → ℝ) :
    MeasurableSet (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
  measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)

private theorem dist_i_union_mem_of_complex_lem {S : Finset ℂ} {r : Option ℂ → ℝ} (hr : ∀ β, 0 < r β) :
    ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht aux_sym_1270 =>
  ht.2 (mem_iUnion₂.2 ⟨t, aux_sym_1270, mem_ball_self (hr _)⟩)

private theorem eventually_nhds_le_of_complex_lem_3 {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C)
    {b : ℂ} (hb : b ∈ S) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, w (aux_decl_240 (some b) r θ) ≤ 2 * a b * Real.log r + C' := by
  obtain ⟨ρ, h_step_42511, hρ⟩ : ∃ ρ : ℝ, (∀ b' ∈ S.erase b, ρ < ‖b' - b‖) ∧ 0 < ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b' ∈ S.erase b, ρ < ‖b' - b‖ := by
      refine (Filter.eventually_all_finset _).2 fun b' hb' => ?_
      have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb'))
      exact nhdsWithin_le_nhds (eventually_lt_nhds this)
    exact (h1.and self_mem_nhdsWithin).exists
  set g : ℂ → ℝ := fun t => ∑ b' ∈ S.erase b, a b' * Real.log (‖t - b'‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2)
  have aux_sym_8036 : ∀ t ∈ closedBall b ρ, ∀ b' ∈ S.erase b, t - b' ≠ 0 := by
    intro t ht b' hb' h
    rw [sub_eq_zero] at h
    subst h
    have := h_step_42511 t hb'
    rw [mem_closedBall, dist_eq_norm] at ht
    linarith
  have hg : ContinuousOn g (closedBall b ρ) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun b' hb' => ?_) ?_
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t ht => ?_)
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (aux_sym_8036 t ht b' hb'))
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t _ => ?_)
      positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall b ρ).exists_bound_of_continuousOn hg
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  obtain ⟨hr0, h_step_37628⟩ := hr
  have h_step_7790 : aux_decl_240 (some b) r θ = circleMap b r θ := rfl
  rw [h_step_7790]
  set t := circleMap b r θ
  have aux_sym_8993 : ‖t - b‖ = r := by
    simp [t, circleMap_sub_center, abs_of_pos hr0]
  have htS : t ∉ S := by
    intro htS
    by_cases h : t = b
    · rw [h, sub_self, norm_zero] at aux_sym_8993
      linarith
    · have := h_step_42511 t (Finset.mem_erase.2 ⟨h, htS⟩)
      linarith
  have h1 := hw t htS
  rw [← Finset.add_sum_erase S _ hb, aux_sym_8993, Real.log_pow] at h1
  have h2 : g t ≤ C₀ := by
    have := hC₀ t (by rw [mem_closedBall, dist_eq_norm, aux_sym_8993]; exact h_step_37628.le)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  simp only [g] at h2
  push_cast at h1
  nlinarith [h1, h2]

private theorem norm_log_eq_of_complex_lem_5 {u c : ℂ} (hu : u ≠ 0) (hc : 1 - c * u ≠ 0) :
    Real.log (‖u⁻¹ - c‖ ^ 2) = Real.log (‖1 - c * u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have e : u⁻¹ - c = (1 - c * u) * u⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [e, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
    (pow_ne_zero _ (norm_ne_zero_iff.2 (inv_ne_zero hu))), norm_inv, inv_pow, Real.log_inv]
  simp only [Real.log_pow]
  push_cast; ring

private theorem norm_log_eq_of_complex_lem {u : ℂ} (hu : u ≠ 0) :
    Real.log (1 + ‖u⁻¹‖ ^ 2) = Real.log (1 + ‖u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have e : 1 + ‖u⁻¹‖ ^ 2 = (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2)⁻¹ := by
    rw [norm_inv]; field_simp; ring
  rw [e, Real.log_mul (by positivity) (inv_ne_zero (pow_ne_zero _ hn)), Real.log_inv, Real.log_pow]
  push_cast; ring

private theorem eventually_nhds_le_of_complex_lem_7 {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      w (aux_decl_240 none r θ) ≤ 2 * -(δ + ∑ b ∈ S, a b) * Real.log r + C' := by
  set ρ : ℝ := 1 / (1 + ∑ b ∈ S, ‖b‖) with h_step_44124
  have hsum : 0 ≤ ∑ b ∈ S, ‖b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρ : 0 < ρ := by positivity
  have h_step_41736 : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → ‖b * u‖ < 1 := by
    intro b hb u hu
    have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun b => ‖b‖) (fun _ _ => norm_nonneg _) hb
    rw [norm_mul]
    calc ‖b‖ * ‖u‖ ≤ ‖b‖ * ρ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ < 1 := by
        rw [h_step_44124, mul_one_div, div_lt_one (by positivity)]; linarith
  have aux_sym_8036 : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → 1 - b * u ≠ 0 := by
    intro b hb u hu h0
    have h1 := h_step_41736 b hb u hu
    have h2 : b * u = 1 := by linear_combination -h0
    rw [h2] at h1
    simp at h1
  set g : ℂ → ℝ := fun u => ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) + δ * Real.log (1 + ‖u‖ ^ 2) with hg
  have aux_sym_8786 : ContinuousOn g (closedBall 0 ρ) := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro b hb
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u hu
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (aux_sym_8036 b hb u (mem_closedBall_zero_iff.1 hu)))
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u _; positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn aux_sym_8786
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  set u := circleMap 0 r θ with hu
  have aux_sym_9599 : ‖u‖ = r := by simp [hu, abs_of_pos hr.1]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, aux_sym_9599]; exact hr.1.ne'
  have h_step_41171 : ‖u‖ ≤ ρ := aux_sym_9599 ▸ hr.2.le
  have h_step_7790 : aux_decl_240 none r θ = u⁻¹ := rfl
  have htS : u⁻¹ ∉ S := by
    intro h
    apply aux_sym_8036 _ h u h_step_41171
    rw [inv_mul_cancel₀ hu0, sub_self]
  have key := hw _ htS
  have h_step_29117 : ∑ b ∈ S, a b * Real.log (‖u⁻¹ - b‖ ^ 2) =
      ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) - (∑ b ∈ S, a b) * (2 * Real.log ‖u‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [norm_log_eq_of_complex_lem_5 hu0 (aux_sym_8036 b hb u h_step_41171)]; ring
  rw [h_step_7790]
  rw [h_step_29117, norm_log_eq_of_complex_lem hu0, aux_sym_9599] at key
  have hb := hC₀ u (mem_closedBall_zero_iff.2 h_step_41171)
  rw [Real.norm_eq_abs] at hb
  have hbound : g u ≤ C₀ := (le_abs_self _).trans hb
  simp only [hg] at hbound
  rw [aux_sym_9599] at hbound
  linarith

private theorem complex_norm_lt_of_finset_lem (S : Finset ℂ) : ∃ ρ > 0, ∀ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) →
    ∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b ∈ S, ‖b‖ + ρ < ρ⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → 2 * ρ < ‖b' - b‖ := by
    rw [Filter.eventually_all_finset]
    intro b _
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos, tendsto_inv_nhdsGT_zero.eventually_gt_atTop (‖b‖ + 1)]
        with ρ hρ h_step_39170
      linarith [hρ.2]
    · rw [Filter.eventually_all_finset]
      intro b' _
      by_cases h_step_51704 : b' = b
      · exact Eventually.of_forall fun _ h => absurd h_step_51704 h
      · have hpos : 0 < ‖b' - b‖ / 2 := by
          have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 h_step_51704)
          positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
        linarith [hρ.2]
  obtain ⟨ρ, hρ, h_step_4685⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨ρ, h_step_4685, fun r hr b hb => ⟨?_, fun b' hb' aux_sym_8036 => ?_⟩⟩
  · have : ρ⁻¹ < (r none)⁻¹ := (inv_lt_inv₀ h_step_4685 (hr none).1).2 (hr none).2
    linarith [(hρ b hb).1, (hr b).2]
  · linarith [(hρ b hb).2 b' hb' aux_sym_8036, (hr b).2, (hr b').2]

private theorem integrable_integral_le_of_finset_lem (hG : integrableIntegralComplexDef_2) (hE : complexDerivEventuallyDef_2) {S : Finset ℂ} {w : ℂ → ℝ} {δ : ℝ}
    (h : complexNormLogDef_7 S w δ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) ∧
      IntegrableOn (aux_sym_2369 w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), aux_sym_2369 w t ≤ 4 * Real.pi * δ + ε := by
  obtain ⟨aux_sym_5848, -, a, C, hw⟩ := h
  have hS : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hw1 : ContDiffOn ℝ 1 w (↑S)ᶜ := aux_sym_5848.of_le (by norm_num)
  obtain ⟨ρ₀, h_step_8417, hsep⟩ := complex_norm_lt_of_finset_lem S
  set ε' := ε / (S.card + 1) with hε'
  have h_step_29861 : 0 < ε' := by positivity
  have h_step_44265 : 0 < min ρ ρ₀ := lt_min hρ h_step_8417
  set α : Option ℂ → ℝ := fun β => β.elim (-(δ + ∑ b ∈ S, a b)) a with hα
  have key : ∀ β : Option ℂ, ∃ s, 0 < s ∧ s < min ρ ρ₀ ∧
      (β ∈ S.insertNone → 4 * Real.pi * α β - ε' ≤ aux_decl_543 (fun t => complexDerivDef_15 w t) β s) := by
    intro β
    by_cases hβ : β ∈ S.insertNone
    · obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          w (aux_decl_240 β r θ) ≤ 2 * α β * Real.log r + C' := by
        cases β with
        | none => exact eventually_nhds_le_of_complex_lem_7 hw
        | some b => exact eventually_nhds_le_of_complex_lem_3 hw (by simpa using hβ)
      have hf := hE S w β (α β) C' ε' hw1 h_step_29861 hC'
      obtain ⟨s, hs, h_step_52889⟩ := (hf.and_eventually (Ioo_mem_nhdsGT h_step_44265)).exists
      exact ⟨s, h_step_52889.1, h_step_52889.2, fun _ => by rw [deriv_eq_of_complex_lem]; exact hs⟩
    · exact ⟨min ρ ρ₀ / 2, by positivity, by linarith, fun h => absurd h hβ⟩
  choose r hr0 h_step_37628 h_step_11615 using key
  have h_step_54826 := hsep r fun β => ⟨hr0 β, (h_step_37628 β).trans_le (min_le_right _ _)⟩
  obtain ⟨hint, heq⟩ := hG S (complexDerivDef_15 w) r (of_complex_lem_284 hS aux_sym_5848) hr0 h_step_54826
  have h_step_54194 : EqOn (complexDerivDef_37 (complexDerivDef_15 w)) (aux_sym_2369 w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    fun t ht => eq_of_complex_lem_732 hS aux_sym_5848 (dist_i_union_mem_of_complex_lem hr0 ht)
  refine ⟨r, fun β => ⟨hr0 β, (h_step_37628 β).trans_le (min_le_left _ _)⟩,
    hint.congr_fun h_step_54194 (measurable_dist_mem_of_complex_lem S r), ?_⟩
  rw [← setIntegral_congr_fun (measurable_dist_mem_of_complex_lem S r) h_step_54194, heq]
  have hsum := Finset.sum_le_sum h_step_11615
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_insertNone, Finset.sum_insertNone] at hsum
  simp only [hα, Option.elim_none, Option.elim_some, Finset.sum_const, nsmul_eq_mul] at hsum
  have hε : (S.card : ℝ) * ε' + ε' = ε := by
    rw [hε']; field_simp
  linarith

theorem AuxNs5478 : auxDef_7350 := by
  intro hG hE S w δ h
  have h_step_19773 : MeasurableSet ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl.measurableSet
  have hnn : ∀ t ∈ (↑S : Set ℂ)ᶜ, 0 ≤ aux_sym_2369 w t := fun t ht => h.2.1 t ht
  have hmeas : Measurable (aux_sym_2369 w) := by
    have h1 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L 1 1 := by fun_prop
    have h2 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L I I := by fun_prop
    exact (h1.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w))).add
      (h2.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w)))
  have hδ : 0 ≤ 4 * Real.pi * δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, -, hle⟩ := integrable_integral_le_of_finset_lem hG hE h hε one_pos
    have : 0 ≤ ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), aux_sym_2369 w t :=
      setIntegral_nonneg (measurable_dist_mem_of_complex_lem S r)
        fun t ht => hnn t (dist_i_union_mem_of_complex_lem (fun β => (hr β).1) ht)
    linarith
  have hseq : ∀ n : ℕ, ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < 1 / ((n : ℝ) + 1)) ∧
      IntegrableOn (aux_sym_2369 w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), aux_sym_2369 w t ≤ 4 * Real.pi * δ + 1 / ((n : ℝ) + 1) :=
    fun n => integrable_integral_le_of_finset_lem hG hE h (by positivity) (by positivity)
  choose r hr hint hle using hseq
  set R : ℕ → Set ℂ := fun n => ball 0 (r n none)⁻¹ \ ⋃ b ∈ S, ball b (r n b) with hR
  set F : ℂ → ENNReal := fun t => ENNReal.ofReal (aux_sym_2369 w t) with hF
  have hsub : ∀ n, R n ⊆ (↑S)ᶜ := fun n => dist_i_union_mem_of_complex_lem fun β => (hr n β).1
  have h_step_41736 : ∀ c > 0, ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c := fun c hc =>
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)
  have aux_sym_398 : ∀ t ∈ (↑S : Set ℂ)ᶜ, ∀ᶠ n in atTop, t ∈ R n := by
    intro t ht
    have hb : ∀ᶠ n in atTop, ∀ b ∈ S, r n (some b) < ‖t - b‖ := by
      rw [Filter.eventually_all_finset]
      intro b hb
      have : 0 < ‖t - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hb))
      filter_upwards [h_step_41736 _ this] with n hn
      exact (hr n _).2.trans hn
    filter_upwards [hb, h_step_41736 (1 / (‖t‖ + 1)) (by positivity)] with n hn hn'
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h0 := (hr n none).1
      have h1 : r n none < (‖t‖ + 1)⁻¹ := by simpa [one_div] using (hr n none).2.trans hn'
      have h2 : ‖t‖ + 1 < (r n none)⁻¹ := (lt_inv_comm₀ (by positivity) h0).2 h1
      linarith
    · simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      exact fun b hb => (hn b hb).le
  have h_step_55144 : ∫⁻ t in (↑S)ᶜ, F t ≤ ENNReal.ofReal (4 * Real.pi * δ) := by
    calc ∫⁻ t in (↑S)ᶜ, F t ≤ ∫⁻ t in (↑S)ᶜ, liminf (fun n => (R n).indicator F t) atTop := by
          refine setLIntegral_mono' h_step_19773 fun t ht => ?_
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [aux_sym_398 t ht] with n hn
          rw [Set.indicator_of_mem hn]
      _ ≤ liminf (fun n => ∫⁻ t in (↑S)ᶜ, (R n).indicator F t) atTop :=
          lintegral_liminf_le fun n => (ENNReal.measurable_ofReal.comp hmeas).indicator
            (measurable_dist_mem_of_complex_lem S (r n))
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (4 * Real.pi * δ + 1 / ((n : ℝ) + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          calc ∫⁻ t in (↑S)ᶜ, (R n).indicator F t ≤ ∫⁻ t, (R n).indicator F t :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ t in R n, F t := lintegral_indicator (measurable_dist_mem_of_complex_lem S (r n)) _
            _ = ENNReal.ofReal (∫ t in R n, aux_sym_2369 w t) :=
                (ofReal_integral_eq_lintegral_ofReal (hint n)
                  ((ae_restrict_iff' (measurable_dist_mem_of_complex_lem S (r n))).2
                    (Eventually.of_forall fun t ht => hnn t (hsub n ht)))).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (4 * Real.pi * δ) := by
          refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
          simpa using (tendsto_const_nhds (x := 4 * Real.pi * δ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : 0 ≤ᵐ[volume.restrict (↑S : Set ℂ)ᶜ] aux_sym_2369 w :=
    (ae_restrict_iff' h_step_19773).2 (Eventually.of_forall hnn)
  have hint' : IntegrableOn (aux_sym_2369 w) (↑S)ᶜ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (h_step_55144.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hδ h_step_55144

end aux_sym_5167.aux_sym_7962.Order
