module
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart19

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a inf_place_fld_8 B top : ℝ}

private theorem integrable_prop_of_measurable_abs_lem_12 {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem measurable_eq_lem_106 : Measurable convexMeasureDef_168 := by
  unfold convexMeasureDef_168
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem measurable_prop_lem_40 {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integral_eq_lem_178 {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, convexMeasureDef_168 (ν / c) = c * integralDef_44 (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := convexMeasureDef_168) hc.ne', zero_div, smul_eq_mul]
  rfl

structure MeasurableMonoStruct (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  prop_fld_190 : 1 / 2 ≤ r
  r_le : r ≤ 2
  prop_fld_554 : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  matrix_linear_iff_lem_222 : ∀ μ, j₀ ≤ μ → F μ ≤ m
  prop_fld_2396 : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  prop_fld_2164 : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  mono_eq_fld : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  measurable_fld_4 : Measurable F
  val_fld_176 : Antitone t
  prop_fld_1208 : ∀ μ, 0 ≤ t μ
  matrix_linear_le_lem_810 : ∀ μ, t μ ≤ n
  prop_fld_1186 : ∀ μ, top ≤ μ → t μ = 0
  prop_fld_344 : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  val_fld_5414 : 0 < j₀
  prop_fld_282 : j₀ ≤ r * a
  prop_fld_1096 : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem mono_prop_lem_18 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : MeasurableMonoStruct r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have h_lt_hyp_1278 : 0 < vr := lt_of_lt_of_le one_pos h.prop_fld_1096
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.prop_fld_1186 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' h_lt_hyp_1278.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.prop_fld_554 _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.prop_fld_1186 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' h_lt_hyp_1278.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.prop_fld_554 _ h'')]
      exact h.mono_eq_fld (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.prop_fld_1208 (vr * μ)]) (h.prop_fld_554 _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.prop_fld_554 _ le_rfl)
        _ ≤ μ' * F μ' := h.mono_eq_fld (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.val_fld_176 (mul_le_mul_of_nonneg_left hle h_lt_hyp_1278.le)
    linarith

theorem convex_measure_le_lem_3742 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : MeasurableMonoStruct r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, h_step_hyp_23764⟩ := hμ
  have h_has_deriv_hyp_4 : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.prop_fld_344 _ ⟨hj, h_step_hyp_23764⟩
    · rw [max_eq_right hj]
      exact le_trans (h.prop_fld_344 _ ⟨le_rfl, h.prop_fld_282⟩) (h.val_fld_176 hj)
  have htv : t (vr * μ) ≤ t μ := h.val_fld_176 (le_mul_of_one_le_left hμ0.le h.prop_fld_1096)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem convex_measure_le_lem_3062 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : MeasurableMonoStruct r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.prop_fld_554 _ hmax
  have h_eq_hyp_7606 : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.prop_fld_1208 (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_eq_hyp_7606 hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.matrix_linear_iff_lem_222 _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_eq_hyp_7606 hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.prop_fld_2396 _ hmax

theorem convex_measure_prop_of_card_sum_lem_8 (h : ∀ α, MeasurableMonoStruct (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (h_le_hyp_8596 : 0 ≤ inf_place_fld_8) (h_le_hyp_4988 : inf_place_fld_8 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * inf_place_fld_8 + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * inf_place_fld_8 * (convexMeasureDef_168 (μ / w) - convexMeasureDef_168 (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have prop_fld_236 : 0 < j₀ := (h α₀).val_fld_5414
  have h_lt_hyp_1278 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).prop_fld_1096
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).prop_fld_190
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have val_fld_4070 : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have h_mem_hyp_4330 : 0 ≤ S * inf_place_fld_8 := mul_nonneg hS0 h_le_hyp_8596
  have h_coeff_eq_zero_hyp : S * inf_place_fld_8 * (12 * (j₀ / w)) ≤ 12 * S := by
    have : inf_place_fld_8 * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact h_le_hyp_4988
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have h_lt_hyp_2026 : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ h_lt_hyp_2026.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).prop_fld_2164 _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).prop_fld_190]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h_eq_hyp_2576 := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * inf_place_fld_8 * convexMeasureDef_168 (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).matrix_linear_le_lem_810 _) (hr0 α).le
      have hG := abs_le_lem_2224 (div_pos (mul_pos h_lt_hyp_1278 hμ) hw)
      have core_arithmetic_eq_lem_23628 : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * inf_place_fld_8 * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * inf_place_fld_8 * (6 * (vr * μ / w)) ≤ S * inf_place_fld_8 * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * inf_place_fld_8 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := h_coeff_eq_zero_hyp
      have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left hG h_mem_hyp_4330
      linarith
  have hG' : S * inf_place_fld_8 * convexMeasureDef_168 (μ / w) - 12 * S ≤ S * inf_place_fld_8 * convexMeasureDef_168 (μ' / w) := by
    by_cases norm_le_lem_26 : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left norm_le_lem_26]
      linarith
    · push_neg at norm_le_lem_26
      rw [hμ', max_eq_right norm_le_lem_26.le]
      have val_fld_2938 := abs_le_lem_2224 (div_pos (mul_pos two_pos prop_fld_236) hw)
      have val_fld_4718 := mono_abs_le_lem_26 (div_pos hμ hw)
      have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left val_fld_2938 h_mem_hyp_4330
      have h_eq_hyp_32 := mul_le_mul_of_nonneg_left val_fld_4718 h_mem_hyp_4330
      have h_step_hyp_48100 : S * inf_place_fld_8 * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * inf_place_fld_8 * (6 * (2 * j₀ / w)) = S * inf_place_fld_8 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := h_coeff_eq_zero_hyp
      linarith
  nlinarith

theorem convex_measure_prop_of_card_sum_lem_2 (h : ∀ α, MeasurableMonoStruct (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (h_le_hyp_8596 : 0 ≤ inf_place_fld_8) (h_le_hyp_4988 : inf_place_fld_8 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * inf_place_fld_8 + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * inf_place_fld_8 * a * (integralDef_44 (m ^ 2 / P) / m ^ 2 -
        integralDef_44 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have h_lt_hyp_1278 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).prop_fld_1096
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).prop_fld_190
  have ha0 : 0 < a := by rw [ha]; positivity
  have polynomial_rings_eq_lem_496 : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have h_mem_hyp_4330 : 0 ≤ (∑ α, r α) * inf_place_fld_8 := mul_nonneg hS0 h_le_hyp_8596
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le polynomial_rings_eq_lem_496.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((measurable_prop_lem_40 (h α).measurable_fld_4 (h α).val_fld_176 j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine integrable_prop_of_measurable_abs_lem_12 (C := r α * m) (hgm α) fun ν hν => ?_
    have h_lt_hyp_2136 : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := convex_measure_le_lem_3062 (h α) h_lt_hyp_2136
    have polynomial_rings_eq_lem_1442 : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 h_lt_hyp_2136.le
    have polynomial_rings_eq_lem_774 : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ h_lt_hyp_2136]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le polynomial_rings_eq_lem_1442)]
    exact mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_774 (hr0 α).le
  have val_fld_2790 : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |convexMeasureDef_168 (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (core_arithmetic_le_lem_5242 hpos)]
    exact mono_abs_le_lem_26 hpos
  have h_step_hyp_31806 : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => convexMeasureDef_168 (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le polynomial_rings_eq_lem_496.le).2
      (integrable_prop_of_measurable_abs_lem_12 (measurable_eq_lem_106.comp
        ((measurable_const.mul measurable_id).div_const w)) (val_fld_2790 k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * inf_place_fld_8 * (convexMeasureDef_168 (1 * ν / w) - convexMeasureDef_168 (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have h_eq_hyp_4546 : IntervalIntegrable L volume 0 (a / P) :=
    (((h_step_hyp_31806 1 one_pos).sub (h_step_hyp_31806 vr h_lt_hyp_1278)).const_mul _).sub intervalIntegrable_const
  have h_step_hyp_6092 : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * inf_place_fld_8 * (w * integralDef_44 (a / P / w) -
      (w / vr) * integralDef_44 (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((h_step_hyp_31806 1 one_pos).sub (h_step_hyp_31806 vr h_lt_hyp_1278)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h_step_hyp_31806 1 one_pos) (h_step_hyp_31806 vr h_lt_hyp_1278), intervalIntegral.integral_const]
    simp only [e1, e2, integral_eq_lem_178 hw, integral_eq_lem_178 (div_pos hw h_lt_hyp_1278),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le polynomial_rings_eq_lem_496.le).1 h_eq_hyp_4546)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := convex_measure_prop_of_card_sum_lem_8 h hw h_le_hyp_8596 h_le_hyp_4988 hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le polynomial_rings_eq_lem_496.le, h_step_hyp_6092, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have matrix_linear_eq_lem_9940 : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have matrix_linear_eq_lem_662 : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at hmono
  have matrix_linear_eq_lem_8308 : (∑ α, r α) * inf_place_fld_8 * a * (integralDef_44 (m ^ 2 / P) / m ^ 2 -
        integralDef_44 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * inf_place_fld_8 * (w * integralDef_44 (m ^ 2 / P) -
        (w / vr) * integralDef_44 (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [matrix_linear_eq_lem_8308]
  exact hmono

end AnalyticZeroFree
