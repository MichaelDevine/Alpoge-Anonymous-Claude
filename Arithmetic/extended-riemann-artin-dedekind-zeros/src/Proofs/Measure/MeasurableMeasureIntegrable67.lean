module
public import Proofs.Measure.MeasurableMeasureIntegralEq44

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a aux_sym_6518 B top : ℝ}

private theorem integrable_of_measurable_lem_11 {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem measurable_lem_70 : Measurable auxDef_2503 := by
  unfold auxDef_2503
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem measurable_lem_96 {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integral_eq_lem_47 {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, auxDef_2503 (ν / c) = c * integralDef_11 (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := auxDef_2503) hc.ne', zero_div, smul_eq_mul]
  rfl

structure MeasurableStruct (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  fld_215 : 1 / 2 ≤ r
  r_le : r ≤ 2
  fld_777 : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  aux_sym_1966 : ∀ μ, j₀ ≤ μ → F μ ≤ m
  fld_2988 : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  fld_2698 : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  fld_2263 : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  measurable_fld_3 : Measurable F
  fld_73 : Antitone t
  fld_1540 : ∀ μ, 0 ≤ t μ
  aux_sym_3801 : ∀ μ, t μ ≤ n
  fld_1513 : ∀ μ, top ≤ μ → t μ = 0
  fld_445 : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  fld_2386 : 0 < j₀
  fld_379 : j₀ ≤ r * a
  fld_1398 : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem aux_lem_16295 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : MeasurableStruct r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have h_step_31603 : 0 < vr := lt_of_lt_of_le one_pos h.fld_1398
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.fld_1513 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' h_step_31603.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.fld_777 _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.fld_1513 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' h_step_31603.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.fld_777 _ h'')]
      exact h.fld_2263 (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.fld_1540 (vr * μ)]) (h.fld_777 _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.fld_777 _ le_rfl)
        _ ≤ μ' * F μ' := h.fld_2263 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.fld_73 (mul_le_mul_of_nonneg_left hle h_step_31603.le)
    linarith

theorem aux_le_lem_9106 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : MeasurableStruct r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, h_step_21050⟩ := hμ
  have h_step_14620 : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.fld_445 _ ⟨hj, h_step_21050⟩
    · rw [max_eq_right hj]
      exact le_trans (h.fld_445 _ ⟨le_rfl, h.fld_379⟩) (h.fld_73 hj)
  have htv : t (vr * μ) ≤ t μ := h.fld_73 (le_mul_of_one_le_left hμ0.le h.fld_1398)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem aux_le_lem_7430 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : MeasurableStruct r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.fld_777 _ hmax
  have h_step_43617 : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.fld_1540 (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_step_43617 hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.aux_sym_1966 _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_step_43617 hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.fld_2988 _ hmax

theorem card_sum_le_lem_69 (h : ∀ α, MeasurableStruct (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (h_step_30784 : 0 ≤ aux_sym_6518) (h_step_17927 : aux_sym_6518 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * aux_sym_6518 + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * aux_sym_6518 * (auxDef_2503 (μ / w) - auxDef_2503 (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have aux_sym_1391 : 0 < j₀ := (h α₀).fld_2386
  have h_step_31603 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).fld_1398
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).fld_215
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have aux_sym_6804 : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have h_step_55572 : 0 ≤ S * aux_sym_6518 := mul_nonneg hS0 h_step_30784
  have h_step_1144 : S * aux_sym_6518 * (12 * (j₀ / w)) ≤ 12 * S := by
    have : aux_sym_6518 * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact h_step_17927
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have h_step_48854 : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ h_step_48854.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).fld_2698 _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).fld_215]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h_step_14789 := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * aux_sym_6518 * auxDef_2503 (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).aux_sym_3801 _) (hr0 α).le
      have hG := aux_le_lem_9647 (div_pos (mul_pos h_step_31603 hμ) hw)
      have aux_sym_10106 : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * aux_sym_6518 * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * aux_sym_6518 * (6 * (vr * μ / w)) ≤ S * aux_sym_6518 * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * aux_sym_6518 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := h_step_1144
      have h_step_21241 := mul_le_mul_of_nonneg_left hG h_step_55572
      linarith
  have hG' : S * aux_sym_6518 * auxDef_2503 (μ / w) - 12 * S ≤ S * aux_sym_6518 * auxDef_2503 (μ' / w) := by
    by_cases aux_sym_514 : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left aux_sym_514]
      linarith
    · push_neg at aux_sym_514
      rw [hμ', max_eq_right aux_sym_514.le]
      have aux_sym_4939 := aux_le_lem_9647 (div_pos (mul_pos two_pos aux_sym_1391) hw)
      have aux_sym_7803 := aux_le_lem_7961 (div_pos hμ hw)
      have h_step_21241 := mul_le_mul_of_nonneg_left aux_sym_4939 h_step_55572
      have h_step_256 := mul_le_mul_of_nonneg_left aux_sym_7803 h_step_55572
      have h_step_42554 : S * aux_sym_6518 * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * aux_sym_6518 * (6 * (2 * j₀ / w)) = S * aux_sym_6518 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := h_step_1144
      linarith
  nlinarith

theorem integral_card_le_lem_3 (h : ∀ α, MeasurableStruct (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (h_step_30784 : 0 ≤ aux_sym_6518) (h_step_17927 : aux_sym_6518 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * aux_sym_6518 + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * aux_sym_6518 * a * (integralDef_11 (m ^ 2 / P) / m ^ 2 -
        integralDef_11 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have h_step_31603 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).fld_1398
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).fld_215
  have ha0 : 0 < a := by rw [ha]; positivity
  have aux_sym_989 : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have h_step_55572 : 0 ≤ (∑ α, r α) * aux_sym_6518 := mul_nonneg hS0 h_step_30784
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le aux_sym_989.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((measurable_lem_96 (h α).measurable_fld_3 (h α).fld_73 j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine integrable_of_measurable_lem_11 (C := r α * m) (hgm α) fun ν hν => ?_
    have h_step_52044 : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := aux_le_lem_7430 (h α) h_step_52044
    have aux_sym_2439 : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 h_step_52044.le
    have aux_sym_1386 : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ h_step_52044]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le aux_sym_2439)]
    exact mul_le_mul_of_nonneg_left aux_sym_1386 (hr0 α).le
  have aux_sym_4670 : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |auxDef_2503 (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (aux_le_lem_8137 hpos)]
    exact aux_le_lem_7961 hpos
  have h_step_28050 : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => auxDef_2503 (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le aux_sym_989.le).2
      (integrable_of_measurable_lem_11 (measurable_lem_70.comp
        ((measurable_const.mul measurable_id).div_const w)) (aux_sym_4670 k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * aux_sym_6518 * (auxDef_2503 (1 * ν / w) - auxDef_2503 (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have h_step_26368 : IntervalIntegrable L volume 0 (a / P) :=
    (((h_step_28050 1 one_pos).sub (h_step_28050 vr h_step_31603)).const_mul _).sub intervalIntegrable_const
  have h_step_5315 : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * aux_sym_6518 * (w * integralDef_11 (a / P / w) -
      (w / vr) * integralDef_11 (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((h_step_28050 1 one_pos).sub (h_step_28050 vr h_step_31603)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h_step_28050 1 one_pos) (h_step_28050 vr h_step_31603), intervalIntegral.integral_const]
    simp only [e1, e2, integral_eq_lem_47 hw, integral_eq_lem_47 (div_pos hw h_step_31603),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le aux_sym_989.le).1 h_step_26368)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := card_sum_le_lem_69 h hw h_step_30784 h_step_17927 hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le aux_sym_989.le, h_step_5315, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have aux_sym_7858 : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have aux_sym_755 : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [aux_sym_7858, aux_sym_755] at hmono
  have aux_sym_6595 : (∑ α, r α) * aux_sym_6518 * a * (integralDef_11 (m ^ 2 / P) / m ^ 2 -
        integralDef_11 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * aux_sym_6518 * (w * integralDef_11 (m ^ 2 / P) -
        (w / vr) * integralDef_11 (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [aux_sym_6595]
  exact hmono

end aux_sym_9833
