module

public import Proofs.Polynomial.PolyMatrixDet54
public import Proofs.Polynomial.PolyMatrixDet36
public import Proofs.Measure.MeasurableMeasureIntegrableLe66
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableLe63
public import Proofs.Measure.MeasureIntegralFilterEq11
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurePolyMatrixEq15
public import Proofs.Measure.MeasurePolySubmoduleLe
public import Proofs.Measure.MeasurePolyMatrix14

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.MeasurableMeasureNs54

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778.AuxNs942 aux_sym_10207.aux_sym_4778.AuxNs359

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem indicator_sum_eq_lem_2 {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) (θ x : ℝ) :
    auxDef_11551 κ b aux_sym_7579 θ x ^ 2 = ∑ i ∈ finsetDef_414 aux_sym_7579 b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - aux_sym_7579 - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨aux_sym_7172, hK⟩ := h_step_25814
  have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast hb
  have h_step_37033 : 2 * aux_sym_7579 / b = aux_sym_7172 := by rw [hK]; exact Nat.mul_div_cancel_left aux_sym_7172 (by omega)
  have h_step_11496 : (aux_sym_7172 : ℝ) * b = 2 * (aux_sym_7579 : ℝ) := by
    have : ((2 * aux_sym_7579 : ℕ) : ℝ) = ((b * aux_sym_7172 : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * aux_sym_7579 / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold finsetDef_414
  have h_step_32804 : Finset.Icc 1 aux_sym_7172 = Finset.Ico 1 (aux_sym_7172 + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, h_step_37033, h_step_32804, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + aux_sym_7579 + θ with hy
  set m : ℝ := min (max y 0) (2 * (aux_sym_7579 : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have h_step_53201 : m ≤ 2 * (aux_sym_7579 : ℝ) := min_le_right _ _
  have aux_sym_6142 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 aux_sym_989.le)
  have h_step_54400 : k ≤ aux_sym_7172 := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ aux_sym_7172 := by rw [div_le_iff₀ aux_sym_989]; linarith
    push_cast; linarith
  have h_step_23054 : auxDef_11551 κ b aux_sym_7579 θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range aux_sym_7172, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - aux_sym_7579 - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have aux_sym_9582 : t < aux_sym_7172 := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (aux_sym_7579 : ℝ) := by
      rw [← h_step_11496]
      have : ((1 + t : ℕ) : ℝ) ≤ aux_sym_7172 := by exact_mod_cast (by omega : 1 + t ≤ aux_sym_7172)
      exact mul_le_mul_of_nonneg_right this aux_sym_989.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - aux_sym_7579 - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - aux_sym_7579 - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - aux_sym_7579 - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - aux_sym_7579 - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ aux_sym_989]
        push_cast
        constructor <;> intro h <;> linarith
      have aux_sym_7858 : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, aux_sym_7858]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set aux_sym_3546 : ℕ := k.toNat with aux_sym_11025
  have h_step_35448 : (aux_sym_3546 : ℤ) = k := Int.toNat_of_nonneg aux_sym_6142
  have h_step_17873 : aux_sym_3546 ≤ aux_sym_7172 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ h_step_17873]
  have h1 : ∑ t ∈ Finset.range aux_sym_3546, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range aux_sym_3546, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico aux_sym_3546 aux_sym_7172, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) aux_sym_3546, h_step_23054]
  have : ((aux_sym_3546 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h_step_35448
  rw [this]
  push_cast
  ring

theorem aux_eq_lem_4799 {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ a : ℝ}
    (h0 : -κ * ((aux_sym_7579 : ℝ) + θ) ≤ a) (h1 : a < κ * ((aux_sym_7579 : ℝ) + b - θ)) :
    auxDef_10973 κ b aux_sym_7579 θ a = auxDef_11551 κ b aux_sym_7579 θ a := by
  obtain ⟨aux_sym_7172, hK⟩ := h_step_25814
  have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast hb
  have h_step_11496 : (b : ℝ) * aux_sym_7172 = 2 * (aux_sym_7579 : ℝ) := by
    have : ((2 * aux_sym_7579 : ℕ) : ℝ) = ((b * aux_sym_7172 : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold auxDef_10973 auxDef_11551
  set y : ℝ := a / κ + aux_sym_7579 + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((aux_sym_7579 : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (aux_sym_7579 : ℝ) + b := by
    have : a / κ < (aux_sym_7579 : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (aux_sym_7579 : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (aux_sym_7579 : ℝ) / b = aux_sym_7172 := by
      rw [← h_step_11496]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (aux_sym_7579 : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ aux_sym_989]
        push_cast
        linarith
      · rw [div_lt_iff₀ aux_sym_989]
        push_cast
        linarith
    rw [hfl]

theorem eq_of_matrix_det_lem_58 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    (htop : ∀ x ≤ -κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊤)
    (hbot : ∀ x > κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊥) (q : ℕ) :
    aux_sym_2804 (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q) ^ 2 = q * sumDef_67 aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) := by
  set x : aux_sym_6440 (M.Sub (Fin q)) := c.aux_sym_3864 g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (aux_sym_6440.aux_decl_825 x x) := (aux_sym_6440.aux_lem_8969 x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.aux_decl_3 := by unfold aux_sym_6440.aux_decl_3; infer_instance
  have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast hb
  have aux_sym_5024 : ∀ y, x.step y = (c.step y).aux_sym_3864 g q := fun y => AuxNs639.aux_sym_1662 _ _
  have hlo : -κ * ((aux_sym_7579 : ℝ) + θ) ≤ -κ * ((aux_sym_7579 : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((aux_sym_7579 : ℝ) + b - θ) > κ * ((aux_sym_7579 : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have aux_sym_8976 : x.aux_decl_3.real (Set.Iio (-κ * ((aux_sym_7579 : ℝ) + θ))) = 0 := by
    rw [aux_sym_6440.aux_eq_lem_10225, aux_sym_3844.aux_eq_lem_4150, aux_sym_5024, htop _ hlo, aux_sym_10033.AuxNs4727.aux_eq_lem_8157 _ hg, AuxNs4727.aux_eq_lem_12304, aux_sym_3844.aux_eq_lem_930,
      aux_sym_3844.aux_eq_lem_7075, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have h_step_30432 : x.aux_decl_3.real (Set.Ici (κ * ((aux_sym_7579 : ℝ) + b - θ))) = 0 := by
    rw [aux_sym_6440.aux_eq_lem_3850, aux_sym_3844.aux_eq_lem_4150, aux_sym_5024, hbot _ hhi, aux_sym_10033.AuxNs4727.aux_eq_lem_8157 _ hg, AuxNs4727.aux_eq_lem_12304, aux_sym_3844.aux_eq_zero_lem_1398,
      mul_zero]
  have h_step_30039 : x.aux_decl_3 (Set.Iio (-κ * ((aux_sym_7579 : ℝ) + θ)) ∪ Set.Ici (κ * ((aux_sym_7579 : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 aux_sym_8976)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 h_step_30432)
  have hnot : ∀ᵐ a ∂x.aux_decl_3, a ∉ Set.Iio (-κ * ((aux_sym_7579 : ℝ) + θ)) ∪ Set.Ici (κ * ((aux_sym_7579 : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using h_step_30039
  have hae : ∀ᵐ a ∂x.aux_decl_3, auxDef_10973 κ b aux_sym_7579 θ a ^ 2 = auxDef_11551 κ b aux_sym_7579 θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [aux_eq_lem_4799 hκ hb h_step_25814 ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (auxDef_10973 κ b aux_sym_7579 θ) := (aux_lem_11778 hκ b aux_sym_7579 θ).1.measurable
  rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6817, aux_sym_6440.AuxNs6457.aux_eq_lem_1199,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [indicator_sum_eq_lem_2 hκ hb h_step_25814 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold sumDef_67
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    aux_sym_6440.aux_eq_lem_3850, smul_eq_mul, mul_one, aux_sym_3844.aux_eq_lem_4150, aux_sym_5024, aux_sym_10033.AuxNs4727.aux_eq_lem_8157 _ hg]
  beta_reduce
  ring

end aux_sym_10207.aux_sym_4778.MeasurableMeasureNs54

namespace aux_sym_10207.aux_sym_4778.AuxNs359

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_491 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    (htop : ∀ x ≤ -κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊤)
    (hbot : ∀ x > κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (aux_sym_158 c g hg hκ b aux_sym_7579 θ q) (auxDef_6773 (0 : M.F) q) ≤
        √(q : ℝ) * (√(sumDef_67 aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (aux_sym_158 c g hg hκ b aux_sym_7579 θ q) (auxDef_6773 (0 : M.F) q) = aux_sym_2804 (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q) := by
    rw [dist_comm]
    exact dist_eq_lem_127 _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (aux_sym_10207.aux_sym_4778.MeasurableMeasureNs54.eq_of_matrix_det_lem_58 hM c hg hκ hb h_step_25814 hθ h_step_28844 htop hbot q).le)

end aux_sym_10207.aux_sym_4778.AuxNs359
