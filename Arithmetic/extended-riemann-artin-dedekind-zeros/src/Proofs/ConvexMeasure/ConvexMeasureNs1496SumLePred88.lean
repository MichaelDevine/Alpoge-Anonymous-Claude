module

public import Proofs.ConvexMeasure.FilterMatrixLinearNs1586

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1496

open AnalyticZeroFree PlacedTensorLiouville CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def IsSumLePred88 (g : CoreArithmeticNs2422) (m i₀ kl val_fld_1420 : ℕ) : AbsAbsStruct m := fun i j μ =>
  ∑ i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420),
    if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.absDef_114 i').indicator 1 μ else 0

theorem convex_measure_eq_lem_6942 (g : CoreArithmeticNs2422) {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) :
    IsSumZmodLePred g i₀ kl val_fld_1420 α = IsSumLePred88 g m i₀ kl val_fld_1420 α.2 := rfl

theorem log_lt_lem_50 (g : CoreArithmeticNs2422) {a b : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (a * g.η)) (g.β * Real.exp (b * g.η))) :
    ∃ i ∈ Finset.Ico a b, μ ∈ g.absDef_114 i := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have hq : 0 < μ / g.β := div_pos hμ0 hβ
  set x := Real.log (μ / g.β) / g.η with hx
  have h_le_hyp_5432 : x * g.η = Real.log (μ / g.β) := by rw [hx]; field_simp
  have hlo : (a : ℝ) < x := by
    have h3 : Real.exp (a * g.η) < μ / g.β := by
      rw [lt_div_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (a * g.η))]
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rw [Real.log_exp, ← h_le_hyp_5432] at h4
    exact lt_of_mul_lt_mul_right h4 hη.le
  have hhi : x ≤ b := by
    have h3 : μ / g.β ≤ Real.exp (b * g.η) := by
      rw [div_le_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (b * g.η))]
    have h4 := Real.log_le_log hq h3
    rw [Real.log_exp, ← h_le_hyp_5432] at h4
    exact le_of_mul_le_mul_right h4 hη
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg a) hlo
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
  refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    have ha : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hlo
    have hb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hhi
    omega
  · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hl : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hx0.le]
    have hu : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    unfold CoreArithmeticNs2422.absDef_114
    rw [hcast]
    constructor
    · have h4 : ((⌈x⌉₊ : ℝ) - 1) * g.η < Real.log (μ / g.β) := by
        rw [← h_le_hyp_5432]; exact mul_lt_mul_of_pos_right hl hη
      have h5 := Real.exp_lt_exp.mpr h4
      rw [Real.exp_log hq, lt_div_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp (((⌈x⌉₊ : ℝ) - 1) * g.η))]
    · have e : (⌈x⌉₊ : ℝ) - 1 + 1 = ⌈x⌉₊ := by ring
      rw [e]
      have h4 : Real.log (μ / g.β) ≤ (⌈x⌉₊ : ℝ) * g.η := by
        rw [← h_le_hyp_5432]; exact mul_le_mul_of_nonneg_right hu hη.le
      have h5 := Real.exp_le_exp.mpr h4
      rw [Real.exp_log hq, div_le_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp ((⌈x⌉₊ : ℝ) * g.η))]

theorem convex_measure_eq_lem_2076 (g : CoreArithmeticNs2422) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.absDef_114 i) (h' : μ ∈ g.absDef_114 i') : i = i' := by
  unfold CoreArithmeticNs2422.absDef_114 at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_eq_hyp_8490, h2'⟩ := h'
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have linear_recurrence_eq_lem_486 : Real.exp (i * g.η) < Real.exp ((i' + 1) * g.η) := by
    have := lt_of_lt_of_le h1 h2'
    exact lt_of_mul_lt_mul_left this hβ.le
  have linear_recurrence_eq_lem_500 : Real.exp (i' * g.η) < Real.exp ((i + 1) * g.η) := by
    have := lt_of_lt_of_le h_eq_hyp_8490 h2
    exact lt_of_mul_lt_mul_left this hβ.le
  rw [Real.exp_lt_exp] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have l1 : (i : ℝ) < i' + 1 := lt_of_mul_lt_mul_right linear_recurrence_eq_lem_486 hη.le
  have sqrtNormIntegralDef : (i' : ℝ) < i + 1 := lt_of_mul_lt_mul_right linear_recurrence_eq_lem_500 hη.le
  have m1 : i < i' + 1 := by exact_mod_cast l1
  have log_sum_prod_exists_lem : i' < i + 1 := by exact_mod_cast sqrtNormIntegralDef
  omega

theorem convex_measure_le_lem_620 (g : CoreArithmeticNs2422) {m i₀ kl val_fld_1420 i' : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hi' : i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)) (hμ : μ ∈ g.absDef_114 i')
    (hc : (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) : 1 ≤ IsSumLePred88 g m i₀ kl val_fld_1420 i j μ := by
  unfold IsSumLePred88
  have e : (if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.absDef_114 i').indicator 1 μ else 0 : ℝ≥0) = 1 := by
    rw [if_pos hc, Set.indicator_of_mem hμ, Pi.one_apply]
  refine le_of_eq_of_le e.symm ?_
  exact Finset.single_le_sum
    (f := fun i' => if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.absDef_114 i').indicator 1 μ else 0)
    (fun _ _ => zero_le) hi'

theorem convex_measure_le_of_exp_lem_6 (g : CoreArithmeticNs2422) {m i₀ kl val_fld_1420 : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp ((i₀ : ℕ) * g.η)) (g.β * Real.exp (((i₀ + val_fld_1420 : ℕ) : ℝ) * g.η)))
    (hij : (i : ℕ) + j < m) : 1 ≤ IsSumLePred88 g m i₀ kl val_fld_1420 i j μ := by
  obtain ⟨i', hi', hμ'⟩ := log_lt_lem_50 g hμ
  rw [Finset.mem_Ico] at hi'
  exact convex_measure_le_lem_620 g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inl ⟨hi'.1, hij⟩)

theorem convex_measure_le_of_exp_lem_18 (g : CoreArithmeticNs2422) {m i₀ kl val_fld_1420 : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp ((i₀ : ℕ) * g.η)))
    (hj : j < m) : 1 ≤ IsSumLePred88 g m i₀ kl val_fld_1420 i j μ := by
  obtain ⟨i', hi', hμ'⟩ := log_lt_lem_50 g hμ
  rw [Finset.mem_Ico] at hi'
  exact convex_measure_le_lem_620 g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inr ⟨hi'.2, hj⟩)

theorem convex_measure_eq_zero_lem_438 (g : CoreArithmeticNs2422) (m i₀ kl val_fld_1420 : ℕ) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    IsSumLePred88 g m i₀ kl val_fld_1420 i j μ = 0 ∨ IsSumLePred88 g m i₀ kl val_fld_1420 i j μ = 1 := by
  unfold IsSumLePred88
  by_cases h : ∃ i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i'
  · obtain ⟨i', hi', hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i' hi' (fun b _ hb => by
      have hnot : μ ∉ g.absDef_114 b := fun h_step_hyp_38966 => hb (convex_measure_eq_lem_2076 g h_step_hyp_38966 hμ)
      rw [Set.indicator_of_notMem hnot]
      split_ifs <;> rfl)]
    rw [Set.indicator_of_mem hμ, Pi.one_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    left
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Set.indicator_of_notMem (h b hb)]
    split_ifs <;> rfl

theorem abs_lt_lem_450 (g : CoreArithmeticNs2422) {m n : ℕ} (hmn : m ≤ n) (i₀ kl val_fld_1420 : ℕ) : IsConvexMeasureEqPred56 n (IsSumLePred88 g m i₀ kl val_fld_1420) := by
  intro i
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSumLePred88
    refine Finset.measurable_sum _ fun i' _ => ?_
    split_ifs
    · exact measurable_one.indicator measurableSet_Ioc
    · exact measurable_const
  · rcases convex_measure_eq_zero_lem_438 g m i₀ kl val_fld_1420 i j μ with h | h <;> simp [h]
  · unfold IsSumLePred88
    refine Finset.sum_le_sum fun i' _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold IsSumLePred88
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [if_neg (by omega)]

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1496
