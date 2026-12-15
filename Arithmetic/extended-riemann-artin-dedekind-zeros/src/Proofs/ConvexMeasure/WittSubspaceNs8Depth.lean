module
public import Proofs.ConvexMeasure.WittSubspaceNs8ContSumZmod

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ}).toReal

def IsAbsEqZeroPred24 (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ}

theorem convex_measure_eq_zero_lem_736 (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : combinatorics_graph_prop_lem_824 m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [combinatorics_graph_prop_lem_824, Set.Ioo_eq_empty_of_le h]

theorem convex_measure_lt_lem_76 {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : IsAbsEqZeroPred24 m c μ = ∅ := by
  ext v
  simp [IsAbsEqZeroPred24, convex_measure_eq_zero_lem_736 m v hμ]

theorem convex_measure_subset_lem_6 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    IsAbsEqZeroPred24 m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨abs_sum_le_lem_246, hlt⟩
  refine ⟨abs_sum_le_lem_246, ?_⟩
  by_contra IsSumExistsPred28
  push_neg at IsSumExistsPred28
  have h_dvd_hyp_98 : m * min μ 1 ≤ 8 * v := by linarith
  rw [convex_measure_eq_zero_lem_838 hm hμ h_dvd_hyp_98] at hlt
  simp at hlt

theorem convex_measure_le_lem_1696 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (IsAbsEqZeroPred24 m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (IsAbsEqZeroPred24 m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (convex_measure_subset_lem_6 hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem abs_ne_lem_42 {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (IsAbsEqZeroPred24 m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [convex_measure_lt_lem_76 c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (convex_measure_le_lem_1696 hm h)

theorem log_le_lem_12 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (IsAbsEqZeroPred24 m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (convex_measure_le_lem_1696 hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem mono_abs_le_lem_18 {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (IsAbsEqZeroPred24 m c μ)).toReal ≤ (volume (IsAbsEqZeroPred24 m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [convex_measure_lt_lem_76 c h0]
    simp
  · refine ENNReal.toReal_mono (abs_ne_lem_42 hm c μ') (measure_mono ?_)
    rintro v ⟨core_arithmetic_eq_lem_15176, hlt⟩
    exact ⟨core_arithmetic_eq_lem_15176, lt_of_lt_of_le hlt (convex_measure_eq_zero_lem_666 m v h)⟩

theorem convex_measure_le_lem_3638 {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (IsAbsEqZeroPred24 m c' μ)).toReal ≤ (volume (IsAbsEqZeroPred24 m c μ)).toReal
  refine ENNReal.toReal_mono (abs_ne_lem_42 hm c μ) (measure_mono ?_)
  rintro v ⟨core_arithmetic_eq_lem_15176, hlt⟩
  exact ⟨core_arithmetic_eq_lem_15176, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem convex_measure_lt_lem_334 {m c μ v : ℝ} (hm : 0 < m) (core_arithmetic_eq_lem_15176 : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : IsAbsEqZeroPred24 m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((convex_measure_le_lem_180 hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (IsAbsEqZeroPred24 m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal core_arithmetic_eq_lem_15176.le]
  linarith

theorem convex_measure_le_lem_220 {m c μ v : ℝ} (hm : 0 < m) (core_arithmetic_eq_lem_15176 : 0 < v)
    (h : ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ IsAbsEqZeroPred24 m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (convex_measure_le_lem_180 hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal core_arithmetic_eq_lem_15176.le]
    _ ≤ (volume (IsAbsEqZeroPred24 m c μ)).toReal :=
        ENNReal.toReal_mono (abs_ne_lem_42 hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end AnalyticZeroFree.WittSubspaceNs8
