module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open MeasureTheory Set
open scoped ENNReal

def contSumZmodDef (m v u : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 / u)

def combinatorics_graph_prop_lem_824 (m v μ : ℝ) : ℝ≥0∞ := ∫⁻ u in Ioo 0 (μ / 2), contSumZmodDef m v u

theorem convex_measure_eq_zero_lem_798 {m v u : ℝ} (h : 1 - 2 * u - 4 * v / (m * u) ≤ 0) :
    contSumZmodDef m v u = 0 := by
  unfold contSumZmodDef
  rw [max_eq_right h]
  simp

theorem convex_measure_le_lem_180 {m v v' : ℝ} (hm : 0 < m) (core_arithmetic_eq_lem_15176 : v ≤ v') (μ : ℝ) :
    combinatorics_graph_prop_lem_824 m v' μ ≤ combinatorics_graph_prop_lem_824 m v μ := by
  unfold combinatorics_graph_prop_lem_824
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
  unfold contSumZmodDef
  apply ENNReal.ofReal_le_ofReal
  have hu0 : 0 < u := hu.1
  have h1 : 4 * v / (m * u) ≤ 4 * v' / (m * u) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hm hu0).le
  have h2 : max (1 - 2 * u - 4 * v' / (m * u)) 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 :=
    max_le_max (by linarith) le_rfl
  have h3 : (max (1 - 2 * u - 4 * v' / (m * u)) 0) ^ 2 ≤ (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ 0) h2 2
  exact div_le_div_of_nonneg_right h3 hu0.le

theorem convex_measure_eq_zero_lem_666 (m v : ℝ) {μ μ' : ℝ} (hμ : μ ≤ μ') : combinatorics_graph_prop_lem_824 m v μ ≤ combinatorics_graph_prop_lem_824 m v μ' := by
  unfold combinatorics_graph_prop_lem_824
  exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))

theorem convex_measure_eq_zero_lem_838 {m v μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (core_arithmetic_eq_lem_15176 : m * min μ 1 ≤ 8 * v) :
    combinatorics_graph_prop_lem_824 m v μ = 0 := by
  unfold combinatorics_graph_prop_lem_824
  have artin_galois_exists_of_submodule_matrix_lem : 0 < min μ 1 := lt_min hμ one_pos
  have abs_sum_le_lem_246 : 0 < v := by
    have : 0 < m * min μ 1 := mul_pos hm artin_galois_exists_of_submodule_matrix_lem
    linarith
  have h0 : ∀ u ∈ Ioo (0 : ℝ) (μ / 2), contSumZmodDef m v u = 0 := by
    intro u hu
    have hu0 : 0 < u := hu.1
    apply convex_measure_eq_zero_lem_798
    by_cases hu2 : 1 / 2 ≤ u
    · have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
      linarith
    · push_neg at hu2
      have combinatoricsGraphDef_132 : u < min μ 1 / 2 := by
        rw [lt_div_iff₀ two_pos]
        exact lt_min (by linarith [hu.2]) (by linarith)
      have hmul : m * u < m * (min μ 1 / 2) := mul_lt_mul_of_pos_left combinatoricsGraphDef_132 hm
      have h_eq_hyp_6194 : m * (min μ 1 / 2) = m * min μ 1 / 2 := by ring
      have hle : m * u ≤ 4 * v := by linarith
      have : 1 ≤ 4 * v / (m * u) := (one_le_div (mul_pos hm hu0)).mpr hle
      linarith
  have h1 : ∫⁻ u in Ioo 0 (μ / 2), contSumZmodDef m v u ≤ ∫⁻ _u in Ioo 0 (μ / 2), (0 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ioo fun u hu => (h0 u hu).le
  rw [lintegral_zero] at h1
  exact le_antisymm h1 (zero_le)

theorem log_le_lem_1160 {m v μ : ℝ} (hm : 0 < m) (core_arithmetic_eq_lem_15176 : 0 < v) (hμ : 0 < μ) :
    combinatorics_graph_prop_lem_824 m v μ ≤ ENNReal.ofReal (Real.log (m * min μ 1 / (8 * v))) := by
  have hm0 : m ≠ 0 := hm.ne'
  have abs_sum_le_lem_246 : v ≠ 0 := core_arithmetic_eq_lem_15176.ne'
  set a := 4 * v / m with h_step_hyp_7092
  set b := min μ 1 / 2 with h_step_hyp_47810
  have ha : 0 < a := div_pos (by linarith) hm
  have hb : 0 < b := div_pos (lt_min hμ one_pos) two_pos
  rcases le_or_gt b a with hba | hab
  · have hle : m * min μ 1 ≤ 8 * v := by
      rw [h_step_hyp_47810, h_step_hyp_7092, div_le_div_iff₀ two_pos hm] at hba
      linarith
    rw [convex_measure_eq_zero_lem_838 hm hμ hle]
    exact zero_le
  · have matrix_linear_exists_lem_288 : ∀ u ∈ Ioo (0 : ℝ) (μ / 2),
        contSumZmodDef m v u ≤ (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u := by
      intro u hu
      have hu0 : 0 < u := hu.1
      by_cases hmem : u ∈ Ioo a b
      · rw [Set.indicator_apply, if_pos hmem]
        unfold contSumZmodDef
        apply ENNReal.ofReal_le_ofReal
        have hB : 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 := le_max_right _ _
        have hB1 : max (1 - 2 * u - 4 * v / (m * u)) 0 ≤ 1 := by
          apply max_le _ zero_le_one
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
        have hsq : (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 ≤ 1 := by nlinarith
        exact div_le_div_of_nonneg_right hsq hu0.le
      · rw [Set.indicator_apply, if_neg hmem]
        apply le_of_eq
        apply convex_measure_eq_zero_lem_798
        simp only [mem_Ioo, not_and_or, not_lt] at hmem
        rcases hmem with h | h
        · have hle : m * u ≤ 4 * v := by
            rw [h_step_hyp_7092, le_div_iff₀ hm] at h
            linarith
          have : 1 ≤ 4 * v / (m * u) := (one_le_div (mul_pos hm hu0)).mpr hle
          linarith
        · have hu2 : 1 / 2 ≤ u := by
            rcases le_total μ 1 with h1 | h1
            · rw [h_step_hyp_47810, min_eq_left h1] at h
              linarith [hu.2]
            · rw [h_step_hyp_47810, min_eq_right h1] at h
              linarith
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
    have hint : IntegrableOn (fun u : ℝ => 1 / u) (Ioo a b) := by
      have hc : ContinuousOn (fun u : ℝ => 1 / u) (Icc a b) :=
        continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc combinatorics_graph_prop_lem_824 m v μ
        ≤ ∫⁻ u in Ioo 0 (μ / 2), (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u :=
          setLIntegral_mono' measurableSet_Ioo matrix_linear_exists_lem_288
      _ ≤ ∫⁻ u, (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioo a b, ENNReal.ofReal (1 / u) := lintegral_indicator measurableSet_Ioo _
      _ = ENNReal.ofReal (∫ u in Ioo a b, 1 / u) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact hint
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact (one_div_pos.mpr (ha.trans hu.1)).le
      _ = ENNReal.ofReal (Real.log (b / a)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
            integral_one_div_of_pos ha hb]
      _ = ENNReal.ofReal (Real.log (m * min μ 1 / (8 * v))) := by
          congr 2
          rw [h_step_hyp_7092, h_step_hyp_47810]
          field_simp
          ring

end AnalyticZeroFree.WittSubspaceNs8
