module

public import Proofs.Measure.MeasurePolyZmod6

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1219

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

theorem aux_le_lem_782 {aux_sym_5807 : ℝ≥0} (h_step_21305 : 0 < aux_sym_5807) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (h_step_25699 : U ⊆ Set.Ioc b (aux_sym_5807 : ℝ)) (h_step_16507 : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / aux_sym_5807) = e ∧ 0 < aux_sym_235 (μ / aux_sym_5807)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (aux_sym_7719 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P aux_sym_9563 : ℝ) (h_step_45970 : 0 ≤ aux_sym_9563) :
    (aux_sym_5807 : ℝ) * P * (∫ μ in U, 1 / μ) + aux_sym_9563 * aux_sym_5807 * (∫ μ in U, aux_sym_235 (μ / aux_sym_5807) / μ) ≤
      (∑ v, ((P + aux_sym_9563) / 2 * (∫ μ in U, (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - aux_sym_9563) / 2 * (∫ μ in U, (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (aux_sym_9563 * (∫ μ in U, μ / μ)) := by
  classical
  have h_step_14704 : (0 : ℝ) < aux_sym_5807 := by exact_mod_cast h_step_21305
  have aux_sym_8854 : ∀ v, 0 ≤ aux_decl_274 v := fun v => by fin_cases v <;> norm_num [aux_decl_274, A]
  have h_step_34306 : ∑ v, aux_decl_274 v = 2 := by norm_num [aux_decl_274, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (h_step_25699 hμ).1
  have hUI : U ⊆ Set.Icc b (aux_sym_5807 : ℝ) := fun μ hμ => ⟨(h_step_25699 hμ).1.le, (h_step_25699 hμ).2⟩
  have aux_sym_8036 : ∀ x ∈ Set.Icc b (aux_sym_5807 : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (aux_sym_5807 : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [nnrealIndicatorDef_6, Set.indicator_of_mem (h_step_16507 hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (aux_sym_8854 v), Real.coe_toNNReal _ hk]
  have h_step_12352 : ∀ v, Set.EqOn (fun μ => (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [nnrealIndicatorDef_10, Set.indicator_of_mem (h_step_16507 hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (aux_sym_8854 v), Real.coe_toNNReal _ hk]
  have h_step_5815 : Set.EqOn (fun μ => aux_sym_235 (μ / aux_sym_5807) / μ)
      (fun μ => (μ - ∑ v, |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ|) / aux_sym_5807 / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (aux_sym_5807 : ℝ) * (μ / aux_sym_5807) = μ := by field_simp
    have hx : μ / aux_sym_5807 - ∑ v, |aux_decl_274 v - (e v : ℝ) * (μ / aux_sym_5807)| = (μ - ∑ v, |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ|) / aux_sym_5807 := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ = aux_sym_5807 * (aux_decl_274 v - (e v : ℝ) * (μ / aux_sym_5807)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos h_step_14704, eq_div_iff h_step_14704.ne']
      ring
    have ht : 0 < μ / aux_sym_5807 - ∑ v, |aux_decl_274 v - (e v : ℝ) * (μ / aux_sym_5807)| := by
      unfold aux_sym_235 at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show aux_sym_235 (μ / aux_sym_5807) / μ = (μ - ∑ v, |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ|) / aux_sym_5807 / 2 / μ
    unfold aux_sym_235
    rw [h1, max_eq_right ht.le, hx]
  have aux_sym_2202 : ∀ μ ∈ U, μ - ∑ v, |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) - max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ| ≤
        min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) - max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_7719 v) hμ0.le
      rcases le_total ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = aux_sym_5807 * aux_decl_274 v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_step_12352 v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) + max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0 = aux_sym_5807 * aux_decl_274 v := by
        rcases le_total ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) / μ + max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0 / μ = aux_sym_5807 * aux_decl_274 v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact aux_sym_8036))
    · exact hint _ (by fun_prop (disch := exact aux_sym_8036))
  have h_step_37578 : ∑ v, ((∫ μ in U, (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * aux_sym_5807 * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, h_step_34306]
    ring
  have aux_sym_6589 : ∀ v, (∫ μ in U, (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) / μ - max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_step_12352 v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact aux_sym_8036))) (hint _ (by fun_prop (disch := exact aux_sym_8036)))).symm
  have hR : ∑ v, ((∫ μ in U, (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) - max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => aux_sym_6589 v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) / μ - max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((aux_sym_5807 : ℝ) * aux_decl_274 v) ((e' v : ℝ) * μ) - max ((aux_sym_5807 : ℝ) * aux_decl_274 v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact aux_sym_8036))
  have hB : 2 * (aux_sym_5807 : ℝ) * (∫ μ in U, aux_sym_235 (μ / aux_sym_5807) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU h_step_5815, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact aux_sym_8036))) (hint _ (by fun_prop (disch := exact aux_sym_8036))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have h_step_21124 : μ ≠ 0 := hμ0.ne'
      have h_step_25535 : (aux_sym_5807 : ℝ) ≠ 0 := h_step_14704.ne'
      have heq : 2 * (aux_sym_5807 : ℝ) * ((μ - ∑ v, |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ|) / aux_sym_5807 / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(aux_sym_5807 : ℝ) * aux_decl_274 v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (aux_sym_2202 μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact aux_sym_8036))
    · exact hint _ (by fun_prop (disch := exact aux_sym_8036))
  have alg : ∀ (aux_sym_8671 aux_sym_7350 aux_sym_7984 : ℝ) (aux_sym_5530 aux_sym_7276 : Fin 3 → ℝ), ∑ v, (aux_sym_5530 v + aux_sym_7276 v) = 2 * aux_sym_5807 * aux_sym_8671 →
      2 * (aux_sym_5807 : ℝ) * aux_sym_7984 + 2 * (δ : ℝ) * aux_sym_7350 ≤ ∑ v, (aux_sym_5530 v - aux_sym_7276 v) →
      (aux_sym_5807 : ℝ) * P * aux_sym_8671 + aux_sym_9563 * aux_sym_5807 * aux_sym_7984 ≤
        (∑ v, ((P + aux_sym_9563) / 2 * aux_sym_5530 v + (P - aux_sym_9563) / 2 * aux_sym_7276 v)) - δ * (aux_sym_9563 * aux_sym_7350) := by
    intro aux_sym_8671 aux_sym_7350 aux_sym_7984 aux_sym_5530 aux_sym_7276 h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_step_45970
    have h4 : P * ∑ v, (aux_sym_5530 v + aux_sym_7276 v) = P * (2 * aux_sym_5807 * aux_sym_8671) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ h_step_37578 hB


end aux_sym_10207.Filter.AuxNs1219
