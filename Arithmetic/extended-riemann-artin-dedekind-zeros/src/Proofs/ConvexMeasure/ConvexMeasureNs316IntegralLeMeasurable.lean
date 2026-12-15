module

public import Proofs.ConvexMeasure.ConvexMeasureNs316ArtinGaloisPred116

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

theorem integral_le_of_measurable_sum_lem {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} (h_step_hyp_24042 : 0 < core_arithmetic_eq_of_matrix_lem_476) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (h_step_hyp_29072 : U ⊆ Set.Ioc b (core_arithmetic_eq_of_matrix_lem_476 : ℝ)) (h_subset_hyp_94 : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / core_arithmetic_eq_of_matrix_lem_476) = e ∧ 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (matrix_linear_eq_zero_lem_1192 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P CoreArithmeticNs3504 : ℝ) (h_le_hyp_12796 : 0 ≤ CoreArithmeticNs3504) :
    (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * P * (∫ μ in U, 1 / μ) + CoreArithmeticNs3504 * core_arithmetic_eq_of_matrix_lem_476 * (∫ μ in U, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ) ≤
      (∑ v, ((P + CoreArithmeticNs3504) / 2 * (∫ μ in U, (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - CoreArithmeticNs3504) / 2 * (∫ μ in U, (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (CoreArithmeticNs3504 * (∫ μ in U, μ / μ)) := by
  classical
  have h_le_hyp_4022 : (0 : ℝ) < core_arithmetic_eq_of_matrix_lem_476 := by exact_mod_cast h_step_hyp_24042
  have matrix_linear_ne_zero_lem_686 : ∀ v, 0 ≤ polynomial_rings_exists_lem_10 v := fun v => by fin_cases v <;> norm_num [polynomial_rings_exists_lem_10, A]
  have h_sum_hyp_210 : ∑ v, polynomial_rings_exists_lem_10 v = 2 := by norm_num [polynomial_rings_exists_lem_10, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (h_step_hyp_29072 hμ).1
  have hUI : U ⊆ Set.Icc b (core_arithmetic_eq_of_matrix_lem_476 : ℝ) := fun μ hμ => ⟨(h_step_hyp_29072 hμ).1.le, (h_step_hyp_29072 hμ).2⟩
  have coeff_ne_zero_of_val_lem : ∀ x ∈ Set.Icc b (core_arithmetic_eq_of_matrix_lem_476 : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (core_arithmetic_eq_of_matrix_lem_476 : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [convexMeasureDef_360, Set.indicator_of_mem (h_subset_hyp_94 hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (matrix_linear_ne_zero_lem_686 v), Real.coe_toNNReal _ hk]
  have h_prod_mem_hyp_4 : ∀ v, Set.EqOn (fun μ => (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [convexMeasureDef_730, Set.indicator_of_mem (h_subset_hyp_94 hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (matrix_linear_ne_zero_lem_686 v), Real.coe_toNNReal _ hk]
  have h_eq_hyp_986 : Set.EqOn (fun μ => PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ)
      (fun μ => (μ - ∑ v, |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ|) / core_arithmetic_eq_of_matrix_lem_476 / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * (μ / core_arithmetic_eq_of_matrix_lem_476) = μ := by field_simp
    have hx : μ / core_arithmetic_eq_of_matrix_lem_476 - ∑ v, |polynomial_rings_exists_lem_10 v - (e v : ℝ) * (μ / core_arithmetic_eq_of_matrix_lem_476)| = (μ - ∑ v, |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ|) / core_arithmetic_eq_of_matrix_lem_476 := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ = core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v - (e v : ℝ) * (μ / core_arithmetic_eq_of_matrix_lem_476)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos h_le_hyp_4022, eq_div_iff h_le_hyp_4022.ne']
      ring
    have ht : 0 < μ / core_arithmetic_eq_of_matrix_lem_476 - ∑ v, |polynomial_rings_exists_lem_10 v - (e v : ℝ) * (μ / core_arithmetic_eq_of_matrix_lem_476)| := by
      unfold PolynomialRingsNs64 at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ = (μ - ∑ v, |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ|) / core_arithmetic_eq_of_matrix_lem_476 / 2 / μ
    unfold PolynomialRingsNs64
    rw [h1, max_eq_right ht.le, hx]
  have matrix_linear_exists_lem_288 : ∀ μ ∈ U, μ - ∑ v, |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) - max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ| ≤
        min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) - max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_linear_eq_zero_lem_1192 v) hμ0.le
      rcases le_total ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = core_arithmetic_eq_of_matrix_lem_476 * polynomial_rings_exists_lem_10 v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_prod_mem_hyp_4 v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) + max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0 = core_arithmetic_eq_of_matrix_lem_476 * polynomial_rings_exists_lem_10 v := by
        rcases le_total ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) / μ + max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0 / μ = core_arithmetic_eq_of_matrix_lem_476 * polynomial_rings_exists_lem_10 v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))
    · exact hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))
  have h_sum_hyp_230 : ∑ v, ((∫ μ in U, (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * core_arithmetic_eq_of_matrix_lem_476 * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, h_sum_hyp_210]
    ring
  have core_arithmetic_eq_lem_15176 : ∀ v, (∫ μ in U, (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) / μ - max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_prod_mem_hyp_4 v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))) (hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem)))).symm
  have hR : ∑ v, ((∫ μ in U, (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) - max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => core_arithmetic_eq_lem_15176 v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) / μ - max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v) ((e' v : ℝ) * μ) - max ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))
  have hB : 2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * (∫ μ in U, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU h_eq_hyp_986, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))) (hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have h_ne_zero_hyp_732 : μ ≠ 0 := hμ0.ne'
      have h_step_hyp_28892 : (core_arithmetic_eq_of_matrix_lem_476 : ℝ) ≠ 0 := h_le_hyp_4022.ne'
      have heq : 2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * ((μ - ∑ v, |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ|) / core_arithmetic_eq_of_matrix_lem_476 / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(core_arithmetic_eq_of_matrix_lem_476 : ℝ) * polynomial_rings_exists_lem_10 v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (matrix_linear_exists_lem_288 μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))
    · exact hint _ (by fun_prop (disch := exact coeff_ne_zero_of_val_lem))
  have alg : ∀ (IsCoreArithmeticLePred400 matrixLinearDef_1086 IsAbelianHeightsExistsPred230 : ℝ) (artinGaloisDef_822 CoreArithmeticNs2696 : Fin 3 → ℝ), ∑ v, (artinGaloisDef_822 v + CoreArithmeticNs2696 v) = 2 * core_arithmetic_eq_of_matrix_lem_476 * IsCoreArithmeticLePred400 →
      2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * IsAbelianHeightsExistsPred230 + 2 * (δ : ℝ) * matrixLinearDef_1086 ≤ ∑ v, (artinGaloisDef_822 v - CoreArithmeticNs2696 v) →
      (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * P * IsCoreArithmeticLePred400 + CoreArithmeticNs3504 * core_arithmetic_eq_of_matrix_lem_476 * IsAbelianHeightsExistsPred230 ≤
        (∑ v, ((P + CoreArithmeticNs3504) / 2 * artinGaloisDef_822 v + (P - CoreArithmeticNs3504) / 2 * CoreArithmeticNs2696 v)) - δ * (CoreArithmeticNs3504 * matrixLinearDef_1086) := by
    intro IsCoreArithmeticLePred400 matrixLinearDef_1086 IsAbelianHeightsExistsPred230 artinGaloisDef_822 CoreArithmeticNs2696 h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_le_hyp_12796
    have h4 : P * ∑ v, (artinGaloisDef_822 v + CoreArithmeticNs2696 v) = P * (2 * core_arithmetic_eq_of_matrix_lem_476 * IsCoreArithmeticLePred400) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ h_sum_hyp_230 hB


end ArtinDedekindLSeries.Filter.ConvexMeasureNs316
