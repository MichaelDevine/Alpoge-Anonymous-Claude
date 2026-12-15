module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.ConvexMeasureIntegralsNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

section ConvexMeasureShapesNs

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem convex_measure_le_lem_570 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (val_fld_2332 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.IsCardLePred66 k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.IsCardLePred66 k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.IsCardLePred66 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.IsCardLePred66, h], by simpa [Cone.IsCardLePred66, h] using hhi, by simp [Cone.IsCardLePred66, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨h_step_hyp_36690, h_step_hyp_31348⟩, h2, -⟩ := val_fld_2332 m μ hd
    have hμ : 0 < μ := hlo.trans_le h_step_hyp_36690
    have ht : (Cone.IsCardLePred66 k a c m μ : ℝ) = μ / k := by
      simp only [Cone.IsCardLePred66, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right h_step_hyp_31348 hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem convex_measure_prop_lem_724 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (val_fld_2332 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    ConvexMeasureNs1910 n (a - Cone.IsCardLePred66 k a c) ∧ ConvexMeasureNs1910 n (c + Cone.IsCardLePred66 k a c) := by
  have htc : ∀ m μ, Cone.IsCardLePred66 k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (convex_measure_le_lem_570 hk hlo hlh val_fld_2332 m μ).1
    exact_mod_cast this
  have primeSpectrumIdealPrimeDef : ∀ m, Measurable (Cone.IsCardLePred66 k a c m) := fun m => by
    unfold Cone.IsCardLePred66
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have witt_subspace_eq_zero_lem_174 : ∀ m, n ≤ m → Cone.IsCardLePred66 k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.IsCardLePred66, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (primeSpectrumIdealPrimeDef m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (primeSpectrumIdealPrimeDef m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.IsCardLePred66 k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.IsCardLePred66 k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, witt_subspace_eq_zero_lem_174 m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.IsCardLePred66 k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.IsCardLePred66 k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, witt_subspace_eq_zero_lem_174 m hm]

end ConvexMeasureShapesNs


section Integrals

open MeasureTheory

private theorem integral_eq_lem_440 {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂MatrixLinearNs370.zmodDef_38 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : MatrixLinearNs370.zmodDef_38 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem integrable_prop_of_measurable_abs_lem_6 {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (MatrixLinearNs370.zmodDef_38 p) := by
  have := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem integrable_eq_of_measurable_lem_32 {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (MatrixLinearNs370.zmodDef_38 p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine integrable_prop_of_measurable_abs_lem_6 (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section ConvexMeasureShapesNs

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem integral_prop_of_measurable_lem (h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) + PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) -
        2 / k * ∫ μ in PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, ((f μ : ℝ) - g μ) ≤
      PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - t)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - t)) +
        PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g + t)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have h_eq_hyp_4572 : ∀ h : ℝ → ℝ≥0, AnalyticZeroFree.core_arithmetic_prop_lem_2 p h = I.indicator h := fun h => by simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, h_step_hyp_47430, hI]
  have h_norm_le_hyp_118 : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have h_step_hyp_3412 : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have h_integral_hyp_22 : ∫ μ, q μ ∂MatrixLinearNs370.zmodDef_38 p = 1 / k * ∫ μ in PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, ((f μ : ℝ) - g μ) := by
    rw [integral_eq_lem_440, h_step_hyp_47430, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases h_step_hyp_37714 : μ ∈ I
      · rw [hq, Set.indicator_of_mem h_step_hyp_37714, Set.indicator_of_mem h_step_hyp_37714, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem h_step_hyp_37714, Set.indicator_of_notMem h_step_hyp_37714, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (MatrixLinearNs370.zmodDef_38 p) := by
    refine integrable_prop_of_measurable_abs_lem_6 ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (h_norm_le_hyp_118 μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast h_step_hyp_3412 μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have h_step_hyp_48996 := integrable_eq_of_measurable_lem_32 (p := p) hIm hf hfB
  have h_mem_hyp_3874 := integrable_eq_of_measurable_lem_32 (p := p) hIm hg fun μ => (h_step_hyp_3412 μ).trans (hfB μ)
  have h_eq_hyp_3094 := integrable_eq_of_measurable_lem_32 (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have h_eq_hyp_2050 := integrable_eq_of_measurable_lem_32 (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂MatrixLinearNs370.zmodDef_38 p := by
    rw [h_integral_hyp_22]; ring
  have hsub := integral_sub (μ := MatrixLinearNs370.zmodDef_38 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (h_step_hyp_48996.add h_mem_hyp_3874) (iq.const_mul 2)
  have matrix_linear_le_lem_250 := integral_add (μ := MatrixLinearNs370.zmodDef_38 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) h_step_hyp_48996 h_mem_hyp_3874
  have h_step_hyp_11686 := integral_add (μ := MatrixLinearNs370.zmodDef_38 p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) h_eq_hyp_3094 h_eq_hyp_2050
  have norm_le_lem_26 := integral_const_mul (μ := MatrixLinearNs370.zmodDef_38 p) (2 : ℝ) q
  have hmono := integral_mono (μ := MatrixLinearNs370.zmodDef_38 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((h_step_hyp_48996.add h_mem_hyp_3874).sub (iq.const_mul 2)) (h_eq_hyp_3094.add h_eq_hyp_2050) (fun μ => ?_)
  · unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef
    simp only [h_eq_hyp_4572]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (h_norm_le_hyp_118 μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem convex_measure_le_lem_3644 (hW : IsConvexMeasureIffPred8) (hk : 0 < k) (hlo : 0 < lo) (ha : ConvexMeasureNs1910 n a)
    (hc : ConvexMeasureNs1910 n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (val_fld_2332 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.matrixMatrixDef_4 p n a a + Cone.matrixMatrixDef_4 p n c c - 2 / k * sumIntegralDef_4 p n a c ≤
      Cone.matrixMatrixDef_4 p n (a - Cone.IsCardLePred66 k a c) (a - Cone.IsCardLePred66 k a c) +
        Cone.matrixMatrixDef_4 p n (c + Cone.IsCardLePred66 k a c) (c + Cone.IsCardLePred66 k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_diff_on_diff_mem_hyp : ∀ m μ, (Cone.IsCardLePred66 k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.IsCardLePred66 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have matrix_linear_eq_zero_lem_1192 : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have matrix_linear_exists_lem_1318 : Cone.IsCardLePred66 k a c m μ = 0 :=  by simp [Cone.IsCardLePred66, he]
      rw [matrix_linear_exists_lem_1318, matrix_linear_eq_zero_lem_1192, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have coeff_ne_zero_of_val_lem : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨h_step_hyp_36690, -⟩, h2, -⟩ := val_fld_2332 m μ coeff_ne_zero_of_val_lem
      have hμ : 0 < μ := lt_of_lt_of_le hlo h_step_hyp_36690
      have ht : (Cone.IsCardLePred66 k a c m μ : ℝ) = μ / k := by
        have core_arithmetic_eq_lem_1284 : Cone.IsCardLePred66 k a c m μ = μ.toNNReal / k := by simp [Cone.IsCardLePred66, he]
        rw [core_arithmetic_eq_lem_1284, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) h_lt_hyp_660.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.IsCardLePred66 k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.matrixMatrixDef_4 sumIntegralDef_4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => integral_prop_of_measurable_lem (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (h_diff_on_diff_mem_hyp m μ).1) (fun μ => (h_diff_on_diff_mem_hyp m μ).2)

end ConvexMeasureShapesNs


private theorem log_eq_of_prime_lem_20 {p : ℕ} [Fact p.Prime] : (zmodDef_38 p).real Set.univ = Real.log p := by
  have h1 : (zmodDef_38 p).real Set.univ = ((zmodDef_38 p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, ConvexMeasureNs2046.measurable_log_eq_lem, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal diff_on_diff_exists_lem_8]

theorem log_le_of_prime_abs_lem {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.finrankSubmoduleLogDef p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  have hi : ∀ i, MatrixLinearNs1650.primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂zmodDef_38 p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, log_eq_of_prime_lem_20]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.finrankSubmoduleLogDef p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end AnalyticZeroFree.ConvexMeasureIntegralsNs
