module
public import Proofs.Measure.MeasureIntegralExpLt
public import Proofs.Measure.MeasurableMeasureZmod70

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5138
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem log_ennreal_le_lem_2 (p : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    aux_sym_4249.aux_sym_1256.measureEnnrealDef p (Set.Icc A B) ≤ ENNReal.ofReal (Real.log (B / A)) := by
  unfold aux_sym_4249.aux_sym_1256.measureEnnrealDef
  rw [withDensity_apply _ measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc A B) volume := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hA hx.1).ne'
  calc ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
      ≤ ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ ∂volume := by
        apply lintegral_mono' _ le_rfl
        rw [Measure.restrict_restrict measurableSet_Icc]
        exact Measure.restrict_mono Set.inter_subset_left le_rfl
    _ = ENNReal.ofReal (∫ x in Set.Icc A B, x⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact inv_nonneg.mpr (hA.le.trans hx.1)
    _ = ENNReal.ofReal (Real.log (B / A)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
          integral_inv_of_pos hA (hA.trans_le hAB)]

theorem le_of_prime_nnreal_lem {p : ℕ} [Fact p.Prime] {f g : ℝ → ℝ≥0} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hfg : ∀ μ, |(f μ : ℝ) - g μ| ≤ δ) (hsupp : ∀ μ, f μ ≠ g μ → μ ∈ Set.Icc A B) :
    aux_sym_4249.AuxNs4096.aux_decl_804 p (aux_sym_23 p f) (aux_sym_23 p g) ≤ δ ^ 2 * Real.log (B / A) := by
  unfold aux_sym_4249.AuxNs4096.aux_decl_804
  have hB : 0 < B := hA.trans_le hAB
  have aux_sym_5417 : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have aux_sym_2202 : ∀ μ, (((aux_sym_23 p f μ : ℝ≥0) : ℝ) - (aux_sym_23 p g μ : ℝ≥0)) ^ 2 ≤
      (Set.Icc A B).indicator (fun _ => δ ^ 2) μ := by
    intro μ
    unfold aux_sym_23
    by_cases hI : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
    · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI]
      by_cases hfg' : f μ = g μ
      · rw [hfg', sub_self]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
      · rw [Set.indicator_of_mem (hsupp μ hfg')]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg μ) 2
    · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]
      simp only [NNReal.coe_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
  have hfin : aux_sym_4249.aux_sym_1256.measureEnnrealDef p (Set.Icc A B) < ⊤ :=
    (log_ennreal_le_lem_2 p hA hAB).trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable ((Set.Icc A B).indicator (fun _ => δ ^ 2)) (aux_sym_4249.aux_sym_1256.measureEnnrealDef p) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const hfin.ne
  calc ∫ μ, (((aux_sym_23 p f μ : ℝ≥0) : ℝ) - (aux_sym_23 p g μ : ℝ≥0)) ^ 2 ∂aux_sym_4249.aux_sym_1256.measureEnnrealDef p
      ≤ ∫ μ, (Set.Icc A B).indicator (fun _ => δ ^ 2) μ ∂aux_sym_4249.aux_sym_1256.measureEnnrealDef p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
          (Filter.Eventually.of_forall aux_sym_2202)
    _ = (aux_sym_4249.aux_sym_1256.measureEnnrealDef p).real (Set.Icc A B) * δ ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (B / A) * δ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
        exact ENNReal.toReal_le_of_le_ofReal aux_sym_5417 (log_ennreal_le_lem_2 p hA hAB)
    _ = δ ^ 2 * Real.log (B / A) := mul_comm _ _

end aux_sym_9833.AuxNs5138
