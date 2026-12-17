module

public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasurableMeasureNs22

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem dist_le_lem_116 {Z : Type*} [MetricSpace Z] [aux_sym_10020 Z] [AuxNs355 Z] {u v z : Z} {A B C η δ : ℝ}
    (hu : aux_sym_2804 u ^ 2 ≤ A + η) (aux_sym_6589 : aux_sym_2804 v ^ 2 ≤ B + η) (hz : aux_sym_2804 z ^ 2 ≤ A + 2 * C + B + η)
    (huv : aux_sym_6129 u v ≤ C + δ) (hzu : A + C - δ ≤ aux_sym_6129 z u) (aux_sym_6080 : C + B - δ ≤ aux_sym_6129 z v) :
    dist (u ⊞₂ v) z ^ 2 ≤ 3 * η + 6 * δ := by
  have h1 := dist_lem (u ⊞₂ v) z
  have h2 := aux_eq_lem_15214 u v
  have h3 := aux_lem_27896 z u v
  rw [aux_sym_876 (u ⊞₂ v) z] at h1
  rw [h1, h2]
  linarith

theorem eq_of_nnreal_lem_241 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : integralNnrealFinsetDef n a b = integralNnrealFinsetDef n b a := by
  unfold integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem measure_integrable_of_measurable_lem_2 {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m)) (hb : ∀ m, Measurable (b m))
    (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1) {lo : ℝ} (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (m : ℕ) : Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) lo).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) lo) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact ((((ha m).coe_nnreal_real).mul ((hb m).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (a m μ : ℝ) * b m μ / μ := div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : a m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) lo from hs m μ h)]
      have h_step_24842 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast aux_sym_4153 m μ
      have h_step_27555 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      rw [div_eq_mul_inv]
      calc (a m μ : ℝ) * b m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
            gcongr
        _ = μ⁻¹ := by ring

theorem eq_of_integrable_nnreal_lem_2 (n : ℕ) (a b c : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)))
    (hc : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * c m μ / μ) (volume.restrict (Set.Ioi 0))) :
    integralNnrealFinsetDef n a (b + c) = integralNnrealFinsetDef n a b + integralNnrealFinsetDef n a c := by
  unfold integralNnrealFinsetDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (hb m) (hc m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end aux_sym_10207.aux_sym_7357.MeasurableMeasureNs22
