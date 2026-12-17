module
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasurableMeasureIntegrableLe58

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1753

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem of_nnreal_lem_399 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) (θ : ℝ≥0) :
    nnrealDef_188 sc.n a (fun m μ => min (a m μ) θ) =
      integralNnrealFinsetDef sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.aux_sym_3831.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold nnrealDef_188 integralNnrealFinsetDef
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_step_9525 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 hm hm h1 h1 hs m
  have h_step_24494 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 hmb hmb hb1 hb1 hbs m
  have h_step_48967 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 hm hmb h1 hb1 hs m
  have aux_sym_4725 : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := h_step_9525.add h_step_24494
  have aux_sym_5959 : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := h_step_48967.const_mul 2
  rw [← integral_add h_step_9525 h_step_24494, ← integral_const_mul, ← integral_sub aux_sym_4725 aux_sym_5959]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end aux_sym_10207.aux_sym_7357.AuxNs1753
