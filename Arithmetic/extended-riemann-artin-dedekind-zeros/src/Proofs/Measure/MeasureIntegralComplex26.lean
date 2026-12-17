import Mathlib
import Proofs.Measure.MeasureComplexContinuous
import Proofs.Measure.MeasurableMeasureIntegrableIff4

namespace AuxNs288.aux_sym_9369.aux_sym_318

open Complex MeasureTheory

theorem integral_complex_of_continuous_lem_4 {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (hs : Summable fun n : ι → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I))
    (t : ι → ℝ) :
    ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) =
      ∑' n : ι → ℤ, (∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)) *
        exp (((2 * Real.pi * ∑ i, (n i : ℝ) * t i : ℝ) : ℂ) * I) := by
  obtain ⟨-, P, hP⟩ := complex_norm_eq_of_continuous_lem F hF C hC
  have hc : ∀ n, UnitAddTorus.mFourierCoeff (⇑P) n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) :=
    integral_complex_of_continuous_lem_8 F hF C hC P hP
  have hsum : Summable (UnitAddTorus.mFourierCoeff (⇑P)) := by
    rw [show UnitAddTorus.mFourierCoeff (⇑P) = _ from funext hc]
    exact hs
  have hx := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    (fun i ↦ (t i : UnitAddCircle))
  rw [hP] at hx
  rw [← hx.tsum_eq]
  congr 1
  funext n
  rw [hc n, smul_eq_mul]
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end AuxNs288.aux_sym_9369.aux_sym_318
