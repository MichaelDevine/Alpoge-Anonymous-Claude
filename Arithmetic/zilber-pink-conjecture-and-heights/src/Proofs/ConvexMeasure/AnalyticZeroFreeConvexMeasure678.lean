module

public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def convexMeasureDef_678 : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem convex_measure_eq_lem_2402 : ContDiff ℝ ∞ convexMeasureDef_678 :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem cont_eq_lem_110 : HasCompactSupport convexMeasureDef_678 :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem cont_eq_lem_196 : Continuous convexMeasureDef_678 :=
  convex_measure_eq_lem_2402.continuous

theorem convex_measure_eq_lem_4894 : convexMeasureDef_678 0 = 1 := by
  simp [convexMeasureDef_678, ContDiffBump.one_of_mem_closedBall]

noncomputable def convexMeasureDef_332 : 𝓢(ℝ, ℂ) :=
  cont_eq_lem_110.toSchwartzMap convex_measure_eq_lem_2402

noncomputable def convexMeasureDef_890 : 𝓢(ℝ, ℂ) := 𝓕⁻ convexMeasureDef_332

noncomputable def convexMeasureDef_272 : 𝓢(ℝ, ℂ) := 𝓕 convexMeasureDef_332

noncomputable def convexMeasureDef_298 : ℝ → ℂ := 𝓕⁻ convexMeasureDef_678

theorem integral_eq_lem_372 : convexMeasureDef_298 = ⇑convexMeasureDef_890 := by
  rw [convexMeasureDef_890, SchwartzMap.fourierInv_coe]
  rfl

theorem convex_measure_prop_of_integral_lem (u : ℝ) :
    convexMeasureDef_298 u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * convexMeasureDef_678 ξ := by
  rw [convexMeasureDef_298, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem integrable_eq_lem_158 : Integrable convexMeasureDef_298 := by
  rw [integral_eq_lem_372]
  exact convexMeasureDef_890.integrable (μ := volume)

theorem integrable_norm_abs_eq_lem :
    Integrable (fun u : ℝ => |u| * ‖convexMeasureDef_298 u‖) := by
  rw [integral_eq_lem_372]
  simpa [Real.norm_eq_abs] using convexMeasureDef_890.integrable_pow_mul volume 1

theorem integrable_eq_of_integral_lem : ∫ u : ℝ, convexMeasureDef_298 u = 1 := by
  have h1 : Integrable convexMeasureDef_678 := convexMeasureDef_332.integrable
  have h2 : Integrable (𝓕 convexMeasureDef_678) := convexMeasureDef_272.integrable (μ := volume)
  have h3 := congrFun (cont_eq_lem_196.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [convexMeasureDef_298, convex_measure_eq_lem_4894] using h3

end AnalyticZeroFree
