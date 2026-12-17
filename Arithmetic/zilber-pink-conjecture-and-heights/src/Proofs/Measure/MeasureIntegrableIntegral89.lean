module

public import Mathlib

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def complexDef_499 : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem aux_lem_10551 : ContDiff ℝ ∞ complexDef_499 :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem aux_lem_8294 : HasCompactSupport complexDef_499 :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem continuous_lem_116 : Continuous complexDef_499 :=
  aux_lem_10551.continuous

theorem aux_eq_lem_10828 : complexDef_499 0 = 1 := by
  simp [complexDef_499, ContDiffBump.one_of_mem_closedBall]

noncomputable def complexDef_232 : 𝓢(ℝ, ℂ) :=
  aux_lem_8294.toSchwartzMap aux_lem_10551

noncomputable def complexDef_641 : 𝓢(ℝ, ℂ) := 𝓕⁻ complexDef_232

noncomputable def complexDef_184 : 𝓢(ℝ, ℂ) := 𝓕 complexDef_232

noncomputable def complexDef_205 : ℝ → ℂ := 𝓕⁻ complexDef_499

theorem aux_eq_lem_12843 : complexDef_205 = ⇑complexDef_641 := by
  rw [complexDef_641, SchwartzMap.fourierInv_coe]
  rfl

theorem integral_complex_eq_lem_14 (u : ℝ) :
    complexDef_205 u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * complexDef_499 ξ := by
  rw [complexDef_205, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem integrable_lem_61 : Integrable complexDef_205 := by
  rw [aux_eq_lem_12843]
  exact complexDef_641.integrable (μ := volume)

theorem integrable_norm_lem_2 :
    Integrable (fun u : ℝ => |u| * ‖complexDef_205 u‖) := by
  rw [aux_eq_lem_12843]
  simpa [Real.norm_eq_abs] using complexDef_641.integrable_pow_mul volume 1

theorem integral_eq_lem_33 : ∫ u : ℝ, complexDef_205 u = 1 := by
  have h1 : Integrable complexDef_499 := complexDef_232.integrable
  have h2 : Integrable (𝓕 complexDef_499) := complexDef_184.integrable (μ := volume)
  have h3 := congrFun (continuous_lem_116.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [complexDef_205, aux_eq_lem_10828] using h3

end aux_sym_9833
