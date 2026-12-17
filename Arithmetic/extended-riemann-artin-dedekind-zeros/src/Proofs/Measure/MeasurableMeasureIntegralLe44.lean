module

public import Proofs.Measure.MeasureIntegralComplex21
public import Proofs.Measure.MeasurableMeasureIntegralEq35
public import Proofs.Measure.MeasureIntegralComplexLe13
public import Proofs.Measure.MeasureIntegralComplexLe14
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem measurable_integral_le_of_complex_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_step_36501 : 0 < Δ) (h_step_16249 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    Measurable (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) ∧
      (∀ u, |integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4) ∧
      ∫ u in (0 : ℝ)..T, |integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
        8 * (1 + |γ|) * Δ * (1 + logDef_16 u0 T) ∧
      BoundedVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T) ∧
      (eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T)).toReal ≤ 20 * (1 + |γ|) * (1 + logDef_16 u0 T) := by
  have hT : 0 ≤ T := le_trans (by positivity) hRT
  have h_step_42436 : 0 < u0 := by linarith
  have hM : 0 ≤ logDef_16 u0 T :=
    mul_nonneg h_step_42436.le (Real.log_nonneg (by have := div_nonneg hT h_step_42436.le; linarith))
  have hV := MeasureIntegralNs24.ennreal_le_of_complex_norm_lem (γ := γ) hψ hu0 h_step_36501 h_step_16249 hRT hTR τ
  refine ⟨(AuxNs1136.measurable_of_complex_lem_3 γ ψ u0 T Δ R τ).sub
      (AuxNs1136.measurable_of_complex_lem_4 γ ψ u0 T τ), fun u => ?_,
    MeasureIntegralNs13.integral_le_of_complex_norm_lem_2 (γ := γ) hψ hu0 h_step_36501 h_step_16249 hRT hTR τ,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hV⟩
  obtain ⟨h1, h2⟩ := AuxNs1136.le_of_complex_norm_lem_2 (γ := γ) hψ h_step_42436 T h_step_36501 R τ u
  obtain ⟨h3, -, h4⟩ := AuxNs1136.aux_lem_408 (γ := γ) hψ h_step_42436 T τ u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem aux_lem_18248 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ} (hu0 : 0 < u0)
    (hT : 0 ≤ T) (τ : G) :
    Measurable (target γ ψ u0 T τ) ∧
      (∀ u, 0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0))) ∧
      (∀ u, u ∉ Set.Icc 0 T → target γ ψ u0 T τ u = 0) ∧
      ∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u ≤ 2 * logDef_16 u0 T := by
  refine ⟨AuxNs1136.measurable_of_complex_lem_4 γ ψ u0 T τ, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := AuxNs1136.aux_lem_408 (γ := γ) hψ hu0 T τ u
    exact ⟨h1, h2⟩
  · unfold target
    exact if_neg hu
  · have hcont : ContinuousOn (fun u : ℝ => 2 * (u0 / (u0 + u))) (Set.uIcc 0 T) := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have : u0 + u ≠ 0 := by linarith [hu.1]
      fun_prop (disch := assumption)
    have hmono : (∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u) ≤
        ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) :=
      intervalIntegral.integral_mono_on hT
        (AuxNs1136.measure_of_complex_norm_lem (γ := γ) hψ hu0 T τ 0 T) hcont.intervalIntegrable
        fun u hu => by
          have := (AuxNs1136.aux_lem_408 (γ := γ) hψ hu0 T τ u).2.1
          rwa [max_eq_left hu.1] at this
    have h_step_31614 : ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) = 2 * logDef_16 u0 T := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0, add_zero,
        integral_inv_of_pos hu0 (by linarith)]
      unfold logDef_16
      congr 2
      field_simp
    linarith

end aux_sym_10207.AuxNs1330
