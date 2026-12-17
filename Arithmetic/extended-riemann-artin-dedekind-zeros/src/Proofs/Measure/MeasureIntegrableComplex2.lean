module

public import Proofs.Measure.MeasurableMeasureIntegralLe32
public import Proofs.Measure.MeasurableMeasureIntegralLe29
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace aux_sym_10207.AuxNs3275

open Complex MeasureTheory aux_sym_10207.AuxNs4591

theorem integrable_lem_17 {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => complexSumDef_76 T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have h_step_12338 : ∀ τ, Integrable fun t : ℝ =>
      integralComplexDef_5 T (F (σ * τ)) (c + t * I) * integralComplexDef_5 T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, h_step_48479, _⟩ := hF (σ * τ)
    obtain ⟨aux_sym_3668, h_step_29690, _⟩ := hF τ
    obtain ⟨aux_sym_1090, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have aux_sym_1538 := (complex_deriv_of_measurable_lem hT.le hm1 hM1).continuous
    have aux_sym_5488 := (complex_deriv_of_measurable_lem hT.le aux_sym_3668 hM2).continuous
    obtain ⟨C1, aux_sym_9197⟩ := norm_le_of_measurable_lem hT hm1 h_step_48479 c c
    obtain ⟨aux_sym_2246, aux_sym_2752⟩ := norm_le_of_measurable_lem hT aux_sym_3668 h_step_29690 (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        integralComplexDef_5 T (F (σ * τ)) (c + t * I) * integralComplexDef_5 T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * aux_sym_2246)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := aux_sym_9197 c t le_rfl le_rfl
    have h2 := aux_sym_2752 (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖integralComplexDef_5 T (F (σ * τ)) (c + t * I)‖ * ‖integralComplexDef_5 T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (aux_sym_2246 / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * aux_sym_2246 * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [complexSumDef_76]
  exact integrable_finset_sum _ fun τ _ => h_step_12338 τ

end aux_sym_10207.AuxNs3275
