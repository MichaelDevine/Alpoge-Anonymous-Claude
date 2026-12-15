module

public import Proofs.ConvexMeasure.ConvexMeasureNs1450NormAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1450ExpNormLe
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs1442

open Complex MeasureTheory ArtinDedekindLSeries.ConvexMeasureNs1450

theorem convex_measure_eq_of_integrable_lem_4 {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => sumDef_638 T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have h_abs_hyp_36 : ∀ τ, Integrable fun t : ℝ =>
      integralDef_12 T (F (σ * τ)) (c + t * I) * integralDef_12 T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, h_step_hyp_54746, _⟩ := hF (σ * τ)
    obtain ⟨matrix_linear_eq_zero_lem_508, h_step_hyp_33714, _⟩ := hF τ
    obtain ⟨MatrixLinearNs328, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have core_arithmetic_eq_lem_3242 := (diff_prop_of_measurable_abs_lem hT.le hm1 hM1).continuous
    have has_deriv_eq_lem_62 := (diff_prop_of_measurable_abs_lem hT.le matrix_linear_eq_zero_lem_508 hM2).continuous
    obtain ⟨C1, val_fld_5610⟩ := norm_abs_le_of_measurable_lem hT hm1 h_step_hyp_54746 c c
    obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ := norm_abs_le_of_measurable_lem hT matrix_linear_eq_zero_lem_508 h_step_hyp_33714 (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        integralDef_12 T (F (σ * τ)) (c + t * I) * integralDef_12 T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * ArtinGaloisNs674)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := val_fld_5610 c t le_rfl le_rfl
    have h2 := val_fld_1540 (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖integralDef_12 T (F (σ * τ)) (c + t * I)‖ * ‖integralDef_12 T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (ArtinGaloisNs674 / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * ArtinGaloisNs674 * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [sumDef_638]
  exact integrable_finset_sum _ fun τ _ => h_abs_hyp_36 τ

end ArtinDedekindLSeries.ArtinGaloisNs1442
