module

public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L)

theorem artin_galois_eq_zero_lem_102 (m : ℕ) (v : ConvexMeasureNs1294 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : sumDef_634 m (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A)) (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) = 0 := by
  classical
  have h_eq_hyp_7156 : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.absDef_114 i → μ ∈ E.g.absDef_114 i' → False := by
    intro i i' h μ hμ hμ'
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.val_fld_6058.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.val_fld_5168.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.artinGaloisDef_566 j → μ ∈ E.artinGaloisDef_566 j' → False := by
    intro j j' h_step_hyp_38906 μ hμ hμ'
    simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', h_le_hyp_10928⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact h_eq_hyp_7156 h μ hμt h_le_hyp_10928
    · simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne h_step_hyp_38906 with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact h_eq_hyp_7156 h μ h_le_hyp_10928 hμt
  have matrix_linear_exists_lem_288 : ∀ τ k μ, E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A) τ k μ * E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) τ k μ = 0 := by
    intro τ k μ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, convexMeasureDef_392, SchemesCurvesNs564.matrixDef_392]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases h_step_hyp_38906 : j = j'
    · subst h_step_hyp_38906
      by_cases hA : E.IsLogExpLePred8 (τ, j) ∈ A
      · have coeff_ne_zero_of_val_lem : E.IsLogExpLePred8 (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [coeff_ne_zero_of_val_lem]
      · simp [hA]
    · by_cases hμ : μ ∈ E.artinGaloisDef_566 j
      · by_cases hμ' : μ ∈ E.artinGaloisDef_566 j'
        · exact (hdisj h_step_hyp_38906 μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold sumDef_634 sumIntegralDef
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A) τ k μ : ℝ) * (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, matrix_linear_exists_lem_288, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624

end
