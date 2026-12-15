module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.ConvexMeasureNs294ConvexMeasureNot

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs124
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_lt_lem_768 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i F) τ' k μ =
      if τ' = τ ∧ i < E.CoreArithmeticNs2718 ∧ k < F then (E.artinGaloisDef_566 i).indicator 1 μ else 0 := by
  unfold SchemesCurvesNs564.IsSubmoduleIffPred artinGaloisDef_1080
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.CoreArithmeticNs2718
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem artin_galois_le_lem_2722 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f τ i)) τ' k μ ≤ E.IsSubmoduleIffPred f τ' k μ := by
  rw [artin_galois_lt_lem_768]
  by_cases hc : τ' = τ ∧ i < E.CoreArithmeticNs2718 ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold SchemesCurvesNs564.IsSubmoduleIffPred
    calc (E.artinGaloisDef_566 i).indicator 1 μ
        = (fun j => if k < f τ j then (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem artin_galois_prop_lem_82 (E : SchemesCurvesNs564 L) {m : ℕ} {f : ArtinGaloisNs950 L} (h : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.IsSubmoduleIffPred f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := artin_galois_le_lem_2722 E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.CoreArithmeticNs2718 ∧ k < f τ i
    · have hf : E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f τ i)) τ' k = (E.artinGaloisDef_566 i).indicator 1 :=
        funext fun μ => by rw [artin_galois_lt_lem_768, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (ConvexMeasureNs294.measurable_lt_lem_2 E i)
    · have hf : E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [artin_galois_lt_lem_768, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [artin_galois_lt_lem_768, artin_galois_lt_lem_768]
    by_cases h2 : τ' = τ ∧ i < E.CoreArithmeticNs2718 ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [artin_galois_lt_lem_768, artin_galois_lt_lem_768]
    by_cases hc : τ' = τ ∧ i < E.CoreArithmeticNs2718 ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.card_le_lem_4 i
      · simp [Set.indicator_of_mem ((ConvexMeasureNs294.convex_measure_iff_lem_132 E hμ).2 hti),
          Set.indicator_of_mem ((ConvexMeasureNs294.convex_measure_iff_lem_132 E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((ConvexMeasureNs294.convex_measure_iff_lem_132 E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((ConvexMeasureNs294.convex_measure_iff_lem_132 E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [artin_galois_lt_lem_768]
    by_cases hc : τ' = τ ∧ i < E.CoreArithmeticNs2718 ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (ConvexMeasureNs294.convex_measure_le_lem_3306 E ht hc.2.1) hμt
    · rw [if_neg hc]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs124

end
