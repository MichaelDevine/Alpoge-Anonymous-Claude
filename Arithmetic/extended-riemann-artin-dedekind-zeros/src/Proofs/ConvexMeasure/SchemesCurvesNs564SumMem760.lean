module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.AnalyticZeroFreeDisjointSum
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L)

theorem sum_mem_lem_760 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * sumDef_566 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) = ∑ V ∈ E.IsSumProdNeZeroPred, E.artinGaloisDef_610 * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.card_le_lem_4 j, (E.g.absDef_114 t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.artinGaloisDef_566 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.card_le_lem_4 j, μ ∈ E.g.absDef_114 t := by
        simpa [artinGaloisDef_566] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (CoreArithmeticNs2422.disjoint_le_lem_14 _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [artinGaloisDef_566, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.card_le_lem_4 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.prop_fld_1156
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [card_le_lem_4, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_step_hyp_29282 : ∀ j, IntegrableOn (fun μ : ℝ => (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ConvexMeasureNs130.integrable_eq_lem_128 E.g t
  have h_step_hyp_22144 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ / μ = E.artinGaloisDef_610 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ConvexMeasureNs130.integrable_eq_lem_128 E.g t]
    simp_rw [ConvexMeasureNs130.integral_eq_lem_424]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, artinGaloisDef_610]
  have h_step_hyp_3440 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) * E.artinGaloisDef_610 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) * ((E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [convex_measure_ne_zero_lem_166, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ConvexMeasureNs130.convex_measure_eq_lem_878, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (h_step_hyp_29282 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_step_hyp_22144]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) =
      if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold IsArtinGaloisLtPred38
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_eq_hyp_8490 := h1 (τ, j) k
        rw [hA] at h_eq_hyp_8490 ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.CoreArithmeticNs2718 →
      E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = E.IsLogExpLePred8 x ∧ (E.IsLogExpLePred8 x).2 < E.CoreArithmeticNs2718 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.prop_fld_324
    have h1 := Nat.mod_add_div (E.CoreArithmeticNs2718 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have core_arithmetic_exists_lem_758 : (E.CoreArithmeticNs2718 - 1 - (j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - (j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - j') / E.m₁) * τ'),
          j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁ + (E.CoreArithmeticNs2718 - 1 - (j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - j') / E.m₁) * τ', j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)
      rw [core_arithmetic_exists_lem_758, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁ < E.CoreArithmeticNs2718
      simp only at hj'
      omega
  have h_eq_hyp_9116 : E.IsSumProdNeZeroPred = (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = x) := by
    ext x
    simp only [IsSumProdNeZeroPred, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold sumDef_566 IsPrimeSumIntegralNeZeroPred
  simp_rw [h_step_hyp_3440]
  rw [h_eq_hyp_9116, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.CoreArithmeticNs2718 := Finset.mem_range.1 hj
  by_cases ht : E.IsLogExpLePred8 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
