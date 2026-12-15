module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod280
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def artinGaloisDef_660 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ convexMeasureDef_462)).image fun τ'' => (some (.inr j), τ'')

open Classical in
theorem artin_galois_eq_of_prime_lem_148 (hW : IsConvexMeasureIffPred8) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), convexMeasureDef_462) m μ ≤ b (none, convexMeasureDef_462) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_hyp_84 : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    sumPrimeDef_4 p n b (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (artinGaloisDef_660 A₀ j convexMeasureDef_462) t.toNNReal = artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have h_sum_hyp_258 : ∀ α, Cone.mass_2 p n (b α) = IsPrimeSumIntegralNeZeroPred n (b α) := by
    intro α
    unfold Cone.mass_2 IsPrimeSumIntegralNeZeroPred
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AnalyticZeroFree.convex_measure_eq_lem_238 hW (hs α m), PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_2, AnalyticZeroFree.integral_eq_of_prime_lem_12]
    refine AnalyticZeroFree.integral_eq_lem_102 fun μ hμ => ?_
    simp [hz α m μ hμ]
  have h_le_hyp_9302 : ∀ m, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => b (none, convexMeasureDef_462) m μ - b (some (.inr j), convexMeasureDef_462) m μ)
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ) * min t μ / μ := by
    intro m
    rw [PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef, AnalyticZeroFree.integral_eq_of_prime_lem_12, AnalyticZeroFree.integral_eq_lem_102]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, AnalyticZeroFree.core_arithmetic_prop_lem_2, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ artinGaloisDef_660 A₀ j convexMeasureDef_462, Cone.mass_2 p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, IsPrimeSumIntegralNeZeroPred n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ convexMeasureDef_462), IsPrimeSumIntegralNeZeroPred n (b (some (.inr j), τ'')) := by
    unfold artinGaloisDef_660
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => h_sum_hyp_258 _
        · exact Finset.sum_congr rfl fun τ _ => h_sum_hyp_258 _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, h_mem_hyp_1718, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact h_inj_hyp_84 h_mem_hyp_1718
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, IsPrimeSumIntegralNeZeroPred n (b (some (.inr j), τ')) =
      IsPrimeSumIntegralNeZeroPred n (b (some (.inr j), convexMeasureDef_462)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ convexMeasureDef_462), IsPrimeSumIntegralNeZeroPred n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ convexMeasureDef_462) = Finset.univ.erase convexMeasureDef_462 := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => IsPrimeSumIntegralNeZeroPred n (b (some (.inr j), τ))) (Finset.mem_univ convexMeasureDef_462)).symm
  unfold sumPrimeDef_4 artinGaloisDef_1034
  rw [Real.coe_toNNReal _ ht, hA, h_sum_hyp_258, hsplit]
  rw [Finset.sum_congr rfl fun m _ => h_le_hyp_9302 m]
  ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
