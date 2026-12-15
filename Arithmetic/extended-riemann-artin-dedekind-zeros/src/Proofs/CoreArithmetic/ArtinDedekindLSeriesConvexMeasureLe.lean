module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree

theorem AbelianHeightsNs136.convex_measure_le_lem_1214 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem exp_le_lem_282 : ∃ linearRecurrenceDef_38 : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    ArtinGaloisNs1314 linearRecurrenceDef_38 sc g T' → (g.β * T') ^ linearRecurrenceDef_38 ≤ sc.G → sc.τ ≤ (T' ^ linearRecurrenceDef_38)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → AbelianHeightsNs136) (k₁ : ℤ), (∀ α, (P α).ConvexMeasureSitesNs2 sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ linearRecurrenceDef_38 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.ConvexMeasureNs1206 sc q ((P α).convex_measure_eq_lem_2594 g.β g.η)) := by
  obtain ⟨c, hc⟩ := AnalyticZeroFree.log_card_le_of_galois_lem galois_eq_lem_4
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 σ P k₁ hP hk q _ polynomial_rings_eq_lem_774 norm_le_lem_540 => ?_⟩
  have matrix_eq_zero_lem_168 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc q ((P α).convex_measure_eq_lem_2594 g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 _ q (AbelianHeightsNs136.measurable_lt_lem_22 (hP α) _ _)
      (AbelianHeightsNs136.convex_measure_le_lem_3280 (hP α) g le_rfl hk) (AbelianHeightsNs136.convex_measure_le_lem_1214 (hP α) _ _) polynomial_rings_eq_lem_774 norm_le_lem_540
  exact ⟨fun α => (matrix_eq_zero_lem_168 α).some⟩

end ArtinDedekindLSeries
