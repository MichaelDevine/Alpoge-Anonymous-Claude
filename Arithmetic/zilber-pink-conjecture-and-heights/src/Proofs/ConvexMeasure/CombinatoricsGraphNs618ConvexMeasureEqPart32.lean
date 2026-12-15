module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart19
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem392
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeMeasurable
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart15

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem convex_measure_eq_of_measurable_lem_102 (hW : IsConvexMeasureIffPred8) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {ArtinGaloisNs1484 CoreArithmeticNs1276 h_poly_hyp_20 : ℝ} (hbf : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ ArtinGaloisNs1484) (hbg : ∀ μ ∈ matrix_linear_eq_lem_80 p, (g μ : ℝ) ≤ CoreArithmeticNs1276)
    (h_tendsto_hyp_68 : ∀ μ, (h μ : ℝ) ≤ h_poly_hyp_20) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g)) h = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) h + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) h := by
  have h_measurable_hyp_32 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {MatrixLinearNs1492 : ℝ}, Measurable u → (∀ μ ∈ matrix_linear_eq_lem_80 p, (u μ : ℝ) ≤ MatrixLinearNs1492) →
      Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p u μ : ℝ) * h μ) (zmodDef_38 p) := by
    intro u MatrixLinearNs1492 hu hbu
    refine integrable_prop_of_measurable_abs_lem_14 ((hu.indicator h_measurable_hyp_32).coe_nnreal_real.mul hh.coe_nnreal_real) (max MatrixLinearNs1492 0 * h_poly_hyp_20)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p u μ : ℝ) ≤ max MatrixLinearNs1492 0 := by
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (h_tendsto_hyp_68 μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have h_eq_hyp_4572 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f + AnalyticZeroFree.core_arithmetic_prop_lem_2 p g := Set.indicator_add' _ _ _
  unfold primeIntegralPrimeDef
  rw [h_eq_hyp_4572]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem convex_measure_prop_of_measurable_lem_28 (hW : IsConvexMeasureIffPred8) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {core_arithmetic_mem_lem_582 : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ core_arithmetic_mem_lem_582)
    {J : Type} [Fintype J] {linearRecurrenceDef_38 : J → ℕ → ℝ → ℝ≥0} {h_step_hyp_60010 : ℝ≥0} (h_le_hyp_8136 : ∀ j m μ, linearRecurrenceDef_38 j m μ ≤ h_step_hyp_60010)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (prop_fld_1140 : 0 ≤ δ') {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n (linearRecurrenceDef_38 j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1)
    (h_sum_hyp_8 : δ' * (n * (h_step_hyp_60010 * p * (zmodDef_38 p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) + (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2) * (zmodDef_38 p).real Set.univ)) ≤ δ) :
    matrixMatrixDef_4 p n (a + linearRecurrenceDef_38 j) C +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j m + ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
      matrixMatrixDef_4 p n (a + linearRecurrenceDef_38 j) (IsSumLtPred20 n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) *
          (matrixMatrixDef_4 p n (a + linearRecurrenceDef_38 j) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j q.1)) (artinGaloisDef_1432 (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := convex_measure_eq_lem_1962 ha hc
  rw [sum_mem_lem_392 hW hA hC hAC hU hb]
  have h_measurable_hyp_32 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j m + ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) := by
    intro m _
    refine convex_measure_eq_of_measurable_lem_102 hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator h_measurable_hyp_32) (ArtinGaloisNs1484 := h_step_hyp_60010) (CoreArithmeticNs1276 := p)
      (h_poly_hyp_20 := core_arithmetic_mem_lem_582) (fun μ _ => by exact_mod_cast h_le_hyp_8136 j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have val_fld_2332 : ∀ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
      ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j m)) (artinGaloisDef_1432 (U i)) +
        δ' * (h_step_hyp_60010 * p * (zmodDef_38 p).real Set.univ) := fun m hm =>
    sum_le_of_measurable_lem hW hA hC hAC prop_fld_1140 hU (Finset.mem_range.1 hm) (hc.1 m) (h_le_hyp_8136 j m)
  have h_step_hyp_45502 : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
      ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) + (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2) * (zmodDef_38 p).real Set.univ) :=
    fun m hm => convex_measure_prop_of_measurable_lem_94 hW hA hC hAC hBA hρ prop_fld_1140 hU (Finset.mem_range.1 hm) j hε0 prop_fld_734
  have s1 := Finset.sum_le_sum val_fld_2332
  have s2 := Finset.sum_le_sum h_step_hyp_45502
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) *
        (matrixMatrixDef_4 p n (a + linearRecurrenceDef_38 j) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j q.1)) (artinGaloisDef_1432 (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * matrixMatrixDef_4 p n (a + linearRecurrenceDef_38 j) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j q.1)) (artinGaloisDef_1432 (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j q.1)) (artinGaloisDef_1432 (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 j m)) (artinGaloisDef_1432 (U i)) :=
    Finset.sum_product _ _ _
  have matrix_linear_eq_lem_9940 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have matrix_linear_eq_lem_662 : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) =
      ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) := by ring
  have matrix_linear_eq_lem_8308 : (n : ℝ) * (δ' * (h_step_hyp_60010 * p * (zmodDef_38 p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) + (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2) * (zmodDef_38 p).real Set.univ)) =
      δ' * (n * (h_step_hyp_60010 * p * (zmodDef_38 p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) + (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2) * (zmodDef_38 p).real Set.univ)) := by ring
  rw [e1, e2, matrix_linear_eq_lem_9940]
  linarith

end AnalyticZeroFree.Cone.ConvexMeasureNs794
