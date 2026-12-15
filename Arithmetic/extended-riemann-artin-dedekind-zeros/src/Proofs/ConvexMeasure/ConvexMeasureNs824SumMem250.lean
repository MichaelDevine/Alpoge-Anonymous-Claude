module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem sum_mem_lem_250 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem sum_mem_lem_1490 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [sum_mem_lem_250 r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem integrable_eq_of_measurable_lem_2 {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (zmodDef_38 p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_266 {g : ℝ → ℝ≥0} (hf : CoreArithmeticNs2290 p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p g = g := by
  funext μ
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.prop_fld_1660 μ fun hμ => h (hf.val_fld_3798 hμ)
    simp [Set.indicator, h, hg μ h0]

theorem measurable_eq_lem_74 (hf : CoreArithmeticNs2290 p n ϖ f) : sumPrimeDef_8 p n (IsPolynomialRingsExistsPred124 r f) = 5 * r * (r + 1) * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f) := by
  classical
  have h_le_hyp_7224 : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (IsPolynomialRingsExistsPred124 r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have h_le_hyp_11988 : ∀ j : ℕ, Measurable (propIndicator f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have h_card_hyp_30 : ∀ (i : Fin (r + 1)) (j : ℕ), AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPolynomialRingsExistsPred124 r f i j) = IsPolynomialRingsExistsPred124 r f i j := fun i j =>
    convex_measure_eq_lem_266 hf fun μ h0 => by simp [IsPolynomialRingsExistsPred124, h0]
  have polyCoeffSumDef_2 : ∀ j : ℕ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (propIndicator f j) = propIndicator f j := fun j =>
    convex_measure_eq_lem_266 hf fun μ h0 => by simp [propIndicator, h0]
  have h_subset_hyp_46 : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (IsPolynomialRingsExistsPred124 r f i j μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_2 (h_le_hyp_7224 i j) (6 * r) fun μ => by
      unfold IsPolynomialRingsExistsPred124
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have h_step_hyp_41416 : ∀ j : ℕ, Integrable (fun μ => (propIndicator f j μ : ℝ)) (zmodDef_38 p) :=
    fun j => integrable_eq_of_measurable_lem_2 (h_le_hyp_11988 j) 1 fun μ => by unfold propIndicator; split_ifs <;> simp
  have hL : sumPrimeDef_8 p n (IsPolynomialRingsExistsPred124 r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (IsPolynomialRingsExistsPred124 r f i j μ : ℝ) ∂zmodDef_38 p := by
    simp only [sumPrimeDef_8, AnalyticZeroFree.Cone.mass_2, h_card_hyp_30]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h_subset_hyp_46 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h_subset_hyp_46 i j]
    rfl
  have hR : AnalyticZeroFree.Cone.mass_2 p n (propIndicator f) =
      ∫ μ, ∑ j ∈ Finset.range n, (propIndicator f j μ : ℝ) ∂zmodDef_38 p := by
    simp only [AnalyticZeroFree.Cone.mass_2, polyCoeffSumDef_2]
    rw [integral_finsetSum _ fun j _ => h_step_hyp_41416 j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have artin_galois_le_lem_3434 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (IsPolynomialRingsExistsPred124 r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (IsPolynomialRingsExistsPred124 r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [IsPolynomialRingsExistsPred124, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [IsPolynomialRingsExistsPred124, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (propIndicator f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (propIndicator f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [propIndicator, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [propIndicator, Finset.mem_range.mp hj] : (propIndicator f j μ : ℝ) = 1)]
    simp
  simp only [artin_galois_le_lem_3434, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    sum_mem_lem_1490 r (f μ)]
  push_cast
  ring

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs824
