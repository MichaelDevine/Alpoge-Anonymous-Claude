module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumMem1476
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois728
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart66
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2854
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_sum_le_lem_108 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k), E.MatrixLinearNs2764 (0, 1) →
    h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) ≤ ∑ v, h.height_2 (E.z v) + c * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) := by
  obtain ⟨c₁, hc₁, core_arithmetic_exists_lem_630⟩ := ArtinGaloisNs426.log_le_lem_1012 h
  obtain ⟨c₂, hc₂, htop⟩ := ArtinGaloisNs1650.log_sum_le_lem h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_hyp_14068 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have hA : 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) ≤ 2 * E.H * (E.PolynomialRingsNs1248 + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -h.sumDef_304 ((E.polynomialRingsDef_1168 (j + 1)).map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := ArtinGaloisNs2278.sum_mem_lem_1476 h E h₀.1
    rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 h₀ j]
  have h0 : h.sumDef_304 (E.polynomialRingsDef_1168 0) = 0 := by
    have : E.polynomialRingsDef_1168 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.artin_galois_eq_zero_lem_414 h.toExt
  have h_abs_hyp_36 : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      -h.sumDef_304 ((E.polynomialRingsDef_1168 (j + 1)).map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (j + 1))) ≤
        (h.sumDef_304 (E.polynomialRingsDef_1168 j) - h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1))) + c₁ * (2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.PolynomialRingsNs1248 := Finset.mem_range.1 hj
    have h_lt_hyp_1456 : (j : ℝ) + 1 ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have diff_on_diff_exists_lem_8 : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.PolynomialRingsNs1248 + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul h_lt_hyp_1456 diff_on_diff_exists_lem_8 h_ne_zero_hyp_608 (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * X) := by ring
    have hs := core_arithmetic_exists_lem_630 E h₀ j
    linarith
  have h_finrank_sum_mem_hyp : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (h.sumDef_304 (E.polynomialRingsDef_1168 j) - h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1))) =
      h.sumDef_304 (E.polynomialRingsDef_1168 0) - h.sumDef_304 (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) :=
    Finset.sum_range_sub' (fun j => h.sumDef_304 (E.polynomialRingsDef_1168 j)) _
  have hle := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_add_distrib, h_finrank_sum_mem_hyp, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) = 2 * (E.PolynomialRingsNs1248 : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.PolynomialRingsNs1248 : ℝ) * (c₁ * (2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * X)) = 8 * c₁ * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * X = c₂ * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * X) + 8 * c₁ * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * X) := by
    ring
  have matrix_linear_eq_lem_9940 : c₂ * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * X = c₂ * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [matrix_linear_eq_lem_9940] at ht
  linarith

end ArtinGaloisNs2854
end AnalyticZeroFree.Field
