module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.WittSubspace.CombinatoricsGraphNs618WittSubspaceLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumMem1320
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

end ConvexMeasureReductionNs

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_6550 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogCardSumLePred2 artinGaloisDef_1328 := by
  classical
  obtain ⟨c1, hc1, core_arithmetic_exists_lem_630⟩ := ArtinGaloisNs1466.log_card_le_lem_122 h
  obtain ⟨c2, norm_le_lem_26, htop⟩ := ArtinGaloisNs1650.log_sum_le_lem h
  refine ⟨c2 + 8 * c1, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_eq_hyp_1778 : E.PolynomialRingsNs1248 = k * R := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log (4 * d * ((E.PolynomialRingsNs1248 : ℝ) + 1)) with hm
  have hD := ArtinGaloisNs1376.sum_mem_lem_1320 h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -h.sumDef_304 ((E.convex_measure_eq_lem_120 ((Q : L), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (-(h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1)) - h.sumDef_304 (E.polynomialRingsDef_1168 j)) +
        Real.log Q * (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 + m) :=
    Finset.sum_le_sum fun j hj => by
      have := core_arithmetic_exists_lem_630 E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have h_finrank_sum_mem_hyp : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1)) - h.sumDef_304 (E.polynomialRingsDef_1168 j)) =
      h.sumDef_304 (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) - h.sumDef_304 (E.polynomialRingsDef_1168 0) := Finset.sum_range_sub (fun j => h.sumDef_304 (E.polynomialRingsDef_1168 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (-(h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1)) - h.sumDef_304 (E.polynomialRingsDef_1168 j)) +
        Real.log Q * (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 + m) =
      -(h.sumDef_304 (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) - h.sumDef_304 (E.polynomialRingsDef_1168 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 +
        ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_finrank_sum_mem_hyp, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, ConvexMeasureNs2022.convex_measure_eq_zero_lem_1134 h E] at hsum
  have hΓ := htop E
  have matrix_linear_eq_lem_5466 := ConvexMeasureNs2022.sum_le_lem_614 h E
  have hoff := ConvexMeasureNs2022.convex_measure_prop_lem_1668 h E hg hQ
  have h_le_hyp_6706 := ConvexMeasureNs2022.sum_le_lem_52 h E (p := ((Q : L), 1)) hoff.1
  rw [E.toData2.convex_measure_ne_zero_lem_170 hoff] at h_le_hyp_6706
  have coreArithmeticDef_2740 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [ConvexMeasureNs2022.combinatorics_graph_le_lem_808 h E hg]
  simp only [coreArithmeticDef_2740] at h_le_hyp_6706
  have h_eq_hyp_6578 := mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_5466.trans h_le_hyp_6706) hL
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_12870 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_eq_hyp_4054 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast h_eq_hyp_1778
  have h_ne_zero_hyp_174 : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨h_le_hyp_1674, h_ne_zero_hyp_1368, hB0, prop_fld_1940, h_le_hyp_668, h_le_hyp_14672⟩ := ConvexMeasureNs2022.polynomial_rings_le_lem_1294 core_arithmetic_eq_lem_3242 schemes_curves_mem_lem_272 h_le_hyp_12870
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have h_le_hyp_6862 : 0 ≤ Λ := Real.log_nonneg h_le_hyp_1674
  have h_log_le_hyp_1004 : Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≤ Λ := by
    rw [h_ne_zero_hyp_174, h_eq_hyp_4054]; exact Real.log_le_log (by positivity) h_ne_zero_hyp_1368
  have h_log_le_hyp_1030 : Real.log (4 * d * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≤ 2 * Λ := by
    rw [h_eq_hyp_4054, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) = 2 * (E.PolynomialRingsNs1248 : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.PolynomialRingsNs1248 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_eq_hyp_4054]; ring
  have h_step_hyp_61424 : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right prop_fld_1940 (by positivity)
  have hA : c2 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left h_log_le_hyp_1004 (mul_nonneg norm_le_lem_26 h_step_hyp_61424)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX norm_le_lem_26) h_le_hyp_6862
  have h_log_le_hyp_998 : 0 ≤ Real.log (4 * d * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
    nlinarith)
  have hB1 := ConvexMeasureNs2022.core_arithmetic_le_lem_5224 hc1 (by positivity) h_eq_hyp_4054 (by rw [h_eq_hyp_4054]; exact h_le_hyp_668) h_log_le_hyp_998 h_log_le_hyp_1030
  have h_eq_hyp_8496 : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [h_eq_hyp_8496] at hB1
  have hB : 2 * (E.PolynomialRingsNs1248 : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) h_le_hyp_6862
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ artinGaloisDef_1328 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prop_fld_2202 (by positivity)) h_le_hyp_6862
  have hC' : artinGaloisDef_1328 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = artinGaloisDef_1328 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.height_2 (E.convex_measure_eq_lem_120 ((Q : L), 1)) ≤ ∑ v, h.height_2 (E.z v) +
      Real.log Q * (∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (-((v : ℕ) : L), 1)) - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 ((Q : L), 1)) ^ 2) +
      artinGaloisDef_1328 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
