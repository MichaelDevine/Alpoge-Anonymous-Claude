module
public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceLePart4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart10

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace WittSubspaceNs838
open MatrixLinearNs110 ConvexMeasureNs2026
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ} (ν : ConvexMeasureNs A) {𝔓 : Fin k → Finset Nat.Primes}

theorem submodule_le_of_witt_mvpoly_lem (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.logSumDef_18 ν (E.polynomialRingsDef_1168 (j + 1)) - d.logSumDef_18 ν (E.polynomialRingsDef_1168 j) + ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) * ht p - 2 * coreArithmeticDef_2634 (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.primePrimeDef_26 ℓ ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))
        ((A.pl ℓ).nu_2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤ d.logSumDef_18 ν ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) := by
  have hw := MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin
  have hvol := d.log_sum_le_of_matrix_prime_lem ν (matrixDef_770 p (j + 1)) (hw (j + 1)) _
    ((Finset.disjoint_biUnion_left Finset.univ _ _).2 fun v _ => hν v)
  rw [matrix_linear_eq_lem_1350 E hp j, matrix_linear_eq_lem_11474 E hp j, Finset.sum_biUnion fun v _ w _ hvw => hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.primePrimeDef_26 ℓ ((E.convex_measure_eq_lem_120 (primeDef p)).step
        (E.PolynomialRingsNs1248 - j)) ((A.pl ℓ).nu_2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ℓ _ => ?_
    have h := matrix_linear_eq_lem_11474 E hp j ▸ padic_val_le_lem_8 ℓ E d hp v (j + 1)
    nlinarith [Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [matrix_linear_le_of_coprime_lem_4 d ν hc (hw j)]

theorem log_card_sum_le_lem_2 (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.PolynomialRingsNs1248, d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤
      j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) + V j + 3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) :
    d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + ht p * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
      (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) * ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), V j -
      d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (primeDef p)) := by
  set G := ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ
  set B : ℕ → ℝ := fun j => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.primePrimeDef_26 ℓ ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))
    ((A.pl ℓ).nu_2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 * E.PolynomialRingsNs1248)) => show d.logSumDef_18 ν (E.polynomialRingsDef_1168 (j + 1)) -
      d.logSumDef_18 ν (E.polynomialRingsDef_1168 j) + ht p * (ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))) +
      G * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) - B j - V j - 5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) ≤
        d.logSumDef_18 ν ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) by
    have hj := Finset.mem_range.1 hj
    linarith [submodule_le_of_witt_mvpoly_lem d E ν hc hp hd hν j, hV j hj, mono_abs_le_lem_30 (show 2 * j + 1 ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => d.logSumDef_18 ν (E.polynomialRingsDef_1168 j)), ← Finset.sum_sub_distrib,
    sum_mem_lem_1194 E hp, sum_mem_lem_1156 (convex_measure_eq_lem_882 E hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD := d.sum_mem_lem_882 ν (MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 E.fin (primeDef p)) (convex_measure_eq_lem_882 E hp)
  rw [sum_mem_lem_2088 E.PolynomialRingsNs1248 (fun a => d.logSumDef_18 ν ((E.convex_measure_eq_lem_120 (primeDef p)).step a))] at hD
  have h0 : d.logSumDef_18 ν (E.polynomialRingsDef_1168 0) = 0 := (congrArg _ (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥)).trans (d.convex_measure_eq_zero_lem_26 ν)
  have hB : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_comm).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [← Finset.mul_sum, MatrixLinearNs110.padicValLogPrimeDef, MatrixLinearNs110.sum_mem_of_prime_lem_12 ℓ (convex_measure_eq_lem_882 E hp) _ ((A.pl ℓ).abs_eq_zero_lem_218 _ (E.z v)).2.1,
      sum_mem_lem_2088 E.PolynomialRingsNs1248 (fun a => A.primePrimeDef_26 ℓ ((E.convex_measure_eq_lem_120 (primeDef p)).step a) _)]
  have hm := log_abs_le_lem_158 E.PolynomialRingsNs1248
  push_cast at hm hsum
  linarith

theorem witt_subspace_le_of_coprime_lem_2 (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) {j : ℕ} (hj : j < 2 * E.PolynomialRingsNs1248) :
    d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤
      j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) + 0 + 3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := by
  have h := matrix_linear_le_of_coprime_lem_6 d hc (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin (j + 1))
  rw [matrix_linear_eq_lem_11474 E hp j] at h
  linarith [mono_abs_le_lem_30 (show j + 2 ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega), combinatorics_graph_le_lem_294 (j + 2)]

theorem log_abs_le_lem_182 (hp : E.MatrixLinearNs2764 (primeDef p)) {v : Fin k} (core_arithmetic_eq_lem_15176 : E.submoduleZmodDef_2 v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.PolynomialRingsNs1248) :
    d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤ j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) +
      (d.matrixDef_590 (matrixDef_310 (E.z v) (E.R v)) (matrixDef_836 (p.2 / p.1) (E.R v)) ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) -
        ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [WittSubspaceNs624.u, core_arithmetic_eq_lem_15176] using matrix_linear_ne_zero_lem_648 E hp v
  have hle := log_abs_le_lem_54 d h₀ h (E.fin v) (E.int v)
    (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin (j + 1)) (matrix_linear_eq_lem_7040 E core_arithmetic_eq_lem_15176 (j + 1))
  rw [matrix_linear_eq_lem_11474 E hp j] at hle
  have hR : E.R v ≤ E.PolynomialRingsNs1248 := Finset.single_le_sum (fun w _ => Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [mono_abs_le_lem_30 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega)]

theorem log_abs_sum_mem_lem_8 {y : A.M.F} {R' : ℕ} (hy : ConvexMeasureNs836 y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 x R) (y.step (R' - j)) -
      ConvexMeasureNs826.matrixLinearDef_900 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.logAbsSumDef_2 y z R' R x - (R' + y.integrable_integral_eq_of_tendsto_lem) * ((R - z.integrable_integral_eq_of_tendsto_lem) * Real.log |(x : ℝ)|) := by
  rw [ConvexMeasureNs62.logAbsSumDef_2, sum_mem_lem_2088 R' (fun a => d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 x R) (y.step a) -
      ConvexMeasureNs826.matrixLinearDef_900 (y.step a) * (z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)|)), ← sum_mem_lem_1156 hy, Finset.sum_mul,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end WittSubspaceNs838
end PlacedTensorLiouville
