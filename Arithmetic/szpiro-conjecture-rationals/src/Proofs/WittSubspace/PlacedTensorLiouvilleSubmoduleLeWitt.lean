module

public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart3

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
  classical
  have convex_measure_eq_lem_7024 := d.log_sum_le_of_matrix_prime_lem ν (matrixDef_770 p (j + 1)) (witt_subspace_le_lem_1076 _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := matrix_linear_le_of_coprime_lem_4 d ν hc (witt_subspace_le_lem_1076 _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (padic_val_le_lem_8 ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, matrix_linear_eq_lem_1350 E hp, matrix_linear_eq_lem_11474 E hp] at convex_measure_eq_lem_7024
  simp only [matrix_linear_eq_lem_11474 E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValInt ℓ (E.u v p) * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem log_card_sum_le_lem_2 (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.PolynomialRingsNs1248, d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤
      j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) + V j + 3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) :
    d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + ht p * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
      (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) * ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), V j -
      d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (primeDef p)) := by
  have int := convex_measure_eq_lem_882 E hp
  set y := E.convex_measure_eq_lem_120 (primeDef p)
  set L := ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.primePrimeDef_26 ℓ (y.step (E.PolynomialRingsNs1248 - j))
    ((A.pl ℓ).nu_2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ((d.logSumDef_18 ν (E.polynomialRingsDef_1168 (j + 1)) - d.logSumDef_18 ν (E.polynomialRingsDef_1168 j)) +
      ht p * (ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 (y.step (E.PolynomialRingsNs1248 - j))) + ConvexMeasureNs826.matrixLinearDef_900 (y.step (E.PolynomialRingsNs1248 - j)) * L -
      5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (b j + V j + d.logSumDef_18 ν (y.step (E.PolynomialRingsNs1248 - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [submodule_le_of_witt_mvpoly_lem d E ν hc hp hd hν j, hV j hj, mono_abs_le_lem_30 (show 2 * j + 1 ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega)]
  have artin_galois_prop_lem_1946 : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [padicValLogPrimeDef, sum_mem_of_prime_lem_12 ℓ int _ ((A.pl ℓ).abs_eq_zero_lem_218 _ 0).2.1, ← Finset.mul_sum,
      sum_mem_lem_2088 _ fun a => A.primePrimeDef_26 ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), d.logSumDef_18 ν (y.step (E.PolynomialRingsNs1248 - j)) = -d.logSumDef_14 ν y := by
    rw [d.sum_mem_lem_882 ν (witt_subspace_eq_lem_3204 _ E.fin _) int, neg_neg, sum_mem_lem_2088 _ fun a => d.logSumDef_18 ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * coreArithmeticDef_2634 _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.logSumDef_18 ν (E.polynomialRingsDef_1168 j), CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥, d.convex_measure_eq_zero_lem_26,
    sum_mem_lem_1194 E hp, sum_mem_lem_1156 int, artin_galois_prop_lem_1946, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [log_abs_le_lem_158 E.PolynomialRingsNs1248]

theorem witt_subspace_le_of_coprime_lem_2 (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) {j : ℕ} (hj : j < 2 * E.PolynomialRingsNs1248) :
    d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤
      j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) + 0 + 3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := by
  have convex_measure_eq_lem_7024 := matrix_linear_le_of_coprime_lem_6 d hc (witt_subspace_le_lem_1076 _ E.fin (j + 1))
  rw [matrix_linear_eq_lem_11474 E hp] at convex_measure_eq_lem_7024
  linarith [mono_abs_le_lem_30 (show j + 2 ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega), combinatorics_graph_le_lem_294 (4 * E.PolynomialRingsNs1248 + 1)]

theorem log_abs_le_lem_182 (hp : E.MatrixLinearNs2764 (primeDef p)) {v : Fin k} (core_arithmetic_eq_lem_15176 : E.submoduleZmodDef_2 v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.PolynomialRingsNs1248) :
    d.convex_measure_eq_lem_7024 (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤ j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) +
      (d.matrixDef_590 (matrixDef_310 (E.z v) (E.R v)) (matrixDef_836 (p.2 / p.1) (E.R v)) ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) -
        ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [WittSubspaceNs624.u, core_arithmetic_eq_lem_15176] using matrix_linear_ne_zero_lem_648 E hp v
  have range : E.R v ≤ E.PolynomialRingsNs1248 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have convex_measure_eq_lem_7024 := log_abs_le_lem_54 d h₀ h (E.fin v) (E.int v) (witt_subspace_le_lem_1076 _ E.fin (j + 1)) (matrix_linear_eq_lem_7040 E core_arithmetic_eq_lem_15176 _)
  rw [matrix_linear_eq_lem_11474 E hp] at convex_measure_eq_lem_7024
  linarith [mono_abs_le_lem_30 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega)]

theorem log_abs_sum_mem_lem_8 {y : A.M.F} {R' : ℕ} (hy : ConvexMeasureNs836 y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 x R) (y.step (R' - j)) -
      ConvexMeasureNs826.matrixLinearDef_900 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.logAbsSumDef_2 y z R' R x - (R' + y.integrable_integral_eq_of_tendsto_lem) * ((R - z.integrable_integral_eq_of_tendsto_lem) * Real.log |(x : ℝ)|) := by
  rw [ConvexMeasureNs62.logAbsSumDef_2, sum_mem_lem_2088 _ fun a => d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 x R) (y.step a) -
    ConvexMeasureNs826.matrixLinearDef_900 (y.step a) * (z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mem_lem_1156 hy]
  ring

end WittSubspaceNs838
end PlacedTensorLiouville
