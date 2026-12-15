import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTot
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime
import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ}

private theorem sum_mem_lem_108 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

private theorem log_sum_le_of_prime_lem_4 (E : WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Finset Nat.Primes)
    (e : ℕ) :
    ∑ ℓ ∈ s, A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) * Real.log ℓ ≤
      d.deg (E.polynomialRingsDef_1168 e) - d.deg (E.polynomialRingsDef_1168 (e + 1)) + d.deg ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) +
        4 * coreArithmeticDef_2634 (2 * e + 2) := by
  have word := witt_subspace_le_lem_1076 E.toData2 E.fin
  have part : ∑ ℓ ∈ s, A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) * Real.log ℓ ≤
      A.tau_2 (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (log_prime_eq_of_matrix_lem (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : primeDef (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [primeDef]
  have im : IsAbsExistsPred156 (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) =
      (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e) := by
    simpa [hq] using WittSubspaceNs838.matrix_linear_eq_lem_11474 (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := WittSubspaceNs806.combinatorics_graph_le_lem_574 d (word (e + 1))
  have mul := WittSubspaceNs806.combinatorics_graph_le_lem_504 d (word e)
  have h₁ : coreArithmeticDef_2634 (e + 1 + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  have h₂ : coreArithmeticDef_2634 (2 * e + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, WittSubspaceNs806.combinatorics_graph_eq_lem_6006 E h₀, im] at ev
  linarith

theorem log_sum_le_of_prime_lem_12 (E : WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ * Real.log ℓ ≤ logSumDef_8 d E := by
  have word := witt_subspace_le_lem_1076 E.toData2 E.fin
  have hq : primeDef (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [primeDef]
  have convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 := by
    simpa [hq] using WittSubspaceNs838.convex_measure_eq_lem_882 (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.sum_mem_lem_882 (ConvexMeasureNs.triv A) (witt_subspace_eq_lem_3204 E.toData2 E.fin (0, 1)) convexMeasureDef_462
  simp only [d.convex_measure_eq_zero_lem_158, d.convex_measure_eq_lem_5944] at hD
  have lhs : ∑ ℓ ∈ s, WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      ∑ ℓ ∈ s, A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) * Real.log ℓ := by
    simp only [WittSubspaceNs806.IsPrimeSumPrimeLePred, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.convex_measure_eq_zero_lem_348 (E.fin v)
  rw [logSumDef_8, lhs]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · have h_step_hyp_26934 : d.D (E.convex_measure_eq_lem_120 (0, 1)) = 0 := by simp [hD, hR]
    simp only [h_step_hyp_26934, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      ∑ ℓ ∈ s, A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) * Real.log ℓ ≤
        (d.deg (E.polynomialRingsDef_1168 e) - d.deg (E.polynomialRingsDef_1168 (e + 1))) +
          d.deg ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) + 4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := fun e he => by
    have step := log_sum_le_of_prime_lem_4 d E h₀ s e
    have submodule_mem_lem_284 : coreArithmeticDef_2634 (2 * e + 2) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := mono_abs_le_lem_30 (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), d.deg ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) =
      -d.D (E.convex_measure_eq_lem_120 (0, 1)) := by
    rw [sum_mem_lem_108, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have artinGaloisDef_1432 := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR (e := 2 * E.PolynomialRingsNs1248) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at artinGaloisDef_1432
  have top := d.nonpos _ (word 0)
  have matrix_linear_le_lem_536 := WittSubspaceNs806.log_abs_le_lem_158 hR (WittSubspaceNs806.convex_measure_eq_zero_lem_708 E hR)
  linarith

end ExplicitBounds.CoreArithmeticNs2618
