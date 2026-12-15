module
public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmetic740
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.MatrixLinearNs620

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_le_lem_2314 {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (matrixCoeffDef_6 ((X : K[X]) ^ k) e q) ≤ (convexMeasureDef_428 (0 : M.F) q).step (k : ℝ) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, -, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
  rw [convex_measure_eq_lem_6914, matrix_linear_iff_lem_502]
  intro j
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [matrix_sum_iff_lem_12]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.MatrixLinearNs620
