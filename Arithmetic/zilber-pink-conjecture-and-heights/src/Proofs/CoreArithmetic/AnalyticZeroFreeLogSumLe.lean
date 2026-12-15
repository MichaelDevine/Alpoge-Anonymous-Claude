module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart12
public import Proofs.MatrixLinear.AnalyticZeroFreeElementsMatrixEq1254
public import Proofs.MatrixLinear.CoreArithmeticNs2030MatrixDetNe

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

variable {A : MatrixLinearNs110} {k : ℕ}

theorem log_sum_le_lem_194 (d : ConvexMeasureNs62 A) (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : CoreArithmeticNs3414 E s W) (n : ℤ) :
    d.deg (polyDef_126 E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2))) -
        36 * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (polyDef_126 E s (n + 1) (3 * ∑ v, s v + 1)) := by
  have h := CoreArithmeticNs2030.log_sum_le_lem_154 d hk E h₀ hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by ring] at h
  have hsum : ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) =
      ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
  rw [hsum] at h
  exact h

end AnalyticZeroFree
