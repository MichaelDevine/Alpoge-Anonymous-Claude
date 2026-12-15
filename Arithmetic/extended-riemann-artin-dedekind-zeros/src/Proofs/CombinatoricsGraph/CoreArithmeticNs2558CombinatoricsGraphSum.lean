module

public import Proofs.CoreArithmetic.CoreArithmeticNs2558LogAbsSum

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem combinatorics_graph_prop_of_sum_lem_74 (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.coreArithmeticDef_12 c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.coreArithmeticDef_12 c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.coreArithmeticDef_12 c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => sum_eq_lem_854 F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem log_abs_sum_mem_lem_6 (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), IsLogAbsSumNeZeroPred2 F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) +
        (∑ w, F.MatrixLinearNs596 w) * (∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), IsLogAbsSumNeZeroPred2 F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * F.MatrixLinearNs596 w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.ackermannBound v n := by
    simp only [IsLogAbsSumNeZeroPred2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * F.MatrixLinearNs596 w =
      (∑ w, F.MatrixLinearNs596 w) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.ackermannBound v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558
