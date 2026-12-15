import Proofs.WittSubspace.CoreArithmeticNs216ExpInjAbsPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe

open scoped NNReal BigOperators

namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CombinatoricsGraphNs846
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem sum_mem_lem_182 (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, core_arithmetic_eq_of_matrix_lem_476 a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Heights.core_arithmetic_eq_of_matrix_lem_476
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem sum_mem_lem_2074 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    mass_2 n κ a = κ * ∑ l ∈ Finset.range n, (core_arithmetic_eq_of_matrix_lem_476 a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (sum_mem_lem_182 n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, Heights.mass_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem combinatorics_graph_le_lem_288 : IsWittSubspaceLePred198 := by
  intro n κ a a' hκ absDef_184
  simp only [sum_mem_lem_2074]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (core_arithmetic_eq_of_matrix_lem_476 a l : ℝ) - core_arithmetic_eq_of_matrix_lem_476 a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (absDef_184 l).1)
  have h1 : ∀ l ∈ Finset.range n, (core_arithmetic_eq_of_matrix_lem_476 a l : ℝ) - core_arithmetic_eq_of_matrix_lem_476 a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (absDef_184 l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((core_arithmetic_eq_of_matrix_lem_476 a l : ℝ) - core_arithmetic_eq_of_matrix_lem_476 a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem combinatorics_graph_eq_lem_2086 (hoff : IsWittSubspaceEqPred1260) : CoreArithmeticNs714 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.MatrixLinearNs2764 (primeDef s) := hoff F s hs
  have PolynomialRingsNs1248 : F.E.PolynomialRingsNs1248 = k * ρ := by
    simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨MatrixLinearNs110.witt_subspace_eq_lem_3204 F.E.toData2 F.E.fin (primeDef s), ?_, ?_, ?_⟩
  · have h := WittSubspaceNs838.convex_measure_eq_lem_882 F.E off
    rw [PolynomialRingsNs1248] at h
    exact h
  · show (F.E.convex_measure_eq_lem_120 (primeDef s)).integrable_integral_eq_of_tendsto_lem = k * y.integrable_integral_eq_of_tendsto_lem
    rw [WittSubspaceNs838.sum_eq_lem_2154 F.E off]
    have e : ∀ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := fun v => by
      rw [F.convexMeasureDef_462 v]
      exact ConvexMeasureNs210.convex_measure_eq_lem_6816 A.toConvexMeasureNs210 (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.val_fld_4722 F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.convexMeasureDef_462 v]
      exact d.convex_measure_eq_lem_2552 (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, PolynomialRingsNs1248,
        F.convex_measure_eq_lem_4866] at h
    show d.D (F.E.convex_measure_eq_lem_120 (primeDef s)) ≤ _
    unfold SchemesCurvesNs262.witt_subspace_eq_lem_40
    push_cast at h ⊢
    linarith

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CombinatoricsGraphNs846
