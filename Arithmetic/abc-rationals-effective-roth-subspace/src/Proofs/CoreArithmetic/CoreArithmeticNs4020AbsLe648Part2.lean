import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLe

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2856

variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ}

theorem abs_le_lem_648 (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) (r : CoreArithmeticNs632.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.convexMeasureDef_4 y) ≤ e) : ConvexMeasureNs650 {v : S.W.M.F | dist r (S.convexMeasureDef_4 v) ≤ e} := by
  have iso : Isometry S.convexMeasureDef_4 := ConvexMeasureNs826.convex_measure_eq_lem_3730 S.φ S.matrixLinearDef_900
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [convex_measure_eq_lem_2566 iso a b ht]
  have cn := convex_measure_le_lem_3406 (S.convexMeasureDef_4 a) (S.convexMeasureDef_4 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (polynomial_rings_eq_lem_2166 (S.convexMeasureDef_4 a) (S.convexMeasureDef_4 b) t) ^ 2 ≤ e ^ 2 := by
    have polynomialRingsDef_692 := pow_le_pow_left₀ dist_nonneg ha 2
    have artin_galois_le_lem_2234 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.convexMeasureDef_4 a) (S.convexMeasureDef_4 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end CoreArithmeticNs2856

theorem core_arithmetic_eq_lem_9854 : CoreArithmeticNs2856 := by
  intro p _ _ CoreArithmeticNs632 n lam η e Γ Δ S Z T y r IsConvexMeasureExistsPred82 hT hy h
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hT
  have one : dist r (S.convexMeasureDef_4 y) ≤ e := by simpa using h 1 rfl
  exact CoreArithmeticNs3634.core_arithmetic_mem_of_disjoint_lem (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.convex_measure_prop_lem_1182 matrix_eq_zero_lem_168).mono Finset.subset_union_right)
    (CoreArithmeticNs2856.abs_le_lem_648 S r one) fun g _ hg _ _ => h g hg

end Arithmetic2.E.CoreArithmeticNs4020
