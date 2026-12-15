import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace CoreArithmeticNs2498
variable {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem card_norm_abs_eq_zero_lem (C : A.CoreArithmeticNs2430 k R H N z) (v : Fin k) (a b : A.F) : C.E.matrix_linear_prop_of_mvpoly_poly_lem_16 v (a, b) = a - (N v : A.F) * b := by
  simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, C.E.cast v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22]
  ring

theorem IsTensorLiouvilleLtPred (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.MatrixLinearNs2764 ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [card_norm_abs_eq_zero_lem, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem core_arithmetic_eq_lem_22978 (C : A.CoreArithmeticNs2430 k R H N z) {a b : A.F} (hp : C.E.MatrixLinearNs2764 (a, b)) : C.E.MatrixLinearNs2764 (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [card_norm_abs_eq_zero_lem] at h ⊢
    linear_combination -h

theorem combinatorics_graph_eq_lem_4562 (C : A.CoreArithmeticNs2430 k R H N z) : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]

theorem core_arithmetic_eq_lem_22276 (s : A.CoreArithmeticNs16) (Q e : ℕ) :
    matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e) = ConvexMeasureNs2026.matrixDef_770 ((s : A.F), (Q : A.F)) e := by
  rw [matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_11462]
  simp

theorem core_arithmetic_eq_lem_8450 (s : A.CoreArithmeticNs16) (Q e : ℕ) :
    matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e) = ConvexMeasureNs2026.matrixDef_328 (Q : A.F) (-(s : A.F)) e := by
  rw [matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_4606]
  simp

theorem fin (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) : A.ConvexMeasureReductionNs2 (C.E.convex_measure_eq_lem_120 p) := by
  rw [← C.E.convex_measure_ne_zero_lem_170 hp]
  refine ⟨(C.E.matrix_linear_eq_lem_9752.image (·.convex_measure_eq_lem_120 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_4358, C.E.matrix_linear_eq_lem_7538 _ hp.1]
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) _ _).1

theorem abs_lt_lem_104 (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) : ConvexMeasureNs2026.ConvexMeasureNs836 (C.E.convex_measure_eq_lem_120 p) (k * R) := by
  rw [← C.E.convex_measure_ne_zero_lem_170 hp, ← combinatorics_graph_eq_lem_4562 C]
  exact C.E.convex_measure_eq_lem_882 hp.1

theorem integrable_integral_eq_of_tendsto_lem (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) : (C.E.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = ∑ v, (z v).integrable_integral_eq_of_tendsto_lem := by
  rw [← C.E.convex_measure_ne_zero_lem_170 hp, C.E.sum_eq_lem_2154 hp.1]
  simp [C.convexMeasureDef_462]

theorem mvpoly_poly_le_lem (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.polynomialRingsDef_1168 (j + 1) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.polynomialRingsDef_1168 j).map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) j)) := by
  have hp := IsTensorLiouvilleLtPred C hs hQ
  rw [core_arithmetic_eq_lem_22276, core_arithmetic_eq_lem_8450, ConvexMeasureNs2026.matrix_linear_prop_lem_1500 hp.1, ← C.E.det_eq_lem_368 (core_arithmetic_eq_lem_22978 C hp) j, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28,
    inf_comm]

theorem tensor_liouville_eq_lem_710 (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.polynomialRingsDef_1168 (j + 1)).map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) =
      (coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := IsTensorLiouvilleLtPred C hs hQ
  have idx : C.E.IsArtinGaloisLtPred2 ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, combinatorics_graph_eq_lem_4562, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [coreArithmeticDef_210, C.E.matrix_linear_eq_lem_7882 hp, core_arithmetic_eq_lem_22276]
  exact congrArg (fun e => (C.E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixDef_770 ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_mem_lem_1626 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_lem_1304 (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (ConvexMeasureNs826.matrixLinearDef_900 (C.E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 ((C.E.convex_measure_eq_lem_120 p).step ((k * R : ℕ) - (j : ℝ)))) =
      norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.sum_mem_lem_2044 hp.1, C.E.convex_measure_ne_zero_lem_170 hp, combinatorics_graph_eq_lem_4562 C]
  rw [(abs_lt_lem_104 C hp).finrank_abs_zmod_eq_lem, A.mass_2, mul_one, Finset.sum_sub_distrib, sum_mem_lem_1626, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end CoreArithmeticNs2498

theorem core_arithmetic_eq_lem_3302 : CoreArithmeticNs2498 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := CoreArithmeticNs2498.IsTensorLiouvilleLtPred C hs hQ
  ⟨CoreArithmeticNs2498.fin C hp, CoreArithmeticNs2498.abs_lt_lem_104 C hp, CoreArithmeticNs2498.integrable_integral_eq_of_tendsto_lem C hp,
    fun j => ⟨CoreArithmeticNs2498.mvpoly_poly_le_lem C hs hQ j, CoreArithmeticNs2498.tensor_liouville_eq_lem_710 C hs hQ j⟩, CoreArithmeticNs2498.sum_mem_lem_1304 C hp⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
