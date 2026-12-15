module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace CoreArithmeticContinuityNs
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem sum_mem_of_zmod_lem_28 (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : zmodZmodDef_100 p y (linear_recurrence_le_lem p t) = y t :=
  congrArg y (Function.leftInverse_invFun (linear_recurrence_le_lem p).injective t)

theorem sum_mem_lem_1756 (g : OnePoint K → ℝ) : ∑ v ∈ zmodZmodDef_272 p K, g v = ∑ t, g (linear_recurrence_le_lem p t) := Finset.sum_map ..

theorem sum_zmod_eq_lem_22 (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem card_sum_zmod_eq_lem (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_zmod_eq_lem_22, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem polynomial_rings_prop_of_sum_lem_40 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sum_zmod_eq_lem_22, mul_add]

variable [Infinite K]

theorem sum_eq_of_zmod_lem_10 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) (s : OnePoint K) :
    (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R s).integrable_integral_eq_of_tendsto_lem = ∑ t, (y t).integrable_integral_eq_of_tendsto_lem := by
  have convexMeasureDef_462 : ∀ v, (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).z v = zmodZmodDef_100 p y ((zmodZmodDef_272 p K).equivFin.symm v).1 := fun v =>
    (hy _).convex_measure_eq_lem_3002
  rw [cardDef_78, Data2.sum_eq_lem_2154 _ (convex_measure_ne_zero_lem_80 s)]
  simp only [convexMeasureDef_462]
  rw [(zmodZmodDef_272 p K).equivFin.symm.sum_comp fun v => (zmodZmodDef_100 p y v.1).integrable_integral_eq_of_tendsto_lem,
    Finset.sum_coe_sort _ fun v => (zmodZmodDef_100 p y v).integrable_integral_eq_of_tendsto_lem, sum_mem_lem_1756]
  simp only [sum_mem_of_zmod_lem_28]

omit [Infinite K] in
theorem combinatorics_graph_eq_of_matrix_det_lem_6 (b : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : ConvexMeasureNs20 M) (s : OnePoint K) :
    (b.convexMeasureDef_436 g hg c).integrable_integral_eq_of_tendsto_lem = (b.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)).integrable_integral_eq_of_tendsto_lem := by
  simp only [FilteredRingGrading.integral_le_lem_112, CoreArithmeticNs2430.convexMeasureDef_436, CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.matrix_eq_of_det_lem_4 hg,
    MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s)]

variable (P : Plane p M)

theorem sum_zmod_eq_lem_54 (j : OnePoint (ZMod p)) : (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem :=
  (sum_eq_of_zmod_lem_10 (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sum_zmod_eq_lem_22 _)

theorem zmod_prop_of_sum_lem_14 (a b : ZMod p) :
    (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem = (P.z OnePoint.infty b).integrable_integral_eq_of_tendsto_lem + ∑ s : ZMod p, (P.z s (a + s * b)).integrable_integral_eq_of_tendsto_lem :=
  (sum_eq_of_zmod_lem_10 (fun t => by cases t <;> exact P.int _ _) _).trans (sum_zmod_eq_lem_22 _)

theorem matrix_linear_eq_zero_lem_978 (j : OnePoint (ZMod p)) : (P.H j).integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem :=
  (combinatorics_graph_eq_of_matrix_det_lem_6 _ _ _ OnePoint.infty).trans (sum_zmod_eq_lem_54 P j)

theorem sum_eq_lem_2062 (hH : ∀ j, ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R)) :
    P.ConvexMeasureNs86.integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem := by
  rw [Plane.ConvexMeasureNs86, FilteredRingGrading.convex_measure_eq_lem_1062, sum_eq_of_zmod_lem_10 hH, FilteredRingGrading.integral_le_lem_12]
  simp only [matrix_linear_eq_zero_lem_978, Finset.sum_add_distrib, card_sum_zmod_eq_lem, NNReal.coe_natCast]
  linear_combination p * P.c.matrix_linear_eq_lem_3368.convex_measure_eq_zero_lem_692

theorem sum_eq_lem_878 : ∑ j, (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem + ∑ a, ∑ b, (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem =
    (p + 1) * (P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem) := by
  simp only [sum_zmod_eq_lem_54, zmod_prop_of_sum_lem_14]
  rw [polynomial_rings_prop_of_sum_lem_40 fun j a => (P.z j a).integrable_integral_eq_of_tendsto_lem, Finset.sum_add_distrib, card_sum_zmod_eq_lem]
  ring

end CoreArithmeticContinuityNs
end PlacedTensorLiouville.MatrixLinearNs370
