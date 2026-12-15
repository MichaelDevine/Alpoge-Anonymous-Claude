module
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace CoreArithmeticContinuityNs
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem sum_mem_of_zmod_lem_28 (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : zmodZmodDef_100 p y (linear_recurrence_le_lem p t) = y t :=
  congrArg y (Function.leftInverse_invFun (linear_recurrence_le_lem p).injective t)
theorem sum_mem_lem_1756 (g : OnePoint K → ℝ) : ∑ v ∈ zmodZmodDef_272 p K, g v = ∑ t, g (linear_recurrence_le_lem p t) :=
  Finset.sum_map _ _ _
theorem sum_zmod_eq_lem_22 (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem card_sum_zmod_eq_lem (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_zmod_eq_lem_22, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem polynomial_rings_prop_of_sum_lem_40 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, sum_zmod_eq_lem_22 (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem sum_eq_of_zmod_lem_10 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) (s : OnePoint K) :
    (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R s).integrable_integral_eq_of_tendsto_lem = ∑ t, (y t).integrable_integral_eq_of_tendsto_lem := by
  delta cardDef_78
  rw [Data2.sum_eq_lem_2154 _ (convex_measure_ne_zero_lem_80 s)]
  delta cardDef_34
  rw [Fintype.sum_equiv (zmodZmodDef_272 p K).equivFin.symm _ (fun v => (convex_measure_eq_lem_3002 R (zmodZmodDef_100 p y v.1)).integrable_integral_eq_of_tendsto_lem)
      fun _ => rfl, Finset.sum_coe_sort (zmodZmodDef_272 p K) fun v => (convex_measure_eq_lem_3002 R (zmodZmodDef_100 p y v)).integrable_integral_eq_of_tendsto_lem, sum_mem_lem_1756]
  exact Finset.sum_congr rfl fun t _ => by rw [sum_mem_of_zmod_lem_28, (hy t).convex_measure_eq_lem_3002]
omit [Infinite K] in
theorem combinatorics_graph_eq_of_matrix_det_lem_6 (b : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : ConvexMeasureNs20 M) (s : OnePoint K) :
    (b.convexMeasureDef_436 g hg c).integrable_integral_eq_of_tendsto_lem = (b.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)).integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.integral_le_lem_112, FilteredRingGrading.integral_le_lem_112]
  congr 1 with a
  delta CoreArithmeticNs2430.convexMeasureDef_436 CoreArithmeticNs2430.convex_measure_eq_lem_120
  simp only [ConvexMeasureRingNs.convex_measure_eq_lem_1106, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s), MatrixLinearNs1896.matrix_eq_of_det_lem_4 hg]
variable (P : Plane p M)
theorem sum_zmod_eq_lem_54 (j : OnePoint (ZMod p)) : (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem := by
  have hy (t : OnePoint (ZMod p)) : ConvexMeasureNs836 (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (sum_eq_of_zmod_lem_10 hy OnePoint.infty).trans (sum_zmod_eq_lem_22 _)
theorem zmod_prop_of_sum_lem_14 (a b : ZMod p) :
    (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem = (P.z OnePoint.infty b).integrable_integral_eq_of_tendsto_lem + ∑ s : ZMod p, (P.z s (a + s * b)).integrable_integral_eq_of_tendsto_lem := by
  have hy (t : OnePoint (ZMod p)) : ConvexMeasureNs836 (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (sum_eq_of_zmod_lem_10 hy OnePoint.infty).trans (sum_zmod_eq_lem_22 _)
theorem matrix_linear_eq_zero_lem_978 (j : OnePoint (ZMod p)) : (P.H j).integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem :=
  (combinatorics_graph_eq_of_matrix_det_lem_6 _ _ _ OnePoint.infty).trans (sum_zmod_eq_lem_54 P j)
theorem sum_eq_lem_2062 (hH : ∀ j, ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R)) :
    P.ConvexMeasureNs86.integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem := by
  delta Plane.ConvexMeasureNs86
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, sum_eq_of_zmod_lem_10 hH, P.c.matrix_linear_eq_lem_3368.integrable_integral_eq_of_tendsto_lem,
    Finset.sum_congr rfl fun j _ => matrix_linear_eq_zero_lem_978 P j, Finset.sum_add_distrib, card_sum_zmod_eq_lem, NNReal.coe_natCast]
  ring
theorem sum_eq_lem_878 : ∑ j, (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem + ∑ a, ∑ b, (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem =
    (p + 1) * (P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem) := by
  rw [Finset.sum_congr rfl fun j _ => sum_zmod_eq_lem_54 P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => zmod_prop_of_sum_lem_14 P a b,
    polynomial_rings_prop_of_sum_lem_40 fun j a => (P.z j a).integrable_integral_eq_of_tendsto_lem, Finset.sum_add_distrib, card_sum_zmod_eq_lem]
  ring

end CoreArithmeticContinuityNs
end PlacedTensorLiouville.MatrixLinearNs370
