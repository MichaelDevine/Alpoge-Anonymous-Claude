module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs2062 L]

theorem core_arithmetic_le_lem_3852 {a b : L} (h : a ≤ b) : val a ≤ val b := convex_measure_le_lem_2072 h

theorem core_arithmetic_eq_lem_2424 (a b : L) : convexMeasureDef_34 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := matrix_linear_exists_of_matrix_lem_30 a b
  unfold convexMeasureDef_34
  linarith

theorem abs_le_lem_1190 (a b : L) : 0 ≤ convexMeasureDef_34 a b := convex_measure_le_lem_3026 a b

theorem abs_le_lem_2328 (a b : L) : |val a - val b| ≤ convexMeasureDef_34 a b := abs_le_lem_772 a b

theorem core_arithmetic_le_lem_2664 (a b c : L) : convexMeasureDef_34 (a ⊔ c) (b ⊔ c) + convexMeasureDef_34 (a ⊓ c) (b ⊓ c) ≤ convexMeasureDef_34 a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := matrix_linear_exists_of_matrix_lem_30 (a ⊔ b) c
  have log_sum_prod_exists_lem := matrix_linear_exists_of_matrix_lem_30 (a ⊓ b) c
  have l1 := convex_measure_le_lem_2072 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have sqrtNormIntegralDef := convex_measure_le_lem_2072 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold convexMeasureDef_34
  rw [e1, e2]
  linarith

theorem core_arithmetic_le_lem_3204 (a b a' b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') + convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have h1 := core_arithmetic_le_lem_2664 a b a'
  have h2 := core_arithmetic_le_lem_2664 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_le_lem_942 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ convexMeasureDef_34 a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (abs_le_lem_772 _ _).trans (mono_le_lem_122 a b u)

theorem core_arithmetic_le_lem_6748 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := matrix_linear_exists_of_matrix_lem_30 (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := convex_measure_le_lem_2072 (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem core_arithmetic_le_lem_1416 (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := matrix_linear_exists_of_matrix_lem_30 (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := convex_measure_le_lem_2072 (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end ConvexMeasureNs2062

namespace CoreArithmeticExtendNs4
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem core_arithmetic_le_lem_3648 {a : L} (h : val a ≤ 0) : a = ⊥ := convex_measure_le_lem_4276 h

theorem core_arithmetic_eq_lem_6356 {a : L} (h : mass_2 L ≤ val a) : a = ⊤ := convex_measure_le_lem_2720 h

end CoreArithmeticExtendNs4
end PlacedTensorLiouville
