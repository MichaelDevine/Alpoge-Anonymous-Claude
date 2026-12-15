module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs2062 L]

theorem core_arithmetic_le_lem_3852 {a b : L} (h : a ≤ b) : val a ≤ val b := ConvexMeasureNs2062.strict.monotone h

theorem core_arithmetic_eq_lem_2424 (a b : L) : convexMeasureDef_34 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b
  rw [convexMeasureDef_34]; linarith

theorem abs_le_lem_1190 (a b : L) : 0 ≤ convexMeasureDef_34 a b :=
  sub_nonneg.2 (core_arithmetic_le_lem_3852 (inf_le_left.trans le_sup_left))

theorem abs_le_lem_2328 (a b : L) : |val a - val b| ≤ convexMeasureDef_34 a b := by
  have h₁ := core_arithmetic_le_lem_3852 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := core_arithmetic_le_lem_3852 (inf_le_right : a ⊓ b ≤ b)
  rw [core_arithmetic_eq_lem_2424, abs_le]
  constructor <;> linarith

theorem core_arithmetic_le_lem_2664 (a b c : L) : convexMeasureDef_34 (a ⊔ c) (b ⊔ c) + convexMeasureDef_34 (a ⊓ c) (b ⊓ c) ≤ convexMeasureDef_34 a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    core_arithmetic_le_lem_3852 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    core_arithmetic_le_lem_3852 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (a ⊔ b) c
  have h₄ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (a ⊓ b) c
  rw [convexMeasureDef_34, convexMeasureDef_34, convexMeasureDef_34, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem core_arithmetic_le_lem_3204 (a b a' b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') + convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have h₁ := core_arithmetic_le_lem_2664 a b a'
  have h₂ := core_arithmetic_le_lem_2664 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_le_lem_942 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ convexMeasureDef_34 a b := by
  have h₁ := core_arithmetic_le_lem_2664 a b u
  have h₂ := abs_le_lem_1190 (a ⊔ u) (b ⊔ u)
  have h₃ := abs_le_lem_2328 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem core_arithmetic_le_lem_6748 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := core_arithmetic_le_lem_3852 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem core_arithmetic_le_lem_1416 (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := abs_le_lem_942 u a b
  rw [convex_measure_eq_lem_1834 h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end ConvexMeasureNs2062

namespace CoreArithmeticExtendNs4
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem core_arithmetic_le_lem_3648 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ConvexMeasureNs2062.convex_measure_le_lem_460 bot_le (h.trans_eq CoreArithmeticExtendNs4.val_bot.symm)).symm

theorem core_arithmetic_eq_lem_6356 {a : L} (h : mass_2 L ≤ val a) : a = ⊤ := ConvexMeasureNs2062.convex_measure_le_lem_460 le_top h

end CoreArithmeticExtendNs4
end PlacedTensorLiouville
