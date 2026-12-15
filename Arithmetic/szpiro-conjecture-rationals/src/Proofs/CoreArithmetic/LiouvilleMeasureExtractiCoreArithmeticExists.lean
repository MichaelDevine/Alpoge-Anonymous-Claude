module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticSum
import Proofs.CoreArithmetic.CoreArithmeticNs68CoreArithmeticEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem core_arithmetic_exists_of_log_surj_lem (F : Flat) [Nonempty V] {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → EuclideanPlaneR2) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlaneR2), Function.Surjective node →
      s + (∑ b, integralDef_36 (IsAbsLePred4 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (core_arithmetic_eq_lem_4396 (T.coreArithmeticDef_24 node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) := by
  rcases (convex_measure_le_lem_3032 y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, coeff_ne_zero_of_val_lem, zmodDef_48⟩ := tensor_liouville_exists_lem_60 F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, coeff_ne_zero_of_val_lem, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) zmodDef_48⟩
    linarith [CoreArithmeticNs68.core_arithmetic_le_of_log_surj_lem F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, convex_measure_eq_lem_5086]
    exact convex_measure_le_lem_4282 (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have h_step_hyp_52066 : ∀ b : B, IsAbsLePred4 id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.matrix_linear_prop_lem_2592 _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [h_step_hyp_52066, convex_measure_eq_zero_lem_936, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, coeff_ne_zero_of_val_lem⟩ := CoreArithmeticNs68.core_arithmetic_exists_lem_322 (CoreArithmeticNs68.core_arithmetic_ne_zero_lem_650 h0 1)
  exact ⟨1, one_pos, u, θ, hθ, coeff_ne_zero_of_val_lem, le_trans (by simp only [Nat.cast_one]; linarith) (F.tensor_liouville_le_lem_6 _)⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
