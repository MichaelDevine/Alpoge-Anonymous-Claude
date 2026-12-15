import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem artin_galois_prop_lem_720 {n M : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (C : CoreArithmeticNs1920 n ℤ) (h : MatrixLinearNs774 M A B) : MatrixLinearNs774 M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem core_arithmetic_eq_lem_24950 {n : ℕ} (γ δ : matrixLinearDef_768 n) (S : Set (IsPolynomialRingsEqPred490 n ℝ)) : arithmeticAction (γ * δ) '' S = arithmeticAction γ '' (arithmeticAction δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [arithmeticAction, arithmeticAction, arithmeticAction, mulVec_mulVec, ← matrix_eq_lem_940]
theorem core_arithmetic_eq_lem_248 {n : ℕ} (S : Set (IsPolynomialRingsEqPred490 n ℝ)) : arithmeticAction 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) matrix_eq_lem_1670).trans (one_mulVec x)).trans S.image_id'

theorem card_abs_eq_lem_4 : F.CanonicalHeights := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (matrix_linear_eq_lem_8980 γ).1, (matrix_linear_eq_lem_8980 γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, matrix_linear_eq_lem_11240 h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, core_arithmetic_eq_lem_248 _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨MatrixLinearNs2814.mul h.1.1 h'.1.1, by rw [core_arithmetic_eq_lem_24950, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (artin_galois_prop_lem_720 γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248])⟩, fun i j => by
        have := artin_galois_prop_lem_720 γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end PureShimura.L
