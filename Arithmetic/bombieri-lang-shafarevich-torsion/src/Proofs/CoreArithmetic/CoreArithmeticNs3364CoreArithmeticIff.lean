import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart7

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_iff_lem_990 (h_step_hyp_1214 : IsExpAbsNeZeroPred6) {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : CoreArithmeticNs82 top bot)
    (h_step_hyp_24042 : ∀ β, c β = 0 ∨ ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l) :
    MatrixLinearCommNs S (matrix_linear_exists_lem_20 (sumDef_428 top bot c) Z) a y e p m ↔ MatrixLinearCommNs S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      MatrixLinearCommNs S (matrix_linear_exists_lem_20 (sumDef_428 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ MatrixLinearCommNs S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [core_arithmetic_eq_lem_14954 top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [core_arithmetic_mem_lem_412 top bot hs c Z hb, ← ih]
      rcases h_step_hyp_24042 b with h0 | hl
      · rw [h0, core_arithmetic_eq_lem_14262]
      · have h := h_step_hyp_1214 S (matrix_linear_exists_lem_20 (sumDef_428 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [core_arithmetic_mem_lem_668] using key Finset.univ

theorem core_arithmetic_eq_lem_10112 : IsCoreArithmeticEqPred1822 := by
  intro core_arithmetic_prop_lem_3032 A d n K σ _ _ B _ top bot c Z a y e i m hs h_step_hyp_24042
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_1214, -⟩ := core_arithmetic_prop_lem_3032.rep
  exact and_congr_right' (core_arithmetic_iff_lem_990 h_step_hyp_1214 K.S top bot c Z a y e _ _ hs h_step_hyp_24042)

end Arithmetic2.E.CoreArithmeticNs3364
