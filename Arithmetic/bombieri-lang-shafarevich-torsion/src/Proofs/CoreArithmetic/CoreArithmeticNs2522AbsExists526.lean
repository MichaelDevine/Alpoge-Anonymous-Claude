import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumEqCard
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334MonoPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g M : ℕ}

theorem abs_exists_lem_526 (b : MatrixLinearNs1568 (Fin g) M) (t : Option (matrixDef_580 g)) :
    ∃ B, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} B fun ξ => M ^ 2 * matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 b) t := by
  have key := abs_sum_eq_lem_8 (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l q.1.1 * IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [sum_eq_lem_1056, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (norm_eq_lem_406 h.2 (IsConvexMeasureExistsPred2 b) []).of_norm
    | some q => simpa using (norm_eq_lem_406 h.2 (IsConvexMeasureExistsPred2 b) [q.1.1, q.1.2]).of_norm

private theorem core_arithmetic_ne_zero_lem_370 (hM : M ≠ 0) (b : MatrixLinearNs1568 (Fin g) M) : IsOfFinOrder (coreArithmeticDef_2526 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, abs_ne_zero_lem_282 b⟩

private theorem CoreArithmeticNs160.combinatorics_graph_eq_lem_3796 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.combinatorics_graph_eq_lem_258 b⟩

theorem CoreArithmeticNs160.abs_exists_lem_484 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    ∃ B, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} B fun ξ => s.null (matrixSumDef M ξ) b := by
  refine ⟨_, (((combinatorics_graph_eq_lem_328 g M (s.map b) none).combinatorics_graph_eq_lem_8 (core_arithmetic_ne_zero_lem_370 hM (s.map b))).combinatorics_graph_eq_lem_8
    (s.combinatorics_graph_eq_lem_3796 hM b)).congr fun ξ hξ => ?_⟩
  rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 hξ.1, matrix_linear_eq_lem_10374 hξ.1, Option.elim_none, one_mul]

theorem CoreArithmeticNs160.card_abs_exists_lem_10 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (f : Frame g M) :
    ∃ B, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (matrixDef_580 g))) * s.sum_eq_lem_32 (matrixSumDef M ξ) f := by
  choose B hB using fun q : Option (matrixDef_580 g) × Option (matrixDef_580 g) =>
    abs_exists_lem_526 (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have diff_det_eq_of_matrix_lem_6 := CombinatoricsGraphNs868.det (F := fun ξ => of fun i j => M ^ 2 * matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.combinatorics_graph_eq_lem_3796 hM _
  have h2 : IsOfFinOrder (∏ i, coreArithmeticDef_2526 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => core_arithmetic_ne_zero_lem_370 hM _
  refine ⟨_, (((diff_det_eq_of_matrix_lem_6.combinatorics_graph_eq_lem_8 h2).combinatorics_graph_eq_lem_8 h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 (s.map (f i))) j := rfl
  rw [e, det_smul, CoreArithmeticNs160.sum_eq_lem_32, prod_eq_lem_154 hξ, detMatrixDef_2]
  simp only [Function.comp]
  ring

end CoreArithmeticNs2522
