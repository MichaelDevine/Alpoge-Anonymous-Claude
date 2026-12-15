import Proofs.CoreArithmetic.GPrimeStruct62

noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights

theorem core_arithmetic_exists_lem_814 (h : ∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → IsCoreArithmeticExistsPred180 T) : IsWittSubspaceExistsPred10 := by
  intro T hT
  by_contra coeff_ne_zero_of_val_lem
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ artinGaloisDef M ≤ T.k * J ∧ ¬ SchemesCurvesNs540 T J y M := by
    intro i
    have hi : ¬ T.MatrixLinearNs622 i i := fun hh => coeff_ne_zero_of_val_lem ⟨i, i, hh⟩
    simp only [WittSubspaceNs848.MatrixLinearNs622, not_forall, exists_prop] at hi
    obtain ⟨J, matrix_eq_zero_lem_168, y, hy, M, hM, combinatorics_graph_ne_zero_lem_98, hc⟩ := hi
    exact ⟨J, y, M, matrix_eq_zero_lem_168, hy, hM, combinatorics_graph_ne_zero_lem_98, hc⟩
  choose J y M matrix_eq_zero_lem_168 using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(matrix_eq_zero_lem_168 i).1, (matrix_eq_zero_lem_168 i).2.1, (matrix_eq_zero_lem_168 i).2.2.1, (matrix_eq_zero_lem_168 i).2.2.2.1⟩
  exact (matrix_eq_zero_lem_168 i).2.2.2.2 hi

theorem core_arithmetic_prop_lem_100 (hD : PrimeStruct62 MatrixLinearNs1650.coreArithmeticDef_364) (hL : IsCoreArithmeticLePred124 MatrixLinearNs1650.coreArithmeticDef_364) (hA : IsCoreArithmeticEqPred340 MatrixLinearNs1650.coreArithmeticDef_364)
    (hR : CoreArithmeticNs1428 MatrixLinearNs1650.coreArithmeticDef_364) (hB : IsCoreArithmeticEqPred2820 MatrixLinearNs1650.coreArithmeticDef_364) : IsWittSubspaceExistsPred10 :=
  core_arithmetic_exists_lem_814 (hB hL (hA hD) hR)

theorem core_arithmetic_prop_lem_2928 (hP : ∀ R : ConvexMeasureNs2052, 0 < R.n → Nonempty (MatrixLinearNs1650.CombinatoricsGraphNs34 MatrixLinearNs1650.coreArithmeticDef_364 R))
    (hD : PrimeStruct62 MatrixLinearNs1650.coreArithmeticDef_364) (hW : IsCoreArithmeticLtPred18 MatrixLinearNs1650.coreArithmeticDef_364) (hA : IsCoreArithmeticEqPred340 MatrixLinearNs1650.coreArithmeticDef_364)
    (hR : CoreArithmeticNs1428 MatrixLinearNs1650.coreArithmeticDef_364) (hB : IsCoreArithmeticEqPred2820 MatrixLinearNs1650.coreArithmeticDef_364) : IsWittSubspaceExistsPred10 :=
  core_arithmetic_prop_lem_100 hD (hW hP) hA hR hB

end Arithmetic2.G
