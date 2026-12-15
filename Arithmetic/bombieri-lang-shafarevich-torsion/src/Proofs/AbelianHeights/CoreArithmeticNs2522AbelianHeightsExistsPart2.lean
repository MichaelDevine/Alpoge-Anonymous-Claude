import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2430MatrixLinearLe
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart16
import Proofs.AbelianHeights.CoreArithmeticNs2522SumEqMatrix

namespace CoreArithmeticNs2522

open Height Module

theorem abelian_heights_exists_lem_154 (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) :
    ∃ M C, IsWittSubspaceNeZeroPred26 M C ∧ ∀ g, polynomialRingsDef_776 g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, core_arithmetic_eq_lem_20786 h, core_arithmetic_dvd_lem_66 e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * polynomialRingsDef_776 g * M g ≠ 0 := mul_ne_zero (by unfold polynomialRingsDef_776; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.log_height_exists_lem_2 (ne g)
  have := e ▸ (hC g _ _ z.absDef_314 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem abelian_heights_eq_lem_2044 (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) : IsComputableExistsPred106 ∧ IsComputableCardExistsPred4 :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  have k := abelian_heights_prop_lem_296 matrix_linear_eq_lem_13298 finrank_matrix_ne_zero_lem h level
  ⟨k, combinatorics_graph_eq_lem_868 k⟩

end CoreArithmeticNs2522
