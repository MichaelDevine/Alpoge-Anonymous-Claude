module
public import Proofs.CoreArithmetic.CorollariesMatrixDetCard
public import Proofs.MatrixLinear.CoreArithmeticNs3522LogLeMatrix

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_of_matrix_zmod_lem_6 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    matrixDetCardDef p g T = CoreArithmeticNs3522.count_2 p g T :=
  rfl

theorem core_arithmetic_eq_lem_24788 : IsMatrixLogPrimeLePred := by
  intro p _ g T hT hT₀
  rw [core_arithmetic_eq_of_matrix_zmod_lem_6]
  exact CoreArithmeticNs3522.card_ncard_abs_le_lem_8 g hT hT₀

end Corollaries
