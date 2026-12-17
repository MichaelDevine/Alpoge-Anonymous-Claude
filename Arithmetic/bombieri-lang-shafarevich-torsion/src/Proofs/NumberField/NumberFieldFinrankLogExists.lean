import Proofs.NumberField.NumberFieldMatrixFinrank6
import Proofs.Matrix.MatrixDetFinrankLe2
import Proofs.NumberField.NumberFieldMatrixFinrankNeZero2
import Proofs.Computability.Computable24
import Proofs.NumberField.NumberFieldMatrixFinrankEq

namespace AuxNs4304

open Height Module

theorem aux_exists_lem_469 (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) :
    ∃ M C, auxDef_7746 M C ∧ ∀ g, auxDef_8533 g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, aux_lem_26885 h, aux_lem_14773 e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * auxDef_8533 g * M g ≠ 0 := mul_ne_zero (by unfold auxDef_8533; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.aux_eq_lem_3504 (ne g)
  have := e ▸ (hC g _ _ z.aux_sym_5808 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem aux_lem_21041 (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) : computableListDef_6 ∧ complexComputableFinsetDef_2 :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  have k := aux_lem_12936 aux_lem_31570 aux_sym_10552 h level
  ⟨k, aux_lem_5153 k⟩

end AuxNs4304
