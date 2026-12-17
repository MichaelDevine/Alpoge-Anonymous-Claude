import Proofs.NumberField.NumberFieldFinrankSubmoduleEq3
import Proofs.NumberField.NumberFieldFinrankExpEq5

namespace aux_sym_5167.aux_sym_10058
open Module

theorem aux_lem_15068 : auxDef_4653 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact finrank_exists_lem_2 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact finrank_exists_lem wide reduced h

end aux_sym_5167.aux_sym_10058
