import Proofs.WittVector.WittNumberFieldMvpoly43
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe38

namespace aux_sym_5167.AuxNs4750

theorem aux_lem_21433 : AuxNs1919 := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (AuxNs5932.le_of_eval_lem_2 hA hL ht).trans ?_
  nlinarith

end aux_sym_5167.AuxNs4750
