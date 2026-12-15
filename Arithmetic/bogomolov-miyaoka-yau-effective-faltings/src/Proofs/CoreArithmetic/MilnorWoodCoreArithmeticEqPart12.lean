import Proofs.CoreArithmetic.CoreArithmeticNs2162CoreArithmetic22
import Proofs.WittSubspace.SchemesCurvesNs8CoreArithmeticLe
import Proofs.CoreArithmetic.SchemesCurvesNs8CoreArithmeticEq
import Proofs.CoreArithmetic.ConeCoreArithmeticEqPart2

namespace Arithmetic2.MilnorWood
open V.EffectiveForm CoreArithmeticNs2162.SchemesCurvesNs8

theorem core_arithmetic_eq_lem_19662 : PairHeightDiagonal := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.computable_eq_lem_412.jump.jump
  rw [PairHeightDiagonal, nestedBound, three]
  exact ⟨linear_recurrence_eq_lem_118 _ (linear_recurrence_eq_lem_118 _ (linear_recurrence_eq_lem_118 _ Cone.computable_eq_lem_190)),
    witt_subspace_prop_lem_888 MatrixLinearNs110.artin_galois_eq_lem_5076 core_arithmetic_eq_lem_21702 ⟨h, h.core_arithmetic_le_lem_926 (i := 1) (by norm_num)⟩
      (CoreArithmeticNs2162.abs_le_lem_2052 _ Cone.computable_eq_lem_412 (Cone.core_arithmetic_eq_lem_23162 _ fun _ => le_rfl))⟩

theorem core_arithmetic_eq_lem_16876 : IsWittSubspaceExistsPred318 := (witt_subspace_lt_lem_190 MatrixLinearNs110.artin_galois_eq_lem_5076 core_arithmetic_eq_lem_19662.2).1

theorem core_arithmetic_eq_lem_25610 : IsWittSubspaceExistsPred134 := (witt_subspace_lt_lem_190 MatrixLinearNs110.artin_galois_eq_lem_5076 core_arithmetic_eq_lem_19662.2).2

end Arithmetic2.MilnorWood
