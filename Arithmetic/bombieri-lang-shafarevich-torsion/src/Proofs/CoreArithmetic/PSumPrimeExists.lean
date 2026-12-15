import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs2246CoreArithmeticEq
set_option autoImplicit false

namespace CanonicalHeights.P
theorem IsSumPrimeExistsPred2 : CanonicalHeights.IsMatrixDetLogNeZeroPred := by
  intro v r r' A A' S T l l' α α' d d' t convexMeasureDef_642 h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ val_iff_lem_8 v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact MatrixLinearNs2246.ideal_exists_of_prime_lem v (w := fun _ => 1) (fun _ => zero_le_one) (MatrixLinearNs2246.sum_le_lem_288 v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t convexMeasureDef_642 h h' α0 b
  · exact MatrixLinearNs2246.ideal_exists_of_prime_lem v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (MatrixLinearNs2246.coreArithmeticDef_72 v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast MatrixLinearNs2246.abelian_heights_le_lem_14 q) (n A) (n A') d d' t convexMeasureDef_642 h h' α0 b
end CanonicalHeights.P
