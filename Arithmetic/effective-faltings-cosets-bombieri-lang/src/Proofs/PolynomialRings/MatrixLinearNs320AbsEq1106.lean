import Proofs.AbelianHeights.MatrixLinearNs320Sum378
import Proofs.WittSubspace.MatrixLinearNs326WittSubspaceMvpoly

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial

theorem abs_eq_lem_1106 : AbelianHeightsStruct100 := by
  intro F τ _ Λ s z q y b a
  classical
  unfold sumDef_378
  convert AmpleCotangent.MatrixLinearNs326.witt_subspace_prop_of_mvpoly_poly_lem_284 (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
