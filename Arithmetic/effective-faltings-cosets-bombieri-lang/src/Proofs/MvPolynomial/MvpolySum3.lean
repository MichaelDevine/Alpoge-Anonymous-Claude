import Proofs.NumberField.NumberFieldMvpolyMatrix101
import Proofs.MvPolynomial.MvpolyFinsuppAeval

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial

theorem aux_lem_24003 : auxDef_4812 := by
  intro F τ _ Λ s z q y b a
  classical
  unfold aux_sym_6468
  convert AuxNs3151.AuxNs963.aeval_of_mvpoly_lem_86 (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end aux_sym_5167.AuxNs409.AuxNs952
