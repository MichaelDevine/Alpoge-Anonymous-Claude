import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.MatrixLinear.CombinatoricsGraphNs6ContEq

set_option autoImplicit false
theorem ProjectiveVarieties.D.mvpoly_poly_supp_eq_lem_4 : ProjectiveVarieties.D.CoreArithmeticStruct316 → ProjectiveVarieties.D.IsIdealSubmoduleCardIffPred := fun _ N m _ _ O I => ProjectiveVarieties.D.CombinatoricsGraphNs6.mvpoly_poly_ne_lem O (SmoothHypersurfaces.mvpolyPolyMatrixDef_40 N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I
