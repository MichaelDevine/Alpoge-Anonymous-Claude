import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq11

set_option autoImplicit false
theorem aux_sym_7646.D.aux_lem_9842 : aux_sym_7646.D.AuxStruct216 → aux_sym_7646.D.submoduleIdealCardDef := fun _ N m _ _ O I => aux_sym_7646.D.AuxNs76.aux_decl_335 O (aux_sym_4033.finsetDef_141 N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I
