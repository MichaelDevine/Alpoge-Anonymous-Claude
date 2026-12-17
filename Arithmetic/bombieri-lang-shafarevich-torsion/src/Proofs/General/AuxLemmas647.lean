module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule12
public import Proofs.MvPolynomial.MvpolyAevalEq
public import Proofs.MvPolynomial.MvpolyIdealRingHom27
public import Proofs.MvPolynomial.MvpolyRingHomFinset
public import Proofs.MvPolynomial.MvpolyMatrixIdeal4
public import Proofs.MvPolynomial.MvpolyIdealRingHomEq9
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap5
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule22
public import Proofs.MvPolynomial.MvpolyMatrixDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

theorem aux_lem_32264 {G G' : ℕ → ℕ} (h_step_40805 : AuxNs156 1 G G')
    (h_step_21614 : mvpolyMatrixIdealDef G) (hR : AuxNs110 G) : idealLocalizationRingHomDef_6 G' :=
  aux_lem_6925
    (aux_lem_19516 aux_lem_18215 aux_lem_29932)
    (aux_lem_15470 aux_lem_18215) aux_lem_20611
    (aux_lem_2854 aux_lem_16118) aux_lem_8735
    h_step_40805 h_step_21614 hR

theorem aux_lem_9301 (G G' : ℕ → ℕ) (h_step_40805 : AuxNs156 1 G G')
    (h : AuxNs6858 G ∧ AuxNs403 G ∧ AuxNs934 G) : idealLocalizationRingHomDef_6 G' :=
  aux_lem_32264 h_step_40805 h.2.1.2.2.2.2.2.1 h.2.2.1

end aux_sym_5167.aux_sym_6953.AuxNs3439
