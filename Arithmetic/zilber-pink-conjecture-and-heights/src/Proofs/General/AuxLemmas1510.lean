import Proofs.Matrix.MatrixSubgroupComplex16
import Proofs.Matrix.MatrixSubmoduleLinearMapLe14
import Proofs.MvPolynomial.MvpolyAevalEval4
import Proofs.MvPolynomial.MvpolySubfieldComplexLe
import Proofs.MvPolynomial.MvpolyMatrixSubgroup19
import Proofs.Matrix.MatrixDetComplex75
import Proofs.Polynomial.PolyMatrixDetNeZero6
import Proofs.Topology.SubgroupComplexFilter
import Proofs.IntermediateField.IntermediateFieldPolyMatrix33
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe13
import Proofs.General.AuxLemmas1560
import Proofs.Matrix.MatrixSubgroupComplexEqZero

set_option autoImplicit false
namespace aux_sym_6671.AuxNs165

theorem aux_decl_766 (v : aux_sym_6649) (ch : AuxStruct23.auxDef_11976) (zp : auxDef_11364) (aux_sym_822 : ∃ S, aux_sym_7375 S) : auxDef_902 :=
  all v (aux_sym_7528.aux_sym_347 v.aux_sym_5336 v.aux_sym_5555 v.aux_sym_6806) (AuxNs3591.aux_decl_659 v.aux_sym_1524 v.a2 v.n1 v.aux_sym_6806 v.aux_sym_3657 v.p2 v.aux_sym_838 v.aux_sym_8279) (AuxNs3591.aux_sym_5928 v.n1) (AuxNs3579.aux_sym_2804 v.lv v.ho v.nu)
    (AuxNs3579.aux_sym_3798 v.lv v.fr v.ho) AuxNs3579.aux_sym_3407 (AuxNs3579.aux_sym_1716 v.aux_sym_10256 v.aux_sym_5791 v.aux_sym_5655 v.aux_sym_9088 v.aux_sym_9828 v.aux_sym_10448) (AuxNs3591.aux_sym_1184 v (AuxStruct23.aux_lem_29501 v.lv ch v.ho v.nu))
    (aux_sym_7528.aux_sym_377 v) (aux_lem_18968 v.n1) (AuxNs3579.aux_lem_17096 v (AuxNs3579.aux_sym_3798 v.lv v.fr v.ho)) zp aux_sym_822
theorem finiteness (v : aux_sym_6649) (ch : AuxStruct23.auxDef_11976) (zp : auxDef_11364) (aux_sym_822 : ∃ S, aux_sym_7375 S) : auxDef_267 := fun n L J Γ m a =>
  ⟨aux_sym_822.elim fun _ => aux_lem_5617 (D := ⟨n, L, J, m⟩) v a (AuxNs3579.aux_sym_2804 v.lv v.ho v.nu) (AuxNs3579.aux_sym_3798 v.lv v.fr v.ho) AuxNs3579.aux_lem_29418,
    aux_sym_9519 (D := ⟨n, L, J, m⟩) v a (aux_decl_766 v ch zp aux_sym_822 n L J Γ m a).2.2.2.1,
    aux_lem_22843 v zp (aux_sym_5190 (D := ⟨n, L, J, m⟩) v a)⟩

end aux_sym_6671.AuxNs165
