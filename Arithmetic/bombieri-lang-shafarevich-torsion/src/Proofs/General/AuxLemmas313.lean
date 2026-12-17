import Proofs.Computability.Computable46
import Proofs.General.AuxLemmas386
import Proofs.Calculus.TracePrimeDeriv
import Proofs.MvPolynomial.MvpolyPolyMatrix50
import Proofs.MvPolynomial.MvpolyPolyAlgHom16
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq13
import Proofs.MvPolynomial.MvpolyAlgHomSubalgebraLe
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom17
import Proofs.Derivation.DerivationMvpolyFinset4
import Proofs.MvPolynomial.MvpolyFinsetOption
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly57
import Proofs.Derivation.DerivationMvpolyMatrixMem3
import Proofs.MvPolynomial.MvpolyPolyAlgHom5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe10
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe
import Proofs.MvPolynomial.MvpolyLocalizationRingHom3
import Proofs.MvPolynomial.MvpolyPolyRingHomEq9
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly22
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly13
import Proofs.MvPolynomial.MvpolyMatrixAlgHom4
import Proofs.Derivation.DerivationMvpolyPoly6
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule13
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule10
import Proofs.MvPolynomial.MvpolyPolyFinset11
import Proofs.MvPolynomial.MvpolyPolyRingHom31
import Proofs.MvPolynomial.MvpolyPolyRingHom4
import Proofs.MvPolynomial.MvpolyPolyMatrixLe
import Proofs.MvPolynomial.MvpolyPolyRingHom13
import Proofs.MvPolynomial.MvpolyFinsetCardLe6
import Proofs.MvPolynomial.MvpolyPolyCoeff2
import Proofs.MvPolynomial.MvpolyPolyRingHom18

namespace aux_sym_5167.AuxNs2305.AuxNs5591

open aux_sym_5167.V.aux_sym_7037

theorem aux_sym_10516 (G G' : ℕ → ℕ) (h : AuxNs156 3 G G') : AuxNs32.AuxNs263 G' :=
  aux_lem_21601 AuxNs32.aux_lem_13757 AuxNs32.aux_lem_28764 AuxNs32.aux_decl_530 AuxNs32.aux_sym_6049 AuxNs32.aux_lem_3813 AuxNs32.aux_lem_2006
    AuxNs32.aux_lem_7071 AuxNs32.aux_lem_12199 AuxNs32.aux_lem_23174 AuxNs32.aux_lem_6444 AuxNs32.aux_lem_31277 AuxNs32.aux_lem_4002 AuxNs32.aux_lem_675
    AuxNs32.aux_lem_13207 AuxNs32.aux_lem_16133 AuxNs32.aux_decl_741 AuxNs32.aux_lem_2511 AuxNs32.aux_sym_1864 AuxNs32.aux_lem_30382
    AuxNs32.aux_lem_6178 AuxNs32.aux_lem_33043 G G' h

open aux_sym_5167.AuxNs2876 in
theorem aux_sym_6476 : AuxNs210 := AuxNs2876.aux_sym_6476 aux_sym_10516 AuxNs32.aux_sym_1864 AuxStruct51.aux_sym_1529

open aux_sym_5167.aux_sym_3096.aux_sym_7037 in
theorem aux_sym_2018 {G : ℕ → ℕ} (h : aux_sym_8606 G) : AuxNs5983 (aux_sym_1727 (aux_sym_1727 G)) auxDef_11713 := by
  have de := h.aux_lem_28837 0 fun _ k => aux_lem_788 aux_lem_32383 _ _ k
  have no := h.aux_lem_28837 0 fun _ k => aux_lem_18652 _ _ k
  have aux_sym_7073 := h.aux_lem_28837 0 fun _ k => aux_lem_20442 _ _ k
  have tr := h.aux_lem_28837 1 fun _ k => aux_lem_9349 _ _ k (de.at h 1) (no.at h 1)
  have st := h.aux_lem_28837 1 fun _ k => aux_lem_29686 _ _ k (de.at h 1) (no.at h 1) (aux_sym_7073.at h 1)
  exact h.aux_sym_1727.aux_lem_2203 fun _ k =>
    aux_lem_25658 aux_lem_3746 _ _ k ((tr.next h).at h.aux_sym_1727 0) ((st.next h).at h.aux_sym_1727 0)

end aux_sym_5167.AuxNs2305.AuxNs5591
