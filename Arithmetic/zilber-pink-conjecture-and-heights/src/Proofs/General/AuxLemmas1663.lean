import Proofs.General.AuxLemmas1549
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero13
import Proofs.MvPolynomial.MvpolyMatrixFinrank46
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEqZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe21
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe27
import Proofs.Finrank.FinrankCard
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly165
import Proofs.General.AuxLemmas1682
import Proofs.General.AuxLemmas185
import Proofs.General.AuxLemmas1641

set_option autoImplicit false
namespace AuxNs5875.R
open aux_sym_6671 AuxNs1671 AuxNs813
theorem aux_lem_6253 : auxDef_4405 :=
  have rel := aux_sym_9078.aux_sym_6091.I.aux_lem_18923 (aux_lem_19956 ⟨⟩) (aux_lem_31188 ⟨⟩)
  have fr := aux_sym_4729.AuxNs2420.aux_decl_202 (aux_lem_22928 ⟨⟩) (aux_lem_23898 ⟨⟩)
  have aux_sym_3431 := aux_sym_4730.AuxNs1340.aux_lem_17855 aux_lem_6225.lv aux_lem_6225.aux_sym_10256 aux_lem_6225.aux_sym_5791 aux_lem_6225.aux_sym_5655 (aux_lem_12903 ⟨⟩)
    (aux_sym_9078.aux_sym_6091.aux_lem_13998 (aux_lem_31493 ⟨⟩) (aux_lem_21303 ⟨⟩) (aux_lem_25740 ⟨⟩) (aux_lem_20249 ⟨⟩)) (aux_sym_9078.aux_sym_6091.aux_lem_33488 aux_sym_9078.aux_sym_6091.aux_lem_21951)
    (aux_lem_12923 ⟨⟩) (aux_lem_15750 ⟨⟩) (aux_sym_4729.H.G.aux_decl_137 aux_lem_6225.ch aux_lem_6225.aut aux_lem_6225.lv aux_lem_6225.aux_sym_10256 aux_lem_6225.aux_sym_5791 aux_lem_6225.aux_sym_5655 (aux_lem_5629 ⟨⟩) aux_sym_9078.aux_sym_6091.aux_lem_9848)
  have lv := H.E.aux_lem_9330 aux_lem_6225.aux_sym_6753 aux_lem_6225.ub (aux_lem_10449 ⟨⟩) (aux_lem_19900 ⟨⟩) (aux_lem_8810 ⟨⟩) (aux_lem_12903 ⟨⟩) (aux_lem_19956 ⟨⟩) (aux_lem_20744 ⟨⟩)
    (aux_lem_27564 ⟨⟩) (aux_lem_13552 ⟨⟩) rel (aux_sym_9078.aux_sym_6091.aux_sym_5369.aux_lem_31982 (aux_lem_1145 ⟨⟩) (aux_lem_20744 ⟨⟩) (aux_lem_9892 ⟨⟩)) (aux_lem_10502 ⟨⟩)
    (aux_lem_15542 ⟨⟩) (aux_lem_7648 ⟨⟩) (aux_lem_28006 ⟨⟩) (aux_lem_14210 ⟨⟩) (aux_lem_32411 ⟨⟩) (aux_lem_18496 ⟨⟩) (aux_lem_27624 ⟨⟩)
    (aux_lem_21162 ⟨⟩) (aux_lem_4069 ⟨⟩) (aux_lem_20218 ⟨⟩) aux_sym_3431
  AuxNs1671.R.C.aux_lem_27667 aux_lem_4410.wt (AuxNs1671.R.C.aux_lem_21200 aux_sym_3620.aux_lem_14594 aux_sym_3620.aux_lem_17434 (aux_lem_31188 ⟨⟩) rel (aux_lem_11308 ⟨⟩) (aux_lem_23798 ⟨⟩) (aux_lem_21067 ⟨⟩)
      (aux_lem_27875 ⟨⟩) (aux_sym_1890 ⟨⟩) aux_lem_6225.aux_sym_10256 aux_lem_4410.wt o.aux_sym_2269 (AuxNs5971.aux_lem_21920 aux_sym_6483.m0 aux_sym_6483.k aux_sym_6483.aux_sym_8975) lv)
    (H.U.aux_sym_3730.aux_lem_28261 aux_lem_4410.wt aux_lem_4410.h0 aux_sym_4729.AuxNs2420.AuxStruct4.aux_lem_21985 fr (aux_lem_27875 ⟨⟩) (aux_lem_33491 ⟨⟩))
    (H.U.aux_sym_3730.aux_lem_17427 aux_lem_4410.wt aux_lem_4410.h0 aux_sym_4729.AuxNs2420.aux_sym_10411 aux_sym_4729.AuxNs2420.mono aux_sym_4729.AuxNs2420.AuxStruct4.aux_lem_21985 fr
      (H.AuxNs5354.AuxNs5273.aux_lem_5210 (aux_lem_27875 ⟨⟩) (aux_lem_23898 ⟨⟩) (aux_lem_13216 ⟨⟩) (aux_lem_27495 ⟨⟩) (aux_lem_13663 ⟨⟩)))
theorem aux_lem_28327 {F : ℕ → ℕ} (g : aux_sym_4729.AuxStruct114 F) {S : aux_sym_10109} (h : ∀ D R, aux_sym_4729.aux_sym_2788 D R → aux_sym_4729.H.AuxStruct101 S D (F R)) : auxDef_4151 (aux_sym_4729.aux_sym_8270 F) S :=
  aux_lem_30969 o.aux_sym_1814 aux_sym_4729.H.aux_sym_9883 aux_lem_6253 g h
end AuxNs5875.R
