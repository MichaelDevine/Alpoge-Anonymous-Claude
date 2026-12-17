import Proofs.General.AuxLemmas1659
import Proofs.General.AuxLemmas1500
import Proofs.General.AuxLemmas1579
import Proofs.MvPolynomial.MvpolyMatrixComplex87

set_option autoImplicit false

namespace AuxNs893.J
open aux_sym_9078 AuxNs3166

theorem aux_lem_15439 : aux_sym_2832.submoduleCardSumDef := fun κ _ R a b => (aux_sym_2832.aux_sym_6390.aux_lem_22248 κ R a b).imp fun _ x => ⟨aux_sym_3620.up x.1, x.2⟩

theorem aux_sym_6178 : aux_sym_2832.aux_sym_7288.mvpolySubmonoidCardDef :=
  aux_sym_2832.aux_sym_7288.aux_lem_12146 (aux_lem_9070 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_28737 ⟨⟩) (aux_lem_9904 ⟨⟩) (aux_lem_1747 ⟨⟩)
    (aux_lem_10167 ⟨⟩) (aux_lem_5190 ⟨⟩) (aux_lem_24850 ⟨⟩) (aux_lem_29788 ⟨⟩) (aux_lem_27518 ⟨⟩) (aux_lem_17780 ⟨⟩)
    (aux_lem_1141 ⟨⟩) (aux_lem_24914 ⟨⟩) (aux_lem_6193 ⟨⟩) (aux_lem_28717 ⟨⟩) (aux_lem_4339 ⟨⟩) (aux_lem_29192 ⟨⟩)
    (aux_lem_28593 ⟨⟩) (aux_lem_6168 ⟨⟩) (aux_lem_20076 ⟨⟩) (aux_sym_2832.aux_sym_6662.aux_lem_8084) (aux_sym_2832.aux_sym_7288.aux_sym_612 aux_lem_15439) (aux_sym_2832.aux_sym_7288.aux_lem_9570 aux_lem_8299)

theorem aux_decl_685 (aux_sym_5089 : aux_sym_2832.aux_sym_7288.auxDef_2241) : aux_sym_2832.aux_sym_7288.auxDef_5105 ∧ aux_sym_2832.aux_sym_7288.numberFieldDef_92 ∧ aux_sym_2832.aux_sym_7288.auxDef_1689 :=
  aux_sym_2832.aux_sym_7288.aux_lem_27667 (aux_lem_6567 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_9070 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_28737 ⟨⟩)
    (aux_lem_27959 ⟨⟩) (N.aux_lem_17742) (aux_lem_24850 ⟨⟩) (aux_lem_1141 ⟨⟩) (aux_sym_1890 ⟨⟩) (aux_lem_28594 ⟨⟩)
    (aux_lem_13603 ⟨⟩) (aux_lem_17140 ⟨⟩) (aux_lem_20124 ⟨⟩) (aux_lem_22438 ⟨⟩) (aux_lem_11394 ⟨⟩) (aux_lem_15467 ⟨⟩)
    (aux_lem_15890 ⟨⟩) (aux_lem_33441 ⟨⟩) (aux_lem_20763 ⟨⟩) (aux_lem_20545 ⟨⟩) (aux_lem_3305 ⟨⟩)
    (aux_lem_10952 ⟨⟩) (aux_lem_29667 ⟨⟩) (aux_lem_14781 ⟨⟩) (aux_lem_2457 ⟨⟩) (aux_lem_18496 ⟨⟩)
    (aux_lem_27624 ⟨⟩) (aux_lem_21162 ⟨⟩) (aux_lem_4069 ⟨⟩) (aux_lem_20218 ⟨⟩) (aux_lem_31188 ⟨⟩) (aux_lem_11308 ⟨⟩)
    (aux_lem_23798 ⟨⟩) (aux_lem_33491 ⟨⟩) (aux_sym_6091.aux_lem_8975 aux_sym_6091.G.aux_sym_1003) (aux_sym_3620.aux_lem_14594) (aux_sym_3620.aux_lem_17434) (aux_sym_6091.I.aux_lem_18923
    (AuxNs4663.aux_lem_19956 ⟨⟩) (aux_lem_31188 ⟨⟩)) (aux_sym_6091.aux_sym_5345.aux_lem_32721) (aux_lem_15439) (aux_lem_8299) (aux_lem_23676) (aux_sym_2832.aux_sym_7288.aux_lem_32203) (aux_sym_6178) (aux_sym_5089)

theorem aux_lem_28658 (n : aux_sym_2832.aux_sym_7288.auxDef_2241) {j : ℕ} (hj : j ≤ 55)
    (aux_sym_5928 : ∀ g M, AuxNs34 8 g M → ∀ r R, aux_sym_9622 g r M R → aux_sym_2832.aux_sym_7288.AuxNs2428 g r M (aux_sym_3620.E j R)) :
    auxDef_4151 :=
  aux_sym_2832.aux_sym_6662.aux_lem_28327 (aux_lem_7133 ⟨⟩) (aux_lem_28594 ⟨⟩) (aux_lem_20124 ⟨⟩) (aux_lem_30594 ⟨⟩) (aux_lem_15308 ⟨⟩) (aux_decl_685 n).1
    (aux_decl_685 n).2.1 (aux_decl_685 n).2.2 (aux_sym_2832.aux_sym_6662.aux_lem_11259 (aux_lem_7133 ⟨⟩) (aux_lem_18752 ⟨⟩) (aux_lem_15308 ⟨⟩) (aux_lem_802 ⟨⟩)
    (aux_lem_28594 ⟨⟩) (aux_lem_8306 ⟨⟩) (aux_lem_20603 ⟨⟩) (aux_lem_1121 ⟨⟩)) hj aux_decl_299 aux_sym_5928

end AuxNs893.J
