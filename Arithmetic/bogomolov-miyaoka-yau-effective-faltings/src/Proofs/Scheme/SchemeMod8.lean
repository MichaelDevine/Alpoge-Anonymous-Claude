import Proofs.Scheme.SchemeMod4
import Proofs.General.Nnreal15
import Proofs.IntermediateField.IntermediateFieldMvpolyFilterLe
import Proofs.General.AuxLemmas799
import Proofs.Scheme.SchemeIntermediateFieldNumberField13
import Proofs.General.AuxLemmas820
import Proofs.Scheme.SchemeNumberFieldPlace5
import Proofs.Scheme.SchemeNumberFieldIdeal2

namespace aux_sym_5167.AuxNs6225

open AuxNs9 AuxStruct276

theorem aux_lem_12154 : aux_sym_170.AuxNs263 :=
  aux_sym_170.aux_sym_8186 aux_sym_6199.fld_761 aux_sym_6199.fld_405 (aux_sym_4581.aux_sym_8186 aux_sym_6199) aux_sym_2113
    (AuxNs727.AuxNs266.done aux_sym_6199.fld_761 aux_sym_6199.aux_sym_5632 aux_sym_6199.fld_405)

theorem aux_lem_29327 : AuxNs96.AuxNs263 := AuxNs96.aux_sym_8186 aux_sym_6199.aux_sym_5632 aux_sym_6199.fld_2115 (aux_sym_4581.aux_sym_8186 aux_sym_6199)

theorem aux_lem_6831 (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef) : derivationLinearMapAlgHomDef :=
  AuxNs18.aux_sym_4585.done aux_sym_6199 (AuxNs36.done aux_sym_6199) s aux_lem_32351.1 aux_lem_32351.2.1 aux_lem_32351.2.2

theorem aux_lem_9845 (f : derivationLinearMapAlgHomDef) (d : auxDef_10453) : numberFieldPlaceMatrixDef_25 :=
  have v := aux_sym_4581.aux_sym_8186 aux_sym_6199
  aux_lem_9129 aux_sym_6199.aux_sym_5632 v d (AuxStruct29.aux_sym_4585.done aux_sym_6199 (AuxNs6291.AuxNs105.done AuxNs6291.aux_sym_97).2.2.1 v aux_sym_2113 aux_lem_12154
    aux_lem_29327 (Loc.aux_lem_18124 (Loc.aux_sym_6476 aux_sym_6199 (AuxNs36.done aux_sym_6199) v)) f)

open AuxStruct29 in
theorem aux_sym_6848 : AuxStruct29.auxDef_11366 :=
  have v := aux_sym_4581.aux_sym_8186 aux_sym_6199
  have re := aux_sym_7686 aux_sym_6199.aux_sym_5632 v.aux_sym_3699
  have aux_sym_6979 := aux_lem_20349 aux_sym_6199.aux_sym_5632 v.aux_sym_8556 re (aux_lem_5027 aux_sym_6199.aux_sym_5632 v re)
    (aux_lem_23599 aux_sym_6199.aux_sym_5632 v v.aux_sym_8986 (aux_lem_2065 v.poly) re)
  have en := aux_lem_11596 aux_sym_6199.aux_sym_5632 v.aux_sym_3699
  have aux_sym_6786 := aux_lem_28959 v.aux_sym_8556 aux_sym_2113
  have aux_sym_10943 := aux_lem_12040 aux_sym_6199.aux_sym_5632 v.aux_sym_3699 aux_lem_12154.aux_sym_6674
  aux_lem_15747 aux_sym_2113 aux_lem_12154.aux_sym_6674 aux_sym_6979 en aux_sym_6786 (aux_lem_20510 aux_sym_2113 aux_sym_6786) aux_sym_10943
    (aux_decl_928 aux_lem_12154 aux_lem_29327 en (aux_lem_879 aux_lem_12154 (aux_lem_10065 aux_lem_12154)) aux_sym_10943)

open aux_sym_3661 in
theorem aux_lem_6934 (g : aux_sym_3661.AuxStruct184) (p : ∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g) (b : numberFieldPlaceMatrixDef_25) : aux_sym_3661.auxDef_7751 :=
  have tr := AuxNs4144 g.aux_sym_5632 g.val g.fld_2074.eq aux_lem_3594
  have lo := AuxNs1063 g.place (AuxNs4393 g.val g.aux_sym_7165 tr)
    (AuxNs3607 g.val (aux_lem_14871 g.val tr (AuxNs2045 g.aux_sym_5632 g.val) aux_lem_7310) AuxNs3046) AuxNs3526 (AuxNs4460 g.place)
    (AuxNs1376 g.aux_sym_5632 g.fld_2074.eq (AuxNs4277 g.aux_sym_5632 g.val) aux_lem_9684)
  have aux_sym_5495 := AuxNs2118 g.aux_sym_6791
  have aux_sym_4070 := AuxNs2431 g.aux_sym_5632 g.place g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.fld_2239 g.aux_sym_7349 g.aux_sym_8957 g.fld_2952 aux_sym_5495
  have ex := AuxNs5182 g.aux_sym_6791 g.place
  aux_lem_348 g.place g.aux_sym_7155 (aux_lem_2983 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.fld_1750 aux_sym_5495) aux_sym_4070
    (AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097) (Scheme.aux_lem_31699 g.aux_sym_6791 g.aux_sym_5632) ex
    (AuxNs2114 g.change g.place lo aux_sym_4070 ex) aux_sym_6848 p b

theorem of_scheme_lem_208 (k : Scheme.AuxStruct70) (w : AuxNs2369.algHomDef_38) (p : ∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g)
    (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef) (d : auxDef_10453) : numberFieldFinrankIdealDef_29 ∧ numberFieldFinrankIdealDef_7 :=
  have m := aux_lem_6934 (aux_lem_293 k w) p (aux_lem_9845 (aux_lem_6831 s) d)
  ⟨aux_sym_3661.aux_lem_690 m, aux_sym_3661.aux_lem_5892 m (aux_lem_22476 k w)⟩

end aux_sym_5167.AuxNs6225
