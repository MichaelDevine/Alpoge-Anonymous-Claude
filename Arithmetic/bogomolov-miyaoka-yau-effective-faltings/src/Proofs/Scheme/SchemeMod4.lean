import Proofs.General.AuxModule62
import Proofs.General.AuxModule76
import Proofs.General.AuxModule77
import Proofs.General.AuxLemmas862
import Proofs.General.AuxModule65
import Proofs.General.AuxLemmas927
import Proofs.General.AuxLemmas760
import Proofs.General.AuxModule63
import Proofs.General.AuxLemmas834
import Proofs.General.AuxModule73
import Proofs.General.AuxModule61
import Proofs.General.AuxModule79
import Proofs.General.AuxLemmas805
import Proofs.General.AuxLemmas755
import Proofs.General.AuxLemmas847
import Proofs.General.AuxLemmas719
import Proofs.Scheme.SchemeDefs
import Proofs.General.AuxModule71
import Proofs.General.AuxLemmas765
import Proofs.General.AuxLemmas901
import Proofs.General.AuxDefs31

namespace aux_sym_5167.AuxNs6225

open AuxNs9 AuxStruct276

theorem aux_sym_4581 : AuxNs360 :=
  ⟨aux_sym_25.aux_sym_6321, AuxNs36.done, Inter.done, AuxNs4727.done, AuxNs18.done, Val.aux_sym_8186, Loc.done⟩

theorem aux_lem_20723 : AuxStruct227 :=
  ⟨aux_sym_2113, aux_lem_11025, fun c p v m => aux_lem_24908 c p v v.aux_sym_962 m.pole, aux_sym_216, aux_sym_170.aux_sym_8186, AuxNs96.aux_sym_8186, AuxStruct29.done, aux_sym_3333⟩

theorem aux_lem_32351 : linearMapDef_73 ∧ submoduleFinsetDef_5 ∧ finsetSumDef_145 :=
  ⟨Inter.done aux_sym_6199 (AuxNs36.done aux_sym_6199), AuxNs4727.done aux_sym_6199 aux_sym_25.aux_sym_6321⟩

theorem aux_lem_17677 (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef) : AuxNs1184 := aux_sym_4581.aux_sym_668 aux_sym_6199 s

theorem aux_lem_11935 (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef) (d : auxDef_10453) : numberFieldDef_202 ∧ numberFieldPlaceMatrixDef_39 :=
  aux_decl_49 aux_sym_4581 aux_lem_20723 aux_sym_6199 (AuxNs6291.AuxNs105.done AuxNs6291.aux_sym_97).2.2.1
    (AuxNs727.AuxNs266.done aux_sym_6199.fld_761 aux_sym_6199.aux_sym_5632 aux_sym_6199.fld_405) s d

theorem aux_lem_293 (k : Scheme.AuxStruct70) (w : AuxNs2369.algHomDef_38) : aux_sym_3661.AuxStruct184 :=
  have v := aux_sym_4581.aux_sym_8186 aux_sym_6199
  have c := aux_lem_20723.fld_2074 aux_sym_6199.aux_sym_5632 aux_sym_2113 v (aux_lem_11025 aux_sym_2113)
  have p := Scheme.aux_decl_453 k aux_sym_6199.aux_sym_5632
  ⟨aux_sym_6199.aux_sym_5632, v, Val.aux_lem_11161 Val.aux_lem_23522, aux_sym_2113, c, AuxNs3629 aux_sym_6199.aux_sym_5632 c.eq, AuxNs3882 aux_sym_6199.aux_sym_5632 aux_sym_2113, k, w,
    p.aux_sym_9971, p.fld_1750, p.aux_sym_2496, p.fld_2239, p.aux_sym_7349, p.aux_sym_8957, p.fld_2952, p.aux_sym_8856, p.aux_sym_8097, p.aux_sym_10633,
    p.fld_2601, p.aux_sym_7155⟩

theorem aux_lem_22476 (k : Scheme.AuxStruct70) (w : AuxNs2369.algHomDef_38) : numberFieldDef_165 := (aux_sym_3661.done (aux_lem_293 k w)).1

theorem aux_lem_28438 (k : Scheme.AuxStruct70) (w : AuxNs2369.algHomDef_38) (p : ∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g)
    (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef) (d : auxDef_10453) : numberFieldFinrankFinsetDef_23 ∧ numberFieldFinrankIdealDef_4 :=
  ⟨Scheme.done k aux_sym_6199.aux_sym_5632 p (aux_lem_11935 s d).1, (aux_sym_3661.done (aux_lem_293 k w)).2 p (aux_lem_11935 s d).2⟩

end aux_sym_5167.AuxNs6225
