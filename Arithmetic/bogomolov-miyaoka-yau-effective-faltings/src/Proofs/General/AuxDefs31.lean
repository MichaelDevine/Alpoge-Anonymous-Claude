import Proofs.General.AuxLemmas694
import Proofs.General.AuxLemmas936
import Proofs.General.AuxLemmas938
import Proofs.General.AuxLemmas718
import Proofs.General.AuxLemmas692
import Proofs.Scheme.SchemeDefs2
import Proofs.Finsupp.FinsuppMod2
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank7

namespace aux_sym_5167.AuxNs6225

open AuxNs6291 AuxNs9

structure AuxNs360 : Prop where
  aux_sym_6321 : auxDef_11553
  line : AuxStruct41 → AuxStruct222
  inter : AuxStruct41 → AuxStruct222 → linearMapDef_73
  fld_1284 : AuxStruct41 → auxDef_11553 → submoduleFinsetDef_5 ∧ finsetSumDef_145
  sheaf : AuxStruct41 → AuxStruct222 → AuxNs3358.intermediateFieldLinIndepAlgHomDef → linearMapDef_73 → submoduleFinsetDef_5 → finsetSumDef_145 → AuxNs1184
  val : AuxNs2638 → auxDef_126 → AuxNs6813.valuationAlgHomNnrealDef_20 → AuxNs6813.algHomDef_105 → Val.AuxNs263
  cert : Loc.AuxNs210 → aux_sym_141

structure AuxStruct227 : Prop where
  place : AuxNs1230
  fld_2995 : AuxNs1230 → AuxStruct317
  fld_2074 : AuxNs2638 → AuxNs1230 → Val.AuxNs263 → AuxStruct317 → AuxStruct260
  core : AuxNs2638 → AuxNs1230 → AuxStruct317 → AuxStruct260 → AuxNs9.Core
  term : ValuationNormNnrealStruct → AuxNs6813.valuationAlgHomNnrealDef_20 → Val.AuxNs263 → AuxNs1230 → AuxNs727.Dual → aux_sym_170.AuxNs263
  aux_sym_10485 : AuxNs2638 → AuxNs6813.algHomDef_105 → Val.AuxNs263 → AuxNs96.AuxNs263
  data : AuxStruct41 → auxDef_12150 → Val.AuxNs263 → AuxNs1230 → aux_sym_170.AuxNs263 → AuxNs96.AuxNs263 → aux_sym_141 → AuxNs1184 → AuxNs326 ∧ numberFieldMvpolyDef_16
  aux_sym_3333 : AuxNs1230 → AuxStruct317 → AuxNs9.aux_decl_748 → AuxNs9.Core → auxDef_10453 →
    (AuxNs326 → numberFieldDef_202) ∧ (numberFieldMvpolyDef_16 → numberFieldPlaceMatrixDef_39)

theorem AuxNs360.aux_sym_8186 (g : AuxNs360) (k : AuxStruct41) : Val.AuxNs263 := g.val k.aux_sym_5632 k.pairing k.fld_405 k.fld_2115

theorem AuxNs360.aux_sym_668 (g : AuxNs360) (k : AuxStruct41) (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef) : AuxNs1184 :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.fld_1284 k g.aux_sym_6321).1 (g.fld_1284 k g.aux_sym_6321).2

theorem aux_decl_49 (g : AuxNs360) (a : AuxStruct227) (k : AuxStruct41) (n : auxDef_12150) (u : AuxNs727.Dual) (s : AuxNs3358.intermediateFieldLinIndepAlgHomDef)
    (d : auxDef_10453) : numberFieldDef_202 ∧ numberFieldPlaceMatrixDef_39 :=
  have v := g.aux_sym_8186 k
  have m := a.fld_2995 a.place
  have c := a.fld_2074 k.aux_sym_5632 a.place v m
  have r := a.data k n v a.place (a.term k.fld_761 k.fld_405 v a.place u) (a.aux_sym_10485 k.aux_sym_5632 k.fld_2115 v)
    (g.cert (Loc.aux_sym_6476 k (g.line k) v)) (g.aux_sym_668 k s)
  have e := a.aux_sym_3333 a.place m c.form (a.core k.aux_sym_5632 a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end aux_sym_5167.AuxNs6225
