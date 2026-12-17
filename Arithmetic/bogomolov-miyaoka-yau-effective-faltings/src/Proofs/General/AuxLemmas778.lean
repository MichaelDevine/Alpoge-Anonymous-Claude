import Proofs.MvPolynomial.MvpolyLaurentRingHom2

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open Cone AuxNs204

def auxDef_6084 : Prop := AuxNs263 → continuousDef_12 → AuxNs66 → auxDef_10378 System.AuxNs263 → algHomSubalgebraDef_2 → ringHomComplexDef_32 →
    ringHomComplexContinuousDef → complexLogFinsetDef → auxDef_10378 System.algHomDef_235

def auxDef_12446 : Prop := aux_sym_279.numberFieldPlaceAlgHomDef_4 → auxDef_175 → auxDef_10378 System.AuxNs263 → auxDef_10378 System.AuxNs5246 →
    auxDef_14184 (fun s => ack 18 (s + 5)) → auxDef_10736 → auxDef_12809 ∧ auxDef_1243

theorem aux_lem_8842 (aux_sym_8186 : AuxNs263) (aux_sym_5318 : continuousDef_12) (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (cells : AuxNs66)
    (aux_sym_10631 : auxDef_175) (aux_sym_8956 : auxDef_10378 System.AuxNs263) (aux_sym_724 : algHomSubalgebraDef_2) (aux_sym_10093 : ringHomComplexDef_32)
    (aux_sym_8097 : ringHomComplexContinuousDef) (aux_sym_1613 : complexLogFinsetDef) (weights : auxDef_6084) (aux_sym_4531 : auxDef_11920)
    (height : auxDef_14184 fun s => ack 18 (s + 5)) (h_step_22333 : auxDef_10736) (last : auxDef_12446) :
    auxDef_12809 ∧ auxDef_1243 :=
  last aux_sym_10018 aux_sym_10631 aux_sym_8956 (fun g S Q co cell hg h => aux_sym_4531 Q (aux_sym_8956 g S Q co cell hg h)
    (weights aux_sym_8186 aux_sym_5318 cells aux_sym_8956 aux_sym_724 aux_sym_10093 aux_sym_8097 aux_sym_1613 g S Q co cell hg h)) height h_step_22333

end aux_sym_5167.aux_sym_7962.AuxNs3968
