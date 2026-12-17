import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459

def auxDef_1548 : Prop := AuxNs376.AuxNs6543 → auxDef_10002
def auxDef_4048 : Prop := subalgebraDef_9 → auxDef_9999
def AuxNs1179 : Prop := AuxNs2882 → derivationDef_119 → auxDef_10002 → subalgebraDef_9 → auxDef_9999 → intermediateFieldSubalgebraDef_2 → auxDef_8338
def auxDef_2728 : Prop := derivationDef_119 → subalgebraDef_9 → derivationSubalgebraDef → AuxNs1830
def AuxNs2311 : Prop := derivationDef_119 → AuxNs426
def auxDef_12335 : Prop := AuxNs5779 → auxDef_419 → auxDef_11853
def auxDef_3452 : Prop := auxDef_419 → auxDef_11853 → derivationDef_34
def auxDef_5039 : Prop := mvpolyPolyComplexDef_46 → auxDef_419 → auxDef_7980
def auxDef_13249 : Prop := mvpolyPolyComplexDef_7 → mvpolyPolyLinIndepDef_3 → auxDef_419 → auxDef_8339
def auxDef_1423 : Prop := AuxNs263 → auxDef_868 → auxDef_419 → auxDef_11853 → derivationDef_34 → auxDef_7980 → auxDef_8339 →
  derivationSubalgebraComplexDef_4
def auxDef_7283 : Prop := AuxNs426 → mvpolySubalgebraComplexDef_3 → subalgebraComplexDef_2
def auxDef_801 : Prop := AuxNs263 → measureComplexNhdsDef → AuxNs318
def auxDef_10746 : Prop := convexMeasureMvpolyDef → measureComplexNhdsDef → mvpolySubalgebraComplexDef_3 → subalgebraComplexDef_2 → continuousCompactDistDef → mvpolySubalgebraComplexDef_5 →
  AuxNs318 → auxDef_7516
def auxDef_9441 : Prop := AuxNs263 → continuousDef_15 → auxDef_7516 → auxDef_13183 → auxDef_5159
def auxDef_1172 : Prop := derivationDef_119 → auxDef_8338 → AuxNs1830 → aux_sym_6058 → AuxNs6901 → derivationSubalgebraComplexDef_4 → AuxNs318 → auxDef_7516 →
  auxDef_13183 → auxDef_5159 → AuxNs98 → AuxNs80 → AuxNs3590

structure aux_sym_335 : Prop where
  aux_sym_5960 : AuxNs376.AuxNs6543
  aux_sym_3263 : AuxNs2882
  cover : auxDef_868
  aux_sym_4316 : AuxNs5779
  bounded : mvpolyPolyComplexDef_46
  aux_sym_1741 : mvpolyPolyComplexDef_7
  aux_sym_7218 : mvpolyPolyLinIndepDef_3

theorem aux_lem_9010 (h : aux_sym_335) (aux_sym_1508 : derivationDef_119) (model : auxDef_1548) (away : subalgebraDef_9)
    (aux_sym_10485 : auxDef_4048) (aux_sym_10806 : intermediateFieldSubalgebraDef_2) (atlas : AuxNs1179) (two : derivationSubalgebraDef) (glue : auxDef_2728)
    (presentation : AuxNs2311) (aux_sym_7269 : aux_sym_6058) (frame : AuxNs6901) (points : auxDef_419) (cover : auxDef_12335)
    (aux_sym_2725 : auxDef_3452) (aux_sym_5639 : auxDef_5039) (aux_sym_9318 : auxDef_13249) (aux_sym_2615 : auxDef_1423)
    (space : mvpolySubalgebraComplexDef_3) (inverse : auxDef_7283) (finite : continuousCompactDistDef) (extend : mvpolySubalgebraComplexDef_5)
    (projection : auxDef_801) (aux_sym_2006 : auxDef_10746) (aux_sym_8105 : auxDef_13183) (form : auxDef_9441)
    (aux_sym_4531 : auxDef_1172) (connected : convexMeasureMvpolyDef) (common : measureComplexNhdsDef) (comb : continuousDef_15)
    (canonical : AuxNs98) (aux_sym_8186 : AuxNs263) (positive : AuxNs80) : AuxNs3590 :=
  have hc := cover h.aux_sym_4316 points
  have hp := projection aux_sym_8186 common
  have hd := aux_sym_2006 connected common space (inverse (presentation aux_sym_1508) space) finite extend hp
  aux_sym_4531 aux_sym_1508 (atlas h.aux_sym_3263 aux_sym_1508 (model h.aux_sym_5960) away (aux_sym_10485 away) aux_sym_10806) (glue aux_sym_1508 away two) aux_sym_7269 frame
    (aux_sym_2615 aux_sym_8186 h.cover points hc (aux_sym_2725 points hc) (aux_sym_5639 h.bounded points)
      (aux_sym_9318 h.aux_sym_1741 h.aux_sym_7218 points)) hp hd aux_sym_8105 (form aux_sym_8186 comb hd aux_sym_8105) canonical positive

end aux_sym_5167.aux_sym_7962.aux_sym_279
