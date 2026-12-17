import Proofs.Galois.GaloisIntermediateFieldNumberField28

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
open AuxNs204

def auxDef_10644 : Prop := AuxNs66 → AuxNs417

def auxDef_9957 : Prop := AuxNs66 → intermediateFieldPolyAlgHomDef → AuxNs417 → auxDef_50

def auxDef_9471 : Prop := AuxNs66 → auxDef_1866

def auxDef_5078 : Prop := AuxNs66 → AuxNs5507

def auxDef_4513 : Prop := AuxNs66 → auxDef_50 → auxDef_1866 → AuxNs5507 → auxDef_7441

def auxDef_8991 : Prop := aux_sym_279.numberFieldPlaceAlgHomDef_4 → AuxNs66 → auxDef_1866 → AuxNs5507 → AuxNs354 → numberFieldPlaceLaurentDef_2

def auxDef_10306 : Prop := AuxNs66 → auxDef_1866 → AuxNs5507 → numberFieldPlaceLaurentDef_2 → auxDef_10736

def auxDef_5496 : Prop := AuxNs263 → continuousDef_12 → continuousDef_18

def auxDef_10482 : Prop := AuxNs5507 → continuousDef_18 → auxDef_6084

structure AuxNs5867 : Prop where
  aux_sym_5999 : intermediateFieldPolyAlgHomDef
  aux_sym_3533 : auxDef_10644
  maximal : auxDef_9957
  aux_sym_6109 : auxDef_9471
  aux_sym_5357 : auxDef_5078
  aux_sym_8956 : auxDef_4513
  aux_sym_6812 : AuxNs354
  aux_sym_3645 : auxDef_8991
  aux_sym_4333 : auxDef_10306
  aux_sym_405 : auxDef_5496
  aux_sym_10914 : auxDef_10482
  aux_sym_2640 : auxDef_12446

theorem AuxNs5867.top (s : AuxNs5867)
    (aux_sym_8186 : AuxNs263)
    (aux_sym_6718 : continuousDef_12)
    (h_step_30641 : aux_sym_279.numberFieldPlaceAlgHomDef_4)
    (cells : AuxNs66) : aux_decl_618 := by
  have aux_sym_5999 : intermediateFieldPolyAlgHomDef := s.aux_sym_5999
  have aux_sym_3533 : AuxNs417 := s.aux_sym_3533 cells
  have maximal : auxDef_50 := s.maximal cells aux_sym_5999 aux_sym_3533
  have aux_sym_6109 : auxDef_1866 := s.aux_sym_6109 cells
  have aux_sym_5357 : AuxNs5507 := s.aux_sym_5357 cells
  have aux_sym_8956 : auxDef_7441 := s.aux_sym_8956
    cells maximal aux_sym_6109 aux_sym_5357
  have aux_sym_6812 : AuxNs354 := s.aux_sym_6812
  have aux_sym_3645 : numberFieldPlaceLaurentDef_2 := s.aux_sym_3645
    h_step_30641 cells aux_sym_6109 aux_sym_5357 aux_sym_6812
  have aux_sym_4333 : auxDef_10736 := s.aux_sym_4333
    cells aux_sym_6109 aux_sym_5357 aux_sym_3645
  have aux_sym_405 : continuousDef_18 := s.aux_sym_405 aux_sym_8186 aux_sym_6718
  have aux_sym_10914 : auxDef_6084 := s.aux_sym_10914 aux_sym_5357 aux_sym_405
  have aux_sym_2640 : auxDef_12446 := s.aux_sym_2640
  exact ⟨aux_sym_8956, aux_sym_4333, aux_sym_10914, aux_sym_2640⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
