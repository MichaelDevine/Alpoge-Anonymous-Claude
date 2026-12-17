import Proofs.Galois.GaloisIntermediateFieldNumberField15

namespace aux_sym_5167.AuxNs5216

def AuxNs6810 : Prop := galoisAlgHomDef_3 → galoisAlgHomDef_2 → auxDef_8498

def auxDef_10653 : Prop := auxDef_8498 → algHomDef_132

def AuxNs828 : Prop := algHomDef_132 → intermediateFieldAlgHomFinsetDef_2 → auxDef_1888

def AuxNs1464 : Prop := auxDef_1888 → derivationDef_4

def auxDef_11073 : Prop := derivationDef_4 → auxDef_196 → AuxNs122

def auxDef_12416 : Prop := derivationDef_4 → auxDef_196 → numberFieldAlgHomDef_23

def auxDef_2533 : Prop := finsetDef_4 → auxDef_5635 → finsetISupDef → numberFieldAlgHomDef_23 → numberFieldFinrankAlgHomDef_21

def auxDef_4058 : Prop := AuxNs100 → AuxNs122 → numberFieldFinrankAlgHomDef_21 → numberFieldFinrankAlgHomDef_9

def auxDef_4344 : Prop := numberFieldFinrankAlgHomDef_9 → mvpolyAlgHomFinsetDef_2 → numberFieldMvpolyFinrankDef_21

def auxDef_3466 : Prop := numberFieldMvpolyFinrankDef_21 → numberFieldPlaceMvpolyDef_29

def auxDef_13298 : Prop := numberFieldPlaceMvpolyDef_29 → auxDef_6439

structure AuxNs5867 : Prop where
  aux_sym_4610 : galoisAlgHomDef_3
  aux_sym_3579 : galoisAlgHomDef_2
  aux_sym_8805 : AuxNs6810
  aux_sym_3835 : auxDef_10653
  aux_sym_884 : intermediateFieldAlgHomFinsetDef_2
  retraction : AuxNs828
  localFrame : AuxNs1464
  evaluation : auxDef_196
  compactness : finsetDef_4
  aux_sym_6571 : auxDef_5635
  aux_sym_9528 : finsetISupDef
  aux_sym_5319 : auxDef_11073
  aux_sym_8212 : auxDef_12416
  aux_sym_2225 : auxDef_2533
  aux_sym_3466 : auxDef_4058
  aux_sym_8495 : mvpolyAlgHomFinsetDef_2
  aux_sym_8020 : auxDef_4344
  aux_sym_7794 : auxDef_3466
  aux_sym_5941 : auxDef_13298

theorem aux_lem_11647 (s : AuxNs5867) (frames : AuxNs100) : numberFieldMvpolyFinrankDef_21 ∧ numberFieldPlaceMvpolyDef_29 ∧ auxDef_6439 := by
  have aux_sym_4610 : galoisAlgHomDef_3 := s.aux_sym_4610
  have aux_sym_3579 : galoisAlgHomDef_2 := s.aux_sym_3579
  have aux_sym_8805 : auxDef_8498 := s.aux_sym_8805 aux_sym_4610 aux_sym_3579
  have aux_sym_3835 : algHomDef_132 := s.aux_sym_3835 aux_sym_8805
  have aux_sym_884 : intermediateFieldAlgHomFinsetDef_2 := s.aux_sym_884
  have retraction : auxDef_1888 := s.retraction aux_sym_3835 aux_sym_884
  have localFrame : derivationDef_4 := s.localFrame retraction
  have evaluation : auxDef_196 := s.evaluation
  have compactness : finsetDef_4 := s.compactness
  have aux_sym_6571 : auxDef_5635 := s.aux_sym_6571
  have aux_sym_9528 : finsetISupDef := s.aux_sym_9528
  have aux_sym_5319 : AuxNs122 := s.aux_sym_5319 localFrame evaluation
  have aux_sym_8212 : numberFieldAlgHomDef_23 := s.aux_sym_8212 localFrame evaluation
  have aux_sym_2225 : numberFieldFinrankAlgHomDef_21 := s.aux_sym_2225 compactness aux_sym_6571 aux_sym_9528 aux_sym_8212
  have aux_sym_3466 : numberFieldFinrankAlgHomDef_9 := s.aux_sym_3466 frames aux_sym_5319 aux_sym_2225
  have aux_sym_8495 : mvpolyAlgHomFinsetDef_2 := s.aux_sym_8495
  have aux_sym_8020 : numberFieldMvpolyFinrankDef_21 := s.aux_sym_8020 aux_sym_3466 aux_sym_8495
  have aux_sym_7794 : numberFieldPlaceMvpolyDef_29 := s.aux_sym_7794 aux_sym_8020
  have aux_sym_5941 : auxDef_6439 := s.aux_sym_5941 aux_sym_7794
  exact ⟨aux_sym_8020, aux_sym_7794, aux_sym_5941⟩

end aux_sym_5167.AuxNs5216
