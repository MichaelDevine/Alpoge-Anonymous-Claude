import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly98

namespace aux_sym_5167.AuxNs5921

def auxDef_14075 : Prop :=
  algHomDef_195 → Integral

def auxDef_8643 : Prop :=
  AuxNs5216.intermediateFieldMvpolyFinsetDef_3 → intermediateFieldDef_74

def auxDef_13745 : Prop :=
  auxDef_4571 → intermediateFieldDef_74 → intermediateFieldDef_49

def AuxNs4535 : Prop :=
  Integral → intermediateFieldDef_49 → mvpolyDef_284

def AuxNs6271 : Prop :=
  AuxNs5216.auxDef_8498 → AuxNs354

def auxDef_1914 : Prop :=
  algHomDef_51 → AuxNs320 → algHomDef_77 → AuxNs354 → auxDef_13887

def auxDef_14135 : Prop :=
  AuxNs5216.derivationDef_4 → intermediateFieldDerivationMatrixDef_2

def AuxNs1490 : Prop :=
  AuxNs5216.auxDef_196 → AuxNs5216.derivationDef_4 → intermediateFieldDerivationMatrixDef_2 → auxDef_11051

def auxDef_1603 : Prop :=
  AuxNs5216.derivationDef_4 → algHomComapDef_9 → algHomSubfieldDef_2 → AuxNs354 → auxDef_13887 → auxDef_11051 → polyAevalDef_8 → algHomDef_145

def auxDef_4683 : Prop :=
  algHomDef_195 → auxDef_13682

def AuxNs6514 : Prop :=
  algHomDef_51 → AuxNs320 → algHomDef_77 → AuxNs275

def auxDef_6395 : Prop :=
  AuxNs5216.auxDef_196 → AuxNs5216.derivationDef_4 → algHomDef_51 → AuxNs354 → intermediateFieldAlgHomDef_17

def auxDef_12586 : Prop :=
  algHomDef_51 → algHomSubfieldDef_2 → algHomDef_145 → auxDef_13682 → algHomDef_207 → AuxNs275 → intermediateFieldAlgHomDef_17 → auxDef_40

structure AuxNs5867 : Prop where
  aux_sym_9175 : algHomDef_195
  integral : auxDef_14075
  aux_sym_3366 : auxDef_4571
  aux_sym_5984 : auxDef_8643
  aux_sym_10078 : auxDef_13745
  aux_sym_735 : AuxNs4535
  aux_sym_1931 : algHomDef_51
  radical : AuxNs320
  aux_sym_10465 : algHomDef_77
  aux_sym_2876 : algHomComapDef_9
  aux_sym_10805 : algHomSubfieldDef_2
  aux_sym_6812 : AuxNs6271
  aux_sym_3862 : auxDef_1914
  aux_sym_1585 : auxDef_14135
  vertical : AuxNs1490
  aux_sym_830 : polyAevalDef_8
  aux_sym_9074 : auxDef_1603
  aux_sym_2462 : auxDef_4683
  aux_sym_3499 : algHomDef_207
  multiplicity : AuxNs6514
  aux_sym_4174 : auxDef_6395
  aux_sym_9063 : auxDef_12586

theorem aux_lem_11647 (s : AuxNs5867)
    (aux_sym_3601 : AuxNs5216.intermediateFieldMvpolyFinsetDef_3)
    (aux_sym_8805 : AuxNs5216.auxDef_8498)
    (localFrame : AuxNs5216.derivationDef_4)
    (evaluation : AuxNs5216.auxDef_196) :
    Integral ∧ auxDef_40 ∧ intermediateFieldDef_49 ∧ mvpolyDef_284 := by
  have aux_sym_9175 : algHomDef_195 :=
    s.aux_sym_9175
  have integral : Integral :=
    s.integral aux_sym_9175
  have aux_sym_3366 : auxDef_4571 :=
    s.aux_sym_3366
  have aux_sym_5984 : intermediateFieldDef_74 :=
    s.aux_sym_5984 aux_sym_3601
  have aux_sym_10078 : intermediateFieldDef_49 :=
    s.aux_sym_10078 aux_sym_3366 aux_sym_5984
  have aux_sym_735 : mvpolyDef_284 :=
    s.aux_sym_735 integral aux_sym_10078
  have aux_sym_1931 : algHomDef_51 :=
    s.aux_sym_1931
  have radical : AuxNs320 :=
    s.radical
  have aux_sym_10465 : algHomDef_77 :=
    s.aux_sym_10465
  have aux_sym_2876 : algHomComapDef_9 :=
    s.aux_sym_2876
  have aux_sym_10805 : algHomSubfieldDef_2 :=
    s.aux_sym_10805
  have aux_sym_6812 : AuxNs354 :=
    s.aux_sym_6812 aux_sym_8805
  have aux_sym_3862 : auxDef_13887 :=
    s.aux_sym_3862 aux_sym_1931 radical aux_sym_10465 aux_sym_6812
  have aux_sym_1585 : intermediateFieldDerivationMatrixDef_2 :=
    s.aux_sym_1585 localFrame
  have vertical : auxDef_11051 :=
    s.vertical evaluation localFrame aux_sym_1585
  have aux_sym_830 : polyAevalDef_8 :=
    s.aux_sym_830
  have aux_sym_9074 : algHomDef_145 :=
    s.aux_sym_9074 localFrame aux_sym_2876 aux_sym_10805 aux_sym_6812 aux_sym_3862 vertical aux_sym_830
  have aux_sym_2462 : auxDef_13682 :=
    s.aux_sym_2462 aux_sym_9175
  have aux_sym_3499 : algHomDef_207 :=
    s.aux_sym_3499
  have multiplicity : AuxNs275 :=
    s.multiplicity aux_sym_1931 radical aux_sym_10465
  have aux_sym_4174 : intermediateFieldAlgHomDef_17 :=
    s.aux_sym_4174 evaluation localFrame aux_sym_1931 aux_sym_6812
  have aux_sym_9063 : auxDef_40 :=
    s.aux_sym_9063 aux_sym_1931 aux_sym_10805 aux_sym_9074 aux_sym_2462 aux_sym_3499 multiplicity aux_sym_4174
  exact ⟨integral, aux_sym_9063, aux_sym_10078, aux_sym_735⟩

end aux_sym_5167.AuxNs5921
