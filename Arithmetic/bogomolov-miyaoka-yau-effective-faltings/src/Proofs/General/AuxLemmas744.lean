import Proofs.NumberField.NumberFieldPlaceMvpoly86

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109

def auxDef_11838 : Prop := AuxStruct306 → aux_decl_999

def auxDef_10498 : Prop := AuxStruct306 → aux_decl_999 → AuxNs6790

def auxDef_9706 : Prop := AuxStruct306 → AuxNs403

def auxDef_12702 : Prop := AuxStruct306 → aux_decl_999 → ringHomAlgHomDef_10

def auxDef_1861 : Prop := AuxStruct306 → aux_decl_999 → ringHomAlgHomDef_10 → laurentAlgHomDef_9

def auxDef_3744 : Prop := AuxStruct306 → aux_decl_999 → AuxNs6790 → ringHomAlgHomDef_10 → laurentAlgHomDef_9 → localRingAlgHomDef

def auxDef_7785 : Prop := AuxStruct306 → AuxNs403 → mvpolyAevalDef_100

def auxDef_4231 : Prop := AuxStruct306 → AuxNs228

def auxDef_11496 : Prop := AuxStruct306 → mvpolyAevalDef_100 → mvpolyAevalDef_78

def auxDef_6036 : Prop := AuxStruct306 → aux_decl_999 → mvpolyAevalDef_28

def auxDef_9147 : Prop := AuxStruct306 → aux_decl_999 → AuxNs403 → ringHomAlgHomDef_10 → AuxNs228 → mvpolyRingHomAevalDef_4

def auxDef_8837 : Prop := AuxStruct306 → ringHomAlgHomDef_10 → mvpolyAevalDef_78 → mvpolyAevalDef_28 → mvpolyRingHomAevalDef_4 → auxDef_175

def auxDef_8275 : Prop := AuxStruct306 → aux_decl_999 → ringHomAlgHomDef_10 → AuxNs77

def auxDef_11191 : Prop := AuxStruct306 → ringHomAlgHomDef_10 → AuxNs77 → auxDef_10799

def auxDef_2089 : Prop := AuxStruct306 → aux_decl_999 → ringHomAlgHomDef_10 → AuxNs77 → numberFieldPlaceDef_6

def auxDef_13870 : Prop := AuxStruct306 → aux_decl_999 → ringHomAlgHomDef_10 → numberFieldPlaceLaurentDef_4

def auxDef_10306 : Prop := AuxStruct306 → ringHomAlgHomDef_10 → AuxNs77 → numberFieldPlaceDef_6 → numberFieldPlaceLaurentDef_4 → auxDef_10736

def auxDef_10482 : Prop := AuxStruct306 → ringHomAlgHomDef_10 → AuxNs77 → auxDef_6084

def auxDef_10114 : Prop := AuxStruct306 → auxDef_10029

structure AuxNs5867 : Prop where
  aux_sym_2087 : auxDef_11838
  aux_sym_4944 : auxDef_10498
  linear : auxDef_9706
  aux_sym_3477 : auxDef_12702
  aux_sym_6319 : auxDef_1861
  aux_sym_3707 : auxDef_3744
  aux_sym_9609 : auxDef_7785
  transfer : auxDef_4231
  aux_sym_2652 : auxDef_11496
  aux_sym_2637 : auxDef_6036
  aux_sym_4013 : auxDef_9147
  aux_sym_10631 : auxDef_8837
  table : auxDef_8275
  aux_sym_4238 : auxDef_11191
  aux_sym_10872 : auxDef_2089
  aux_sym_6902 : auxDef_13870
  aux_sym_4333 : auxDef_10306
  aux_sym_10914 : auxDef_10482
  aux_sym_8903 : auxDef_10114
  aux_sym_6389 : auxDef_6833

theorem AuxNs5867.top (s : AuxNs5867)
    (aux_sym_5141 : AuxStruct306) : aux_decl_618 := by
  have aux_sym_2087 : aux_decl_999 := s.aux_sym_2087 aux_sym_5141
  have aux_sym_4944 : AuxNs6790 := s.aux_sym_4944 aux_sym_5141 aux_sym_2087
  have linear : AuxNs403 := s.linear aux_sym_5141
  have aux_sym_3477 : ringHomAlgHomDef_10 := s.aux_sym_3477 aux_sym_5141 aux_sym_2087
  have aux_sym_6319 : laurentAlgHomDef_9 := s.aux_sym_6319 aux_sym_5141 aux_sym_2087 aux_sym_3477
  have aux_sym_3707 : localRingAlgHomDef := s.aux_sym_3707
    aux_sym_5141 aux_sym_2087 aux_sym_4944 aux_sym_3477 aux_sym_6319
  have aux_sym_9609 : mvpolyAevalDef_100 := s.aux_sym_9609 aux_sym_5141 linear
  have transfer : AuxNs228 := s.transfer aux_sym_5141
  have aux_sym_2652 : mvpolyAevalDef_78 := s.aux_sym_2652 aux_sym_5141 aux_sym_9609
  have aux_sym_2637 : mvpolyAevalDef_28 := s.aux_sym_2637 aux_sym_5141 aux_sym_2087
  have aux_sym_4013 : mvpolyRingHomAevalDef_4 := s.aux_sym_4013
    aux_sym_5141 aux_sym_2087 linear aux_sym_3477 transfer
  have aux_sym_10631 : auxDef_175 := s.aux_sym_10631
    aux_sym_5141 aux_sym_3477 aux_sym_2652 aux_sym_2637 aux_sym_4013
  have table : AuxNs77 := s.table aux_sym_5141 aux_sym_2087 aux_sym_3477
  have aux_sym_4238 : auxDef_10799 := s.aux_sym_4238 aux_sym_5141 aux_sym_3477 table
  have aux_sym_10872 : numberFieldPlaceDef_6 := s.aux_sym_10872
    aux_sym_5141 aux_sym_2087 aux_sym_3477 table
  have aux_sym_6902 : numberFieldPlaceLaurentDef_4 := s.aux_sym_6902 aux_sym_5141 aux_sym_2087 aux_sym_3477
  have aux_sym_4333 : auxDef_10736 := s.aux_sym_4333
    aux_sym_5141 aux_sym_3477 table aux_sym_10872 aux_sym_6902
  have aux_sym_10914 : auxDef_6084 := s.aux_sym_10914 aux_sym_5141 aux_sym_3477 table
  have aux_sym_8903 : auxDef_10029 := s.aux_sym_8903 aux_sym_5141
  have aux_sym_6389 : auxDef_6833 := s.aux_sym_6389
  exact ⟨aux_sym_2087, aux_sym_3477, aux_sym_3707, table, aux_sym_10631, aux_sym_4238, aux_sym_4333, aux_sym_10914, aux_sym_8903, aux_sym_6389⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
