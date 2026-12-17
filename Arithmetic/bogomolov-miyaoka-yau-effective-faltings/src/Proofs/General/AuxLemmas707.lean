import Proofs.MvPolynomial.MvpolyLaurentMatrix3

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
open AuxNs204

def auxDef_9773 : Prop := auxDef_12900 → auxDef_6098

def auxDef_853 : Prop := auxDef_12900 → mvpolyLaurentCoeffDef_2

def auxDef_3723 : Prop := AuxNs347 → auxDef_12900 → auxDef_6098 → mvpolyLaurentCoeffDef_2 → AuxNs1840

def AuxNs1088 : Prop := AuxNs282 → AuxNs6786

def auxDef_13007 : Prop := AuxNs347 → AuxNs1840 → mvpolyRingHomFinsetDef_10

def auxDef_296 : Prop := AuxNs347 → auxDef_12900 → laurentAlgHomDef_14

def auxDef_4230 : Prop := AuxNs347 → auxDef_12900 → laurentAlgHomDef_16

def auxDef_5031 : Prop := AuxNs66 → auxDef_6098 → auxDef_7754

def auxDef_1993 : Prop := AuxNs347 → mvpolyOptionAevalDef_18 → auxDef_12900 → AuxNs1840 → AuxNs6786 → AuxNs310 → mvpolyAevalDef_73

def auxDef_7321 : Prop := AuxNs347 → mvpolyOptionAevalDef_18 → auxDef_12900 → auxDef_6098 → mvpolyRingHomFinsetDef_10 → auxDef_7754 →
    mvpolyAevalDef_97

def auxDef_14123 : Prop := AuxNs66 → mvpolyOptionAevalDef_18 → auxDef_12900 → mvpolyRingHomFinsetDef_10 → laurentAlgHomDef_14 → laurentAlgHomDef_16 → mvpolyRingHomAevalDef_9

def auxDef_8837 : Prop := AuxNs66 → mvpolyAevalDef_73 → mvpolyAevalDef_97 → mvpolyRingHomAevalDef_9 → auxDef_175

structure AuxNs5867 : Prop where
  aux_sym_5231 : mvpolyOptionAevalDef_18
  aux_sym_9467 : auxDef_12900
  aux_sym_5120 : auxDef_9773
  aux_sym_4652 : auxDef_853
  aux_sym_3270 : auxDef_3723
  zero : AuxNs282
  aux_sym_8732 : AuxNs1088
  trunc : AuxNs310
  aux_sym_8206 : auxDef_13007
  aux_sym_8285 : auxDef_296
  aux_sym_6840 : auxDef_4230
  aux_sym_1311 : auxDef_5031
  aux_sym_6396 : auxDef_1993
  aux_sym_9770 : auxDef_7321
  aux_sym_10089 : auxDef_14123
  aux_sym_10631 : auxDef_8837

theorem AuxNs5867.top (s : AuxNs5867)
    (aux_sym_10313 : AuxNs347)
    (cells : AuxNs66) : auxDef_175 := by
  have aux_sym_5231 : mvpolyOptionAevalDef_18 := s.aux_sym_5231
  have aux_sym_9467 : auxDef_12900 := s.aux_sym_9467
  have aux_sym_5120 : auxDef_6098 := s.aux_sym_5120 aux_sym_9467
  have aux_sym_4652 : mvpolyLaurentCoeffDef_2 := s.aux_sym_4652 aux_sym_9467
  have aux_sym_3270 : AuxNs1840 := s.aux_sym_3270
    aux_sym_10313 aux_sym_9467 aux_sym_5120 aux_sym_4652
  have zero : AuxNs282 := s.zero
  have aux_sym_8732 : AuxNs6786 := s.aux_sym_8732 zero
  have trunc : AuxNs310 := s.trunc
  have aux_sym_8206 : mvpolyRingHomFinsetDef_10 := s.aux_sym_8206 aux_sym_10313 aux_sym_3270
  have aux_sym_8285 : laurentAlgHomDef_14 := s.aux_sym_8285 aux_sym_10313 aux_sym_9467
  have aux_sym_6840 : laurentAlgHomDef_16 := s.aux_sym_6840 aux_sym_10313 aux_sym_9467
  have aux_sym_1311 : auxDef_7754 := s.aux_sym_1311 cells aux_sym_5120
  have aux_sym_6396 : mvpolyAevalDef_73 := s.aux_sym_6396
    aux_sym_10313 aux_sym_5231 aux_sym_9467 aux_sym_3270 aux_sym_8732 trunc
  have aux_sym_9770 : mvpolyAevalDef_97 := s.aux_sym_9770
    aux_sym_10313 aux_sym_5231 aux_sym_9467 aux_sym_5120 aux_sym_8206 aux_sym_1311
  have aux_sym_10089 : mvpolyRingHomAevalDef_9 := s.aux_sym_10089
    cells aux_sym_5231 aux_sym_9467 aux_sym_8206 aux_sym_8285 aux_sym_6840
  have aux_sym_10631 : auxDef_175 := s.aux_sym_10631
    cells aux_sym_6396 aux_sym_9770 aux_sym_10089
  exact aux_sym_10631

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
