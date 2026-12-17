import Proofs.Measure.MeasureIntegralNumberField7

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968.AuxNs204

def AuxNs1168 : Prop := AuxNs2876 → auxDef_13564 → AuxNs287

def auxDef_4948 : Prop := AuxNs3808 → auxDef_11552

def auxDef_6696 : Prop := AuxNs3808 → AuxNs6813

def auxDef_6310 : Prop := AuxNs3808 → AuxNs6065

def auxDef_2229 : Prop := AuxNs2876 → AuxNs2278

def auxDef_8553 : Prop := AuxNs2876 → AuxNs2278 → AuxNs4633

def auxDef_972 : Prop := AuxNs66 → AuxNs1996

def auxDef_12167 : Prop := AuxNs1996 → auxDef_171

def AuxNs2456 : Prop := AuxNs2876 → auxDef_277

def auxDef_8958 : Prop := AuxNs1996 → auxDef_277 → AuxNs41

def auxDef_2577 : Prop := AuxNs66 → AuxNs41 → AuxNs5932

def auxDef_613 : Prop := AuxNs66 → AuxNs1996 → auxDef_277 → AuxNs5932 → laurentDef_4

def auxDef_12727 : Prop := AuxNs66 → AuxNs495

def auxDef_6074 : Prop := AuxNs66 → AuxNs495 → numberFieldDef_222

def auxDef_1679 : Prop := AuxNs66 → numberFieldDef_222 → numberFieldDef_54

def auxDef_857 : Prop := AuxNs66 → AuxNs1996 → auxDef_171 → AuxNs5932 → laurentDef_4 → AuxNs495 → numberFieldDef_222 →
    aux_sym_126

def auxDef_4131 : Prop := aux_sym_279.numberFieldFinrankAlgHomDef_31 → aux_sym_279.numberFieldPlaceAlgHomDef_4 → AuxNs287 → auxDef_11552 → AuxNs6813 →
    AuxNs6065 → AuxNs4633 → aux_sym_126 → auxDef_1326

def auxDef_6392 : Prop := auxDef_1326 → aux_sym_8946

structure AuxNs5867 : Prop where
  aux_sym_6839 : AuxNs2876
  aux_sym_9890 : auxDef_13564
  discriminant : AuxNs1168
  aux_sym_10857 : AuxNs3808
  aux_sym_6976 : auxDef_4948
  nodal : auxDef_6696
  aux_sym_3008 : auxDef_6310
  aux_sym_8827 : auxDef_2229
  aux_sym_6039 : auxDef_8553
  aux_sym_1831 : auxDef_972
  position : auxDef_12167
  kernel : AuxNs2456
  cech : auxDef_8958
  aux_sym_430 : auxDef_2577
  aux_sym_1488 : auxDef_613
  aux_sym_2370 : auxDef_12727
  aux_sym_2005 : auxDef_6074
  aux_sym_1929 : auxDef_1679
  pointed : auxDef_857
  aux_sym_8019 : auxDef_4131
  aux_sym_1114 : auxDef_6392

theorem AuxNs5867.top (s : AuxNs5867)
    (aux_sym_5241 : aux_sym_279.numberFieldFinrankAlgHomDef_31)
    (h_step_30641 : aux_sym_279.numberFieldPlaceAlgHomDef_4)
    (cells : AuxNs66) : aux_sym_8946 ∧ numberFieldDef_54 := by
  have aux_sym_6839 : AuxNs2876 := s.aux_sym_6839
  have aux_sym_9890 : auxDef_13564 := s.aux_sym_9890
  have discriminant : AuxNs287 := s.discriminant aux_sym_6839 aux_sym_9890
  have aux_sym_10857 : AuxNs3808 := s.aux_sym_10857
  have aux_sym_6976 : auxDef_11552 := s.aux_sym_6976 aux_sym_10857
  have nodal : AuxNs6813 := s.nodal aux_sym_10857
  have aux_sym_3008 : AuxNs6065 := s.aux_sym_3008 aux_sym_10857
  have aux_sym_8827 : AuxNs2278 := s.aux_sym_8827 aux_sym_6839
  have aux_sym_6039 : AuxNs4633 := s.aux_sym_6039 aux_sym_6839 aux_sym_8827
  have aux_sym_1831 : AuxNs1996 := s.aux_sym_1831 cells
  have position : auxDef_171 := s.position aux_sym_1831
  have kernel : auxDef_277 := s.kernel aux_sym_6839
  have cech : AuxNs41 := s.cech aux_sym_1831 kernel
  have aux_sym_430 : AuxNs5932 := s.aux_sym_430 cells cech
  have aux_sym_1488 : laurentDef_4 := s.aux_sym_1488
    cells aux_sym_1831 kernel aux_sym_430
  have aux_sym_2370 : AuxNs495 := s.aux_sym_2370 cells
  have aux_sym_2005 : numberFieldDef_222 := s.aux_sym_2005 cells aux_sym_2370
  have aux_sym_1929 : numberFieldDef_54 := s.aux_sym_1929 cells aux_sym_2005
  have pointed : aux_sym_126 := s.pointed
    cells aux_sym_1831 position aux_sym_430 aux_sym_1488 aux_sym_2370 aux_sym_2005
  have aux_sym_8019 : auxDef_1326 := s.aux_sym_8019
    aux_sym_5241 h_step_30641 discriminant aux_sym_6976 nodal aux_sym_3008 aux_sym_6039 pointed
  have aux_sym_1114 : aux_sym_8946 := s.aux_sym_1114 aux_sym_8019
  exact ⟨aux_sym_1114, aux_sym_1929⟩

end aux_sym_5167.aux_sym_7962.AuxNs1513
