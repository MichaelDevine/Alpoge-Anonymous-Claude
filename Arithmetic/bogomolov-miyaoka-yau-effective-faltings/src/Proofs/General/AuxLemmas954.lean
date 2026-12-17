import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

theorem aux_lem_18795 (l1 : auxDef_12296) (aux_sym_1247 : auxDef_3644) (aux_sym_2187 : auxDef_1978) (aux_sym_3490 : auxDef_9663) (aux_sym_10256 : auxDef_9042)
    (aux_sym_6523 : auxDef_12027) (aux_sym_2344 : auxDef_3126) (h_step_23250 : AuxNs1490) : auxDef_11051 :=
  have co := aux_sym_3490 l1 (aux_sym_1247 l1) aux_sym_2187
  h_step_23250 aux_sym_2187 co (aux_sym_10256 aux_sym_2187 co) (aux_sym_2344 l1 aux_sym_2187 aux_sym_6523)

theorem aux_lem_11560 (h1 : auxDef_12770) (h2 : auxDef_9098) (h3 : auxDef_2246) (aux_sym_5336 : auxDef_6452) (aux_sym_5555 : auxDef_12284)
    (aux_sym_3657 : auxDef_3193) (aux_sym_9236 : auxDef_5266) (aux_sym_4183 : auxDef_5603) (c : AuxNs2638) : auxDef_126 :=
  have lo := h3 c (h1 c) (h2 c)
  have aux_sym_1211 := aux_sym_5336 c (h1 c) lo
  aux_sym_4183 c (h1 c) (h2 c) aux_sym_1211 (aux_sym_5555 c (h1 c) (h2 c) lo aux_sym_1211) (aux_sym_3657 c (h1 c) (h2 c) lo aux_sym_1211) (aux_sym_9236 c (h1 c) lo aux_sym_1211)

theorem aux_lem_324 (l1 : auxDef_12296) (aux_sym_1247 : auxDef_3644) (aux_sym_2187 : auxDef_1978) (aux_sym_3490 : auxDef_9663) (aux_sym_10256 : auxDef_9042)
    (aux_sym_6523 : auxDef_12027) (aux_sym_2344 : auxDef_3126) (h_step_23250 : AuxNs1490) (aux_sym_5791 : auxDef_10096) (h1 : auxDef_12770) (h2 : auxDef_9098)
    (h3 : auxDef_2246) (h4 : auxDef_5123) (h5 : auxDef_8976) (aux_sym_10106 : auxDef_10250) (h7 : auxDef_7326) (h_step_21241 : auxDef_10767)
    (h_step_256 : AuxNs2262) (aux_sym_5336 : auxDef_6452) (aux_sym_5555 : auxDef_12284) (aux_sym_3657 : auxDef_3193) (aux_sym_9236 : auxDef_5266) (aux_sym_4183 : auxDef_5603)
    (s1 : auxDef_12834) (s2 : auxDef_11080) (aux_sym_7098 : auxDef_13833) (m1 : auxDef_3668) (aux_sym_1112 : auxDef_8891) (aux_sym_9946 : auxDef_11362)
    (aux_sym_3185 : auxDef_1455) (aux_sym_8362 : auxDef_754) (aux_sym_4723 : auxDef_3229) (aux_sym_6905 : auxDef_11923) (aux_sym_9427 : auxDef_3845) (aux_sym_5558 : auxDef_5940)
    (aux_sym_8388 : auxDef_13729) (aux_sym_629 : auxDef_8035) (aux_sym_6260 : auxDef_5650) (g1 : auxDef_5518) (g2 : auxDef_8865) (aux_sym_8244 : auxDef_12877)
    (aux_sym_10718 : auxDef_11324) (aux_sym_1654 : auxDef_5102) (aux_sym_4651 : auxDef_4096) (aux_sym_421 : auxDef_12616) (c : AuxNs2638) (a : ValuationNormNnrealStruct)
    (m : AuxNs5595) (f : AuxNs5246) (r : finrankSumDef_3) (b : submoduleLinIndepDef_2) (n : auxDef_4424) (s : auxDef_483) :
    auxDef_126 ∧ AuxNs6662 ∧ auxDef_10442 ∧ auxDef_13941 :=
  have v := aux_lem_18795 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256 aux_sym_6523 aux_sym_2344 h_step_23250
  have p := aux_lem_11560 h1 h2 h3 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 c
  have co := h1 c
  have la := h2 c
  have lo := h3 c co la
  have cs := h4 c co la lo
  have aux_sym_7413 := aux_sym_10106 c co lo
  have aux_sym_1211 := aux_sym_5336 c co lo
  have aux_sym_1168 := m1 c a m f
  have rc := aux_sym_1112 c m f co aux_sym_1168
  have aux_sym_3555 := aux_sym_9946 c m f la aux_sym_1168
  have aux_sym_8801 := aux_sym_3185 c m co lo aux_sym_1168 rc aux_sym_3555
  have aux_sym_3428 := aux_sym_6905 c co la lo aux_sym_1168 rc aux_sym_8801 (aux_sym_8362 a) (aux_sym_4723 c m f r co la lo aux_sym_1168 rc)
  have lt := aux_sym_629 aux_sym_7413 (aux_sym_7098 c co la v (s1 cs) (s2 c m)) aux_sym_1168 aux_sym_8801 aux_sym_3428 (aux_sym_9427 c m f r co aux_sym_1168 rc) (aux_sym_5558 m f aux_sym_1168)
    (aux_sym_8388 c f co lo aux_sym_1168 rc aux_sym_3555 aux_sym_8801)
  ⟨p, g2 c a, aux_sym_8244 a n p (g2 c a) (aux_sym_6260 c m f co lo aux_sym_1211 (aux_sym_5555 c co la lo aux_sym_1211) aux_sym_1168 rc aux_sym_3555 aux_sym_8801 aux_sym_3428) (g1 c a m f b),
    aux_sym_421 a s b (aux_sym_10718 c a) (aux_sym_4651 c a m b la lo aux_sym_7413 (h_step_21241 c co la (h7 c co lo) (h5 c co la v cs)) (h_step_256 c co aux_sym_5791) lt
      (aux_sym_1654 c (g2 c a)))⟩

end aux_sym_5167.AuxNs6291.AuxNs253
