import Proofs.Topology.SubgroupEventuallyFilter

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open Order

def auxDef_12032 : Prop := AuxNs40 → cardDef_3

def auxDef_2531 : Prop := cardDef_3 → auxDef_1842

def auxDef_12431 : Prop := AuxNs40 → AuxNs364 → auxDef_9463 → cardDef_3 → AuxNs1540

def auxDef_8838 : Prop := AuxNs40 → AuxNs364 → auxDef_9091 → cardDef_3 → AuxNs1540 → auxDef_5619

def auxDef_13901 : Prop := auxDef_9091 → auxDef_13358 → cardDef_3 → auxDef_1842 → auxDef_5619 → auxDef_6052

def auxDef_8997 : Prop := AuxNs40 → AuxNs364 → cardDef_3 → AuxNs3908

def auxDef_4602 : Prop := AuxNs40 → AuxNs364 → finsetDef_7 → cardDef_3 → AuxNs3908 → AuxNs423

def auxDef_11841 : Prop := finsetDef_7 → cardDef_3 → AuxNs423 → auxDef_1006

def auxDef_5441 : Prop := AuxNs40 → AuxNs364 → cardDef_3 → AuxNs3908 → finsetCardSumDef_19

def auxDef_1077 : Prop := AuxNs40 → AuxNs364 → cardDef_3 → AuxNs423 → finsetCardSumDef_19 → AuxNs704

def auxDef_5944 : Prop := cardDef_3 → auxDef_1842 → AuxNs423 → auxDef_7602

def auxDef_11967 : Prop := AuxNs40 → AuxNs364 → cardDef_3 → AuxNs423 → finsetCardSumDef_19 → aux_sym_34

def auxDef_9617 : Prop := cardDef_3 → AuxNs423 → auxDef_13338

def auxDef_5783 : Prop := AuxNs40 → AuxNs364 → finsetDef_7 → cardDef_3 → AuxNs423 → cardDef_138

def auxDef_2981 : Prop := finsetDef_7 → cardDef_3 → auxDef_1006 → auxDef_13338 → cardDef_138 → AuxNs3

def auxDef_310 : Prop := auxDef_6424 → finsetDef_7 → cardDef_3 → auxDef_1842 → AuxNs423 → cardDef_4

def auxDef_6903 : Prop := AuxNs40 → cardDef_3 → auxDef_1842 → subgroupDef_40

def auxDef_11993 : Prop := finsetDef_7 → cardDef_3 → auxDef_1842 → AuxNs423 → auxDef_13338 → cardDef_4 → subgroupDef_40 → auxDef_9024

structure AuxNs5867 : Prop where
  aux_sym_7177 : auxDef_12032
  aux_sym_10428 : auxDef_2531
  aux_sym_5958 : auxDef_12431
  aux_sym_9046 : auxDef_8838
  aux_sym_9114 : auxDef_13901
  least : auxDef_8997
  chain : auxDef_4602
  aux_sym_5806 : auxDef_11841
  aux_sym_2182 : auxDef_5441
  aux_sym_6439 : auxDef_1077
  aux_sym_10553 : auxDef_5944
  fix : auxDef_11967
  aux_sym_1690 : auxDef_9617
  aux_sym_2881 : auxDef_5783
  twist : auxDef_2981
  aux_sym_6764 : auxDef_310
  aux_sym_4481 : auxDef_6903
  aux_sym_10717 : auxDef_11993

structure AuxStruct327 : Prop where
  aux_sym_7360 : cardDef_3
  carry : auxDef_1842
  lift : auxDef_6052
  aux_sym_6439 : AuxNs704
  flat : auxDef_7602
  fix : aux_sym_34
  twist : AuxNs3
  group : auxDef_9024

theorem aux_lem_30190 (o : Order.AuxNs5867) (h : AuxNs5867) : AuxStruct327 := by
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have aux_sym_10608 := o.aux_sym_10608 normalForm branch (o.aux_sym_9499 normalForm branch)
  have aux_sym_4112 := o.aux_sym_4112 normalForm branch
  have aux_sym_1356 := o.aux_sym_1356
  have aux_sym_4349 := o.aux_sym_4349
  have aux_sym_9706 := o.aux_sym_9706 o.aux_sym_10351
  have aux_sym_7177 : cardDef_3 := h.aux_sym_7177 normalForm
  have aux_sym_10428 : auxDef_1842 := h.aux_sym_10428 aux_sym_7177
  have aux_sym_5958 : AuxNs1540 := h.aux_sym_5958 normalForm branch aux_sym_4112 aux_sym_7177
  have aux_sym_9046 : auxDef_5619 := h.aux_sym_9046 normalForm branch aux_sym_1356 aux_sym_7177 aux_sym_5958
  have aux_sym_9114 : auxDef_6052 := h.aux_sym_9114 aux_sym_1356 aux_sym_4349 aux_sym_7177 aux_sym_10428 aux_sym_9046
  have least : AuxNs3908 := h.least normalForm branch aux_sym_7177
  have chain : AuxNs423 := h.chain normalForm branch aux_sym_10608 aux_sym_7177 least
  have aux_sym_5806 : auxDef_1006 := h.aux_sym_5806 aux_sym_10608 aux_sym_7177 chain
  have aux_sym_2182 : finsetCardSumDef_19 := h.aux_sym_2182 normalForm branch aux_sym_7177 least
  have aux_sym_6439 : AuxNs704 := h.aux_sym_6439 normalForm branch aux_sym_7177 chain aux_sym_2182
  have aux_sym_10553 : auxDef_7602 := h.aux_sym_10553 aux_sym_7177 aux_sym_10428 chain
  have fix : aux_sym_34 := h.fix normalForm branch aux_sym_7177 chain aux_sym_2182
  have aux_sym_1690 : auxDef_13338 := h.aux_sym_1690 aux_sym_7177 chain
  have aux_sym_2881 : cardDef_138 := h.aux_sym_2881 normalForm branch aux_sym_10608 aux_sym_7177 chain
  have twist : AuxNs3 := h.twist aux_sym_10608 aux_sym_7177 aux_sym_5806 aux_sym_1690 aux_sym_2881
  have aux_sym_6764 : cardDef_4 := h.aux_sym_6764 aux_sym_9706 aux_sym_10608 aux_sym_7177 aux_sym_10428 chain
  have aux_sym_4481 : subgroupDef_40 := h.aux_sym_4481 normalForm aux_sym_7177 aux_sym_10428
  have aux_sym_10717 : auxDef_9024 := h.aux_sym_10717 aux_sym_10608 aux_sym_7177 aux_sym_10428 chain aux_sym_1690 aux_sym_6764 aux_sym_4481
  exact ⟨aux_sym_7177, aux_sym_10428, aux_sym_9114, aux_sym_6439, aux_sym_10553, fix, twist, aux_sym_10717⟩

end aux_sym_5167.aux_sym_7962.AuxNs102
