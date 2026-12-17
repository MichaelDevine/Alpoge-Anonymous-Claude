import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.NumberField.NumberFieldPlaceDerivation2
import Proofs.Metric.DistDefs

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037

structure AuxStruct137 : Prop where
  aux_sym_7066 : auxDef_8382
  bounded : AuxNs3435
  parameters : ∀ a, AuxNs5243 a (aux_sym_6031 a)^[81]
  aux_sym_7738 : aux_sym_6479.aux_sym_340.AuxNs5228
  aux_sym_6674 : One.AuxNs4575
  minpoly : AuxNs1934.aux_sym_340.numberFieldFinrankCoeffDef
  aux_sym_5267 : AuxNs296.numberFieldSumDef_6
  quot : AuxNs3273 numberFieldSumDef_3
  tangent : AuxNs3273 mvpolyCardDef_13
  root : AuxNs3273 AuxNs5666.AuxNs1919

structure AuxStruct120 : Prop where
  aux_sym_7738 : AuxNs416.AuxNs1230
  dual : AuxNs416.auxDef_13547
  aux_sym_5544 : AuxNs6604 → numberFieldDerivationDef_6

structure AuxStruct204 : Prop where
  complement : auxDef_218
  aux_sym_5680 : AuxNs3447
  aux_sym_7503 : AuxNs5201
  aux_sym_10969 : AuxNs4631
  aux_sym_585 : AuxNs1471
  aux_sym_10147 : AuxNs1636
  aux_sym_9808 : AuxNs5309
  aux_sym_5350 : auxDef_1365
  aux_sym_5545 : AuxNs3033
  aux_sym_11032 : AuxNs1226
  aux_sym_7576 : AuxNs4439
  aux_sym_6225 : AuxNs6026
  aux_sym_4715 : AuxNs6779
  AuxNs2192 : AuxNs2438
  aux_sym_7226 : AuxNs550

structure AuxStruct104 : Prop where
  aux_sym_7088 : AuxNs6570
  aux_sym_8882 : auxDef_12285
  aux_sym_9085 : auxDef_3752
  aux_sym_8138 : AuxNs4140
  aux_sym_3279 : AuxNs1730
  aux_sym_4431 : AuxNs2109
  aux_sym_10404 : AuxNs745
  aux_sym_1887 : AuxNs3594
  aux_sym_4338 : AuxNs2760
  aux_sym_6843 : AuxNs6604
  aux_sym_5323 : AuxNs4190
  aux_sym_8457 : AuxNs2958
  aux_sym_7936 : AuxNs5665

theorem aux_lem_4434 (t : AuxNs210) (k : AuxStruct137) (s : AuxStruct204) : auxDef_2698 :=
  s.aux_sym_4715
    (s.aux_sym_11032 k.minpoly t.reg t.extension t.mult t.adjoin
      (s.aux_sym_5545 k.bounded t.reg t.mult s.aux_sym_10969
        (s.aux_sym_585 k.aux_sym_7066 k.bounded k.parameters t.extension t.above)
        (s.aux_sym_5350 t.reg t.extension t.mult s.aux_sym_7503 s.aux_sym_10969 t.lift t.basis
          (s.aux_sym_10147 k.aux_sym_7738 k.aux_sym_6674 t.ball))
        (s.aux_sym_9808 t.reg t.linear t.dependent)
        s.complement
        (s.aux_sym_5680 k.aux_sym_7738)))
    (s.aux_sym_7576 k.aux_sym_7066 k.bounded k.aux_sym_5267 k.quot k.tangent k.root) (s.aux_sym_6225 t.mult)

theorem aux_lem_12362 (t : AuxNs210) (k : AuxStruct137) (s : AuxStruct204) : auxDef_12403 :=
  ⟨s.AuxNs2192 t.reg t.extension t.above t.dependent (aux_lem_4434 t k s), s.aux_sym_7226 k.bounded (aux_lem_4434 t k s)⟩

theorem aux_lem_14246 (t : AuxNs210) (k : AuxStruct137) (k' : AuxStruct120) (s : AuxStruct104) (h : auxDef_2698) :
    auxDef_2893 ∧ auxDef_10577 :=
  have transfer := s.aux_sym_3279 k'.aux_sym_7738 t.reg t.aux_sym_4716
  have aux_sym_7565 := s.aux_sym_4431 k'.aux_sym_7738 t.reg transfer
  have aux_sym_5544 := k'.aux_sym_5544 s.aux_sym_6843
  s.aux_sym_7936
    (s.aux_sym_5323 k'.aux_sym_7738 k'.dual t.reg s.aux_sym_4338 aux_sym_5544 (s.aux_sym_8882 t.reg t.dependent) s.aux_sym_9085
      (s.aux_sym_8138 t.reg t.linear) aux_sym_7565 (s.aux_sym_10404 k'.aux_sym_7738 t.reg t.linear transfer)
      (s.aux_sym_1887 k'.aux_sym_7738 k.aux_sym_7066 k.bounded k.root t.reg t.dependent transfer)
      (s.aux_sym_7088 k'.aux_sym_7738 t.reg t.linear t.dependent))
    h (s.aux_sym_8457 k'.aux_sym_7738 k'.dual s.aux_sym_4338 aux_sym_5544 aux_sym_7565)

end aux_sym_5167.V.AuxNs1303
