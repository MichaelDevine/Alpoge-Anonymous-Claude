import Proofs.NumberField.NumberFieldMatrixFinrank29

namespace AuxNs4304.AuxNs98

structure AuxNs5072 : Prop where
  aux_sym_4753 : AuxNs3075
  aux_sym_1309 : AuxNs3075 → AuxNs648
  aux_sym_10546 : AuxNs3075 → AuxNs3325
  aux_sym_8330 : AuxNs3075 → AuxNs648 → AuxNs3325 → AuxNs5962
  aux_sym_6098 : AuxNs6624
  aux_sym_4916 : AuxNs1969
  compare : AuxNs3075 → AuxNs303
  aux_sym_981 : AuxNs3325 → AuxNs1969 → AuxNs303 → AuxNs2969
  aux_sym_555 : AuxNs648 → AuxNs3325 → AuxNs6624 → AuxNs2969 → AuxNs4722
  aux_sym_10490 : AuxNs3902
  aux_sym_1387 : AuxNs648 → AuxNs3325 → AuxNs5962 → AuxNs4224
  aux_sym_10053 : AuxNs5894
  aux_sym_4006 : AuxNs798
  aux_sym_10869 : AuxNs3325 → AuxNs6624 → AuxNs2969 → AuxNs1604
  aux_sym_1676 : AuxNs1426
  aux_sym_9173 : AuxNs6683
  aux_sym_7441 : AuxNs3325 → AuxNs6624 → AuxNs2969 → AuxNs798 → AuxNs1604 → AuxNs1426 → AuxNs6683 →
    AuxNs962
  aux_sym_4905 : AuxNs2969 → AuxNs4722 → AuxNs4224 → AuxNs5894 → AuxNs962 → auxDef_13673
  aux_sym_3084 : AuxNs4974
  aux_sym_10485 : AuxNs4974 → AuxNs96
  inside : AuxNs4974 → AuxNs2684
  aux_sym_4888 : AuxNs6016
  aux_sym_4623 : AuxNs6242
  aux_sym_5679 : AuxNs3075 → AuxNs648 → AuxNs3325 → AuxNs1616
  aux_sym_8918 : AuxNs1616 → AuxNs792
  aux_sym_10337 : AuxNs1616 → AuxNs6780
  aux_sym_7041 : AuxNs1231
  aux_sym_5557 : AuxNs5974
  aux_sym_4854 : AuxNs6857
  aux_sym_9052 : AuxNs560
  aux_sym_4681 : AuxNs3325 → AuxNs6624 → AuxNs1969 → AuxNs303 → AuxNs2969 → AuxNs6016 → AuxNs6242 → AuxNs1616 →
    AuxNs792 → AuxNs560 → AuxNs4536.AuxNs1812
  named : AuxNs4536.AuxNs1812 → AuxNs1969 → AuxNs2969 → AuxNs4722 → AuxNs3902 → AuxNs6683 → auxDef_13673 →
    AuxNs96 → AuxNs2684 → AuxNs6016 → AuxNs6242 → AuxNs1616 → AuxNs792 → AuxNs6780 → AuxNs1231 → AuxNs5974 →
    AuxNs6857 → AuxNs3439
  sizes : AuxNs6858
  monotone : auxDef_185

theorem AuxNs5072.aux_lem_19243 (h : AuxNs5072) : auxDef_255 :=
  have ex := h.aux_sym_1309 h.aux_sym_4753
  have un := h.aux_sym_10546 h.aux_sym_4753
  have co := h.compare h.aux_sym_4753
  have aux_sym_5652 := h.aux_sym_981 un h.aux_sym_4916 co
  have pa := h.aux_sym_555 ex un h.aux_sym_6098 aux_sym_5652
  have aux_sym_3644 := h.aux_sym_5679 h.aux_sym_4753 ex un
  have wo := h.aux_sym_4681 un h.aux_sym_6098 h.aux_sym_4916 co aux_sym_5652 h.aux_sym_4888 h.aux_sym_4623 aux_sym_3644 (h.aux_sym_8918 aux_sym_3644) h.aux_sym_9052
  ⟨wo, h.named wo h.aux_sym_4916 aux_sym_5652 pa h.aux_sym_10490 h.aux_sym_9173
    (h.aux_sym_4905 aux_sym_5652 pa (h.aux_sym_1387 ex un (h.aux_sym_8330 h.aux_sym_4753 ex un)) h.aux_sym_10053
      (h.aux_sym_7441 un h.aux_sym_6098 aux_sym_5652 h.aux_sym_4006 (h.aux_sym_10869 un h.aux_sym_6098 aux_sym_5652) h.aux_sym_1676 h.aux_sym_9173))
    (h.aux_sym_10485 h.aux_sym_3084) (h.inside h.aux_sym_3084) h.aux_sym_4888 h.aux_sym_4623 aux_sym_3644 (h.aux_sym_8918 aux_sym_3644) (h.aux_sym_10337 aux_sym_3644)
    h.aux_sym_7041 h.aux_sym_5557 h.aux_sym_4854, h.sizes, h.monotone⟩

end AuxNs4304.AuxNs98
