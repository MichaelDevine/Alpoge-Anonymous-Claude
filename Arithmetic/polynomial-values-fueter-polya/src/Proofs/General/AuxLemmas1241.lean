module
public import Proofs.General.Sum
public import Proofs.General.AuxLemmas1211
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe60
public import Proofs.MvPolynomial.MvpolyMatrixDet107
public import Proofs.NumberField.NumberFieldPlaceMvpoly111
public import Proofs.General.AuxLemmas1225

@[expose] public section

namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.AuxNs105.AuxNs2938.Field

theorem aux_lem_11921 (gate : auxDef_499) : auxDef_8026 := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.aux_sym_1727
  have h₀ : aux_sym_8606 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G))) := g₁.aux_sym_1727.aux_sym_1727
  have la : AuxNs5983 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G)))^[99 ^ 0] AuxNs32.AuxNs263 := fun _ h => aux_lem_22941 _ _ ⟨g₀, h⟩
  have aux_sym_9945 : AuxNs5983 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G)))^[99 ^ 0] numberFieldMvpolyFinrankDef_95 := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.aux_lem_28837 0 fun _ h => AuxNs32.aux_lem_13757 _ _ h
  have aux_sym_5026 := g₁.aux_lem_2203 fun _ h => AuxNs32.aux_lem_28764 _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.aux_sym_1727
  have aux_sym_5026 := aux_sym_5026.next g₁.aux_sym_1727
  have cr := h₀.aux_lem_28837 0 fun _ h => AuxNs32.aux_lem_12199 _ _ h (am.at h₀ 0) (aux_sym_5026.at h₀ 0)
  have he := h₀.aux_lem_28837 0 fun _ h => aux_lem_5177 _ _ h
  have ta := h₀.aux_lem_28837 0 fun _ h => aux_lem_30135 _ _ h
  have aux_sym_6979 := h₀.aux_lem_28837 0 fun _ h => aux_lem_5934 _ _ h (la.at h₀ 0)
  have aux_sym_2058 := h₀.aux_lem_28837 1 fun _ h => aux_lem_5308 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.aux_lem_28837 0 fun _ h => aux_lem_8913 _ _ h (la.at h₀ 0)
  have ge := h₀.aux_lem_28837 0 fun _ h => aux_lem_23329 _ _ h (la.at h₀ 0)
  have ex := h₀.aux_lem_28837 0 fun _ h => aux_lem_7920 _ _ h (la.at h₀ 0)
  have aux_sym_1403 := h₀.aux_lem_28837 1 fun _ h =>
    aux_lem_10259 AuxNs6735.aux_lem_29021 AuxNs6735.aux_lem_24506 AuxNs6735.aux_lem_5423
      (aux_lem_10997 AuxNs6735.aux_lem_13244) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.aux_lem_28837 2 fun _ h => aux_lem_11801 _ _ h (la.at h₀ 2) (aux_sym_1403.at h₀ 2) (aux_sym_9945.at h₀ 2)
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => aux_lem_31731 _ _ h (la.at h₀ 0)
  have co := h₀.aux_lem_28837 1 fun _ h =>
    aux_lem_5314 (aux_lem_4586 AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_4631)
      (AuxNs5957.aux_lem_4724 (AuxNs5957.aux_lem_10528 AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_18846
        AuxNs5957.aux_sym_5419 AuxNs5957.aux_lem_28544))
      AuxNs5957.aux_lem_31171 AuxNs5957.aux_lem_4631 _ _ h (la.at h₀ 1) (de.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have aux_sym_10091 := h₀.aux_lem_28837 0 fun _ h => aux_lem_18079 _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (aux_sym_8154.next h₀) _ hG.2, (aux_sym_6979.next h₀) _ hG.2, (aux_sym_2058.next h₀) _ hG.2, (aux_sym_10091.next h₀) _ hG.2⟩

end aux_sym_5167.V.AuxNs1934
