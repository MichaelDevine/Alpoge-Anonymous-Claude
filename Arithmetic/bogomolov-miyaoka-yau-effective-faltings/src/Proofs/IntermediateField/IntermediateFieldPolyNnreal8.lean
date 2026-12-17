import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_32916 : auxDef_4028 := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.aux_lem_595
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.aux_decl_114.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
