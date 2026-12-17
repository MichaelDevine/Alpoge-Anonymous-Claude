import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_4214 : auxDef_7886 := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two aux_sym_8270 out
  have nd : ∀ β, β ∈ S'.aux_decl_114 ↔ e.up β ∈ S.aux_decl_114 := fun β => by
    rw [S'.aux_iff_lem_1779, ← e.up.injective.ne_iff, aux_sym_8270, AuxNs5357.next]
    split_ifs with h
    · have : e.up β ∈ S.aux_decl_114 := S.aux_iff_lem_1779.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.aux_iff_lem_1779.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.aux_sym_2928]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.aux_sym_1139 γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end aux_sym_5167.AuxNs6225.Loc
