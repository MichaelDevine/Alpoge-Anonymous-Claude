import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem combinatorics_graph_iff_lem_62 : IsMatrixLinearEqPred1092 := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two IsCombinatoricsGraphLePred60 out
  have nd : ∀ β, β ∈ S'.convexMeasureDef_14 ↔ e.up β ∈ S.convexMeasureDef_14 := fun β => by
    rw [S'.inj_iff_lem_34, ← e.up.injective.ne_iff, IsCombinatoricsGraphLePred60, MatrixLinearNs2202.next]
    split_ifs with h
    · have : e.up β ∈ S.convexMeasureDef_14 := S.inj_iff_lem_34.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.inj_iff_lem_34.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.genus]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.combinatorics_graph_eq_lem_462 γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end Arithmetic2.Parshin.Loc
