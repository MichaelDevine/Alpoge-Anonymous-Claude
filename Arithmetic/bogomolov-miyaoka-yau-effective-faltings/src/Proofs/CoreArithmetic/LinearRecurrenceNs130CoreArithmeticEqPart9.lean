import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearEqPart2
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearSubmodule
import Proofs.CombinatoricsGraph.LinearRecurrenceNs130MvpolyPolyCoeff
import Proofs.CoreArithmetic.LinearRecurrenceNs130ArtinGaloisExists

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_16558 : IsArtinGaloisEqPred1666 := by
  refine fun hL => ⟨fun g C hC => matrix_linear_eq_lem_1746 hL hC, fun A γ h => ⟨fun j hj => h.mvpoly_poly_coeff_eq_zero_lem_16 hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.combinatorics_graph_exists_lem_36
  · intro A' hle δ hδ
    refine ⟨h.matrix_linear_prop_of_submodule_lem_74 hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.matrix_linear_prop_of_submodule_lem_74 hle hδ).combinatorics_graph_exists_lem_18 y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := schemes_curves_exists_lem_232 A
    obtain ⟨γ', hγ⟩ := hB.abs_exists_lem_432 h
    exact ⟨B, γ', hB, hB.le, hγ, hB.core_arithmetic_eq_lem_4, hB.core_arithmetic_iff_lem_2⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
