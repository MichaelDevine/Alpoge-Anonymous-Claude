module
public import Proofs.MatrixLinear.CoreArithmeticNs3744SuppCoeff
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3744MatrixLinearNs62
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.CoreArithmeticNs3744
noncomputable section

theorem abs_le_lem_2096 : AbelianHeightsNs304.ArtinGaloisHomogenizeNs := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := core_arithmetic_eq_lem_18926
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := core_arithmetic_prop_lem_1950
  obtain ⟨h_mem_hyp_3164, hO, -, matrix_eq_zero_lem_168, -⟩ := core_arithmetic_eq_lem_20694
  have : FiniteDimensional ℚ (MatrixZmodStruct8 p) := matrix_linear_finite_lem_14 hW hE hG hS matrix_eq_zero_lem_168 h_mem_hyp_3164 ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := MvpolyPolyCoeffStruct68 (p := p) core_arithmetic_eq_lem_25800 core_arithmetic_eq_lem_1780
    (matrix_linear_exists_of_matrix_zmod_lem_10 core_arithmetic_eq_lem_25800 hW hE hG hS matrix_eq_zero_lem_168 hR h_mem_hyp_3164 hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := CoreArithmeticStruct82 h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := MatrixLinearNs62 p); positivity, hM,
    fun U hU => combinatorics_graph_prop_of_finrank_zmod_lem h1 h2 h4 hd h hU.1⟩

end
end AbelianHeightsNs304.CoreArithmeticNs3744
