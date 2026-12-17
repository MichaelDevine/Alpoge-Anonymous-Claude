module
public import Proofs.Matrix.MatrixDetFinrank8
public import Proofs.Matrix.MatrixDetFinrank9
public import Proofs.General.AuxLemmas1051

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AuxNs3512.aux_sym_10280
noncomputable section

theorem aux_lem_27918 : AuxNs3512.AuxNs6365 := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := complex_eq_lem_551
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := aux_lem_16417
  obtain ⟨h_step_40867, hO, -, aux_sym_5952, -⟩ := aux_lem_26786
  have : FiniteDimensional ℚ (matrixZmodDef_30 p) := of_complex_lem_531 hW hE hG hS aux_sym_5952 h_step_40867 ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := aux_lem_32523 (p := p) aux_lem_33497 aux_lem_2456
    (exists_of_matrix_linear_map_lem_2 aux_lem_33497 hW hE hG hS aux_sym_5952 hR h_step_40867 hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := aux_lem_6477 h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := AuxNs199 p); positivity, hM,
    fun U hU => card_sum_of_det_lem h1 h2 h4 hd h hU.1⟩

end
end AuxNs3512.aux_sym_10280
