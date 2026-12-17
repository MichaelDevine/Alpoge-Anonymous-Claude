module
public import Proofs.Topology.ComplexFilter2
public import Proofs.Matrix.MatrixComplexFilterEqZero
public import Proofs.Topology.ComplexFilterCardEq
public import Proofs.Matrix.MatrixComplexFilterIff
public import Proofs.Matrix.MatrixComplexFilterEq3
public import Proofs.Matrix.MatrixComplexDeriv19

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem aux_lem_5675 : cardDef_88 := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (aux_lem_7194.2 UpperHalfPlane.ρ τ).1 (aux_eq_zero_lem_29.trans h₀.symm)
    subst hg
    rw [card_eq_lem_63, card_eq_lem_207]
  · obtain ⟨g, hg⟩ := (aux_lem_7194.2 UpperHalfPlane.I τ).1 (aux_eq_lem_5386.trans h₁.symm)
    subst hg
    rw [card_eq_lem_63, card_eq_lem_12]
  · exact card_eq_lem_143 h₀ h₁

end AuxNs3019
