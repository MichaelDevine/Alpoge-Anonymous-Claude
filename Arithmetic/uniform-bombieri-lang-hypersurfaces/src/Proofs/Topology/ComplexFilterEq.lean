module
public import Proofs.LinearMap.LinearMapComplexFilterEq
public import Proofs.Weierstrass.WeierstrassComplexNhdsNe
public import Proofs.Topology.ComplexFilterNeZero
public import Proofs.Matrix.MatrixComplexFilterEq2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem aux_eq_lem_16227 {τ₁ τ₂ : ℍ} (h : aux_sym_10519 τ₁ = aux_sym_10519 τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := complex_ne_zero_lem_32 h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine eq_of_complex_lem_889 hν (aux_eq_lem_399 ?_ ?_)
  · rw [complex_eq_lem_87, complex_eq_lem_87, h₄]
    field_simp
  · rw [complex_eq_lem_267, complex_eq_lem_267, h₆]
    field_simp

end AuxNs3019
