import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs2092.K

open Complex ComplexConjugate
open AuxNs1944

theorem eq_of_ring_hom_complex_lem_95 (e : aux_sym_4014 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra aux_sym_4014 ℂ := e.toAlgebra
  have : IsScalarTower ℚ aux_sym_4014 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral aux_sym_4014 x := (h.tower_top aux_sym_4014).isIntegral
  exact minpoly.mem_range_of_degree_eq_one aux_sym_4014 x
    (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_4014 (minpoly.irreducible h1))

end AuxNs2092.K
