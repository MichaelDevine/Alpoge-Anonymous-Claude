import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace CoreArithmeticNs1168.K

open Complex ComplexConjugate
open ArtinGaloisNs790

theorem core_arithmetic_exists_lem_1240 (e : AlgebraicNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral AlgebraicNumbers x := (h.tower_top AlgebraicNumbers).isIntegral
  exact minpoly.mem_range_of_degree_eq_one AlgebraicNumbers x
    (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible h1))

end CoreArithmeticNs1168.K
