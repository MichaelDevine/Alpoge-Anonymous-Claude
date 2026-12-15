import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix

namespace CoreArithmeticNs1650.SchemesCurvesNs450

open ArtinGaloisNs790 SchemesCurvesNs36 Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits SchemesCurvesNs456 SchemesCurvesNs92 TensorProduct SchemesCurvesNs536
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem schemes_curves_mem_lem_188 (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) : ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact abs_exists_of_matrix_lem_2 P

end CoreArithmeticNs1650.SchemesCurvesNs450
