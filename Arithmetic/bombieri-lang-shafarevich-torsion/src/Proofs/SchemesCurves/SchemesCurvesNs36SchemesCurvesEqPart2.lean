import Proofs.SchemesCurves.SchemesCurvesNs536ComplexAnalyticNs154
import Proofs.SchemesCurves.SchemesCurvesNs36ComplexAnalyticNs64

namespace SchemesCurvesNs36

open ArtinGaloisNs790 Filter Topology CategoryTheory AlgebraicGeometry Limits SchemesCurvesNs456 SchemesCurvesNs92 Matrix TensorProduct SchemesCurvesNs536
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem schemes_curves_eq_lem_2772 : IsSchemesCurvesEqPred340 := fun _ X => by
  obtain ⟨C⟩ := schemes_curves_eq_lem_954 X
  exact ⟨⟨C.U, C.s, fun σ => (C.submodule_eq_lem_354 σ).imp fun _ h => h.1⟩⟩

theorem schemes_curves_eq_lem_1756 : IsSubmoduleEqPred36 := fun _ _ _ _ _ _ h => (SchemesCurvesNs536.ideal_exists_of_prime_lem h).1

end SchemesCurvesNs36
