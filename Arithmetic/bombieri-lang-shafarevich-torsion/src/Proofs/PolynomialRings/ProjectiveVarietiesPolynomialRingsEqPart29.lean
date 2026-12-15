import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.SchemesCurvesNs592AbsLe2164
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties
theorem polynomial_rings_eq_lem_7146 : IsDerivSumIffPred → WittSubspaceNs266 := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := SchemesCurvesNs592.abs_le_lem_2164 (I := gen G) (S := IsAbsExistsPred10 (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := SchemesCurvesNs592.sum_eq_lem_32 (S := IsAbsExistsPred10 (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end ProjectiveVarieties
