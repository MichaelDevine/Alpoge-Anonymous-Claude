import Proofs.SchemesCurves.SchemeSettingSchemePred24
import Proofs.SchemesCurves.SchemesCurvesNs342SumNeZero
import Proofs.SchemesCurves.SchemesCurvesNs342SchemesCurvesScheme
import Proofs.SchemesCurves.SchemesCurvesNs342SchemesCurvesIdeal

namespace Arithmetic2.Parshin.SchemeSetting

open SchemesCurvesNs342 in
theorem SchemesCurvesNs342 (k : ArtinGaloisNs206) (hN : NodeIdentities) (h_step_hyp_23996 : IdealSchemeStruct48) : FibreIdentities := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, wittSubspaceDef_18 f h4, artin_galois_iff_of_mvpoly_poly_lem_72 k h1 h4⟩⟩

end Arithmetic2.Parshin.SchemeSetting
