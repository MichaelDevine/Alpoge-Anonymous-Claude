import Proofs.SchemesCurves.AbelianSettingClosedIffMvpoly
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesSubset

namespace AbelianSetting

theorem core_arithmetic_eq_lem_16682 : SchemesCurvesNs708 := fun _ _ _ c =>
  ⟨fun q m hq => SchemesCurvesNs708.closed_iff_of_mvpoly_poly_lem c q m hq, fun _ _ hY IsConvexMeasureExistsPred82 h => SchemesCurvesNs708.schemes_curves_subset_of_closed_lem hY IsConvexMeasureExistsPred82 h⟩

end AbelianSetting
