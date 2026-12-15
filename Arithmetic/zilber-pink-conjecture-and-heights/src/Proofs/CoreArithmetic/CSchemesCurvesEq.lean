import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.ComplexAnalytic.UComplexAnalyticExists

set_option autoImplicit false
namespace PureShimuraBounds.C
open PureShimura PureShimura.MatrixLinearNs2048
theorem schemes_curves_eq_lem_2204 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (lv : F.CanonicalHeights) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (core_arithmetic_eq_lem_13698 : IsSubmoduleMemPred20) : IsTendstoEventuallyPred2 :=
  fun D _ _ _ _ _ _ _ _ _ _ _ _ _ is ⟨f, _, _, e0, e1, le⟩ => U.complex_analytic_prop_of_submodule_val_lem ch artinGaloisDef_260 lv idealSubmoduleDef (core_arithmetic_eq_lem_13698 D) is f e0 e1 le
end PureShimuraBounds.C
