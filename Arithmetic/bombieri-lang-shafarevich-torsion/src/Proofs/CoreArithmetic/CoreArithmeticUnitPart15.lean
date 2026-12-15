import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm
import Proofs.SchemesCurves.SchemesCurvesNs254ProdEq2

set_option autoImplicit false

theorem TorsionPoints.P.up : TorsionPoints.TensorLiouvilleNs96 := fun _ _ A _ => TorsionPoints.P.SchemesCurvesNs254.up _ (by simp [AbelianSetting.specMap]) A.toGrp
