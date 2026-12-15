import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.CoreArithmetic.PlaquetteModelsFourPlaquetteInapproximable
import Proofs.CoreArithmetic.CoreArithmeticUnitPart21

namespace Arithmetic2.G
open PlacedTensorLiouville

theorem core_arithmetic_eq_lem_4178 : IsConvexMeasureExistsPred10 :=
  let ⟨c⟩ := PlaquetteModels.four_plaquette_inapproximable.core_arithmetic_eq_lem_14512
  LiouvilleMeasureExtraction.convexMeasureDef_26 c

end Arithmetic2.G
