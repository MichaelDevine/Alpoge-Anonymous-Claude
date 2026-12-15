import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyInf
import Proofs.CoreArithmetic.AbcStatementTower

namespace Arithmetic2.PointBounds
open AbcStatement (tower)
open AllDegreesForm.WittSubspaceNs612.ExplicitInequalities

def IsCoreArithmeticEqPred370 : Prop := (MatrixLinearNs1126 fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) ∧
  (WittSubspaceNs218 fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)) ∧ IsFinPlaceLogHeightFinrankExistsPred fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)

end Arithmetic2.PointBounds
