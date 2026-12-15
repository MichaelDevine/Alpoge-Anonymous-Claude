import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

theorem core_arithmetic_eq_lem_18478 : IsCoreArithmeticEqPred978 := by
  intro matrix_linear_exists_lem_288 artin_galois_le_lem_3434 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := matrix_linear_exists_lem_288 K.S P (coreArithmeticDef_1100 K dep z) E hP (((artin_galois_le_lem_3434 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit ((K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) (G.wt dep s t) P E).step b
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, ihx, ihy]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
