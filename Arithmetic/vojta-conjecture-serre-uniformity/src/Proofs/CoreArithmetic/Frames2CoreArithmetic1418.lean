import Proofs.CoreArithmetic.Frames2WittSubspaceWitt

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_1418 (digits : IsWittTeichmullerPrimeExistsPred2) (artin_galois_eq_lem_4804 : WittSubspaceFramesNs) (leaf : WittSubspaceNs866)
    (matrixDef_414 : WittSubspaceWittNs2) (reduce : CoreArithmeticNs260) : IsWittSubspaceEqPred32 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixDef_414 lim digits artin_galois_eq_lem_4804 leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
