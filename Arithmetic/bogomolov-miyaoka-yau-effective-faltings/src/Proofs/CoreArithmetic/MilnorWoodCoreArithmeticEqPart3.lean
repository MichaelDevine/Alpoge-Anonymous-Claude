import Proofs.CoreArithmetic.GenusCoreArithmetic22
import Proofs.PolynomialRings.GenusWittSubspace180
import Proofs.CoreArithmetic.MilnorWoodNestedBound
import Proofs.CoreArithmetic.ConeCoreArithmeticEqPart2
import Proofs.CoreArithmetic.EffectiveFormComputableEq994

namespace Arithmetic2.MilnorWood
open V.EffectiveForm

theorem core_arithmetic_eq_lem_15736 (n : ℕ) : nestedBound (n + 1) = jump (nestedBound n) := Function.iterate_succ_apply' _ _ _

theorem core_arithmetic_eq_lem_2894 : PointHeightDiagonal := by
  rw [PointHeightDiagonal, core_arithmetic_eq_lem_15736 21, core_arithmetic_eq_lem_15736 20]
  exact ⟨linear_recurrence_eq_lem_118 _ (linear_recurrence_eq_lem_118 _ Cone.computable_eq_lem_190), fun _ _ pos le =>
    Genus.polynomial_rings_prop_lem_42 MatrixLinearNs110.artin_galois_eq_lem_5076 Genus.CoreArithmeticNs46.mvpolyPolyDef_1390 Genus.core_arithmetic_prop_lem_22.1 Genus.forms
      Genus.core_arithmetic_prop_lem_22.2.1 Cone.computable_eq_lem_412 (Cone.core_arithmetic_eq_lem_23162 _ fun _ => le_rfl) pos le⟩

theorem wittSubspaceDef_406 : IsWittSubspaceExistsPred38 := Genus.polynomial_rings_prop_lem_126 MatrixLinearNs110.artin_galois_eq_lem_5076 core_arithmetic_eq_lem_2894.2

end Arithmetic2.MilnorWood
