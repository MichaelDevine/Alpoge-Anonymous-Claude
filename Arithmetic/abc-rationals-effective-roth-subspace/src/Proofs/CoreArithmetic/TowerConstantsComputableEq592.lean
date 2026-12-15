import Proofs.CoreArithmetic.TowerConstantsTowerConst
import Proofs.CoreArithmetic.TowerConstantsCoreArithmetic2152
import Proofs.CombinatoricsGraph.WittSubspaceNs86MvpolyPolySupp

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem computable_eq_lem_592 : Computable₂ fiveExponentialsConstant :=
  ((abs_le_lem_1678 5).comp (Primrec.nat_mul.comp
    (WittSubspaceNs38.linear_recurrence_eq_lem_46.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (WittSubspaceNs38.linear_recurrence_eq_lem_46.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (WittSubspaceNs38.linear_recurrence_eq_lem_46.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem core_arithmetic_prop_lem_2908 (convexMeasureDef_208 : PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158) :
    CountingFieldsBounds.AllCountsWith towerConst :=
  core_arithmetic_prop_lem_512 WittSubspaceNs86.mvpoly_poly_det_le_lem convexMeasureDef_208

theorem core_arithmetic_eq_lem_13830 (convexMeasureDef_208 : PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158) : CountsFiveExponentials :=
  core_arithmetic_prop_lem_464 (core_arithmetic_eq_lem_13762 WittSubspaceNs86.mvpoly_poly_det_le_lem) core_arithmetic_prop_lem_2590 convexMeasureDef_208

end ExplicitBounds.CountingFieldsBounds.TowerConstants
