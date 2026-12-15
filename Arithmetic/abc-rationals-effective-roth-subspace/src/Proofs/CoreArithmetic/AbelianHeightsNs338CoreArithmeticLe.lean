import Proofs.CoreArithmetic.AbelianHeightsNs338CoreArithmeticEqPart2
import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart6
import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart5
import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmetic638
import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmeticEqPart2
import Proofs.CoreArithmetic.Chain2CoreArithmetic2136Part2
import Proofs.CoreArithmetic.CoreArithmeticNs138CoeffAbsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1128CoreArithmetic224Part2
import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22Part3
import Proofs.AbelianHeights.WittSubspaceNs86AbelianHeightsEq
import Proofs.ArtinGalois.ArtinGaloisNs3096PolynomialRingsEq
import Proofs.PolynomialRings.ArtinGaloisNs3096MatrixLinearNs2056Part2
import Proofs.CoreArithmetic.PolynomialRingsNs14CoreArithmeticEqPart3

namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 Arithmetic2.V PolynomialRingsNs1930.WittSubspaceNs138 Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.PolynomialRingsNs246

theorem core_arithmetic_le_lem_5552 (a : ℕ) : CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a) :=
  core_arithmetic_prop_lem_638 core_arithmetic_eq_lem_16344 abs_eq_lem_794 core_arithmetic_eq_lem_7722 card_le_lem_460
      witt_subspace_eq_lem_1644
    polynomial_rings_eq_lem_478 witt_subspace_eq_lem_320 nat_deg_eq_lem_114 core_arithmetic_eq_lem_8290
        witt_subspace_eq_lem_3482
    witt_subspace_eq_lem_2948 abs_le_lem_992 witt_subspace_exists_lem_26 EffectiveAbcEngine.core_arithmetic_eq_lem_20718
        MatrixLinearNs2016.core_arithmetic_eq_lem_16612
    (WittSubspaceWeightsNs12.wittSubspaceDef_112 witt_mvpoly_poly_lt_lem_2) PolynomialRingsNs1992.elim
        WittSubspaceNs86.abelian_heights_eq_lem_2852 a

theorem core_arithmetic_eq_lem_6220 {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : TotDegSumStruct a (artinGaloisDef_40 a i) :=
  core_arithmetic_prop_lem_3288 (core_arithmetic_eq_lem_6200 PolynomialRingsNs52.core_arithmetic_eq_lem_6396) WittSubspaceNs626.witt_subspace_eq_lem_476
      WittSubspaceNs86.mvpoly_poly_det_le_lem core_arithmetic_eq_lem_16344 core_arithmetic_eq_lem_2700
      core_arithmetic_eq_lem_23128
    core_arithmetic_eq_lem_1178 (fun a => core_arithmetic_eq_lem_18778 (CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344) a
      MatrixLinearNs1236.PolynomialRingsNs14.core_arithmetic_eq_lem_5062 ExplicitBounds.ArtinGaloisNs3096.polynomial_rings_eq_lem_6494
          ExplicitBounds.ArtinGaloisNs3096.polynomial_rings_eq_lem_5468) core_arithmetic_le_lem_5552 hi a

theorem core_arithmetic_eq_lem_22456 : SumStruct158 := Chain2.core_arithmetic_prop_lem_2136.convexMeasureDef_208 core_arithmetic_eq_lem_16344 polynomial_rings_le_lem_926
    (core_arithmetic_eq_lem_6220 le_rfl)

theorem core_arithmetic_eq_lem_20108 : (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (core_arithmetic_eq_lem_19206 d n)) ∧
    AbcStatement.IsMvpolyPolyEqPred12 :=
  Chain2.core_arithmetic_prop_lem_3712 core_arithmetic_eq_lem_16344 (core_arithmetic_eq_lem_6220 le_rfl) CoreArithmeticNs138.coeffAbsDef core_arithmetic_eq_lem_14656
      WittSubspaceNs940.log_lt_of_finrank_lem

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338

theorem ExplicitBounds.core_arithmetic_eq_lem_19206 : AbcStatement.SharpInequalityAllDegrees := ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338.core_arithmetic_eq_lem_20108.2
