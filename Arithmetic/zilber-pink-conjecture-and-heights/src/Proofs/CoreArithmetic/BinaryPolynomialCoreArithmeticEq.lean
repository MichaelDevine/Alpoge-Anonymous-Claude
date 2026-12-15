import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226
import Proofs.MatrixLinear.BinaryPolynomialSubmoduleDerivAbs
import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
namespace PureShimura.BinaryPolynomial
variable (S : WittSubspaceNs1120)

def IsCoreArithmeticEqPred538 : Prop := IsPolynomialRingsEqPred1598 → E.PolynomialRingsMapsNs → ArtinGaloisNs1064.IsValIffPred16 → IsMatrixLinearEqPred1402 → TensorLiouvilleNs180.IsPolyCoeffNatDegNeZeroPred8 → TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2 → TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred → TensorLiouvilleNs180.IsAbelianHeightsLtPred4 → TensorLiouvilleNs180.IsContNormAbsExistsPred S → CoreArithmeticNs1734.IsMatrixLinearEqPred140 S → IsMatrixLinearEqPred140 S
def IsCoreArithmeticEqPred112 : Prop := IsSubmoduleEqPred → IsSubmoduleDerivAbsExistsPred → FinrankStruct108 → IsPolynomialRingsEqPred1598 → IsValIffPred16 → IsCompactCardNormExistsPred → MatrixLinearNs986 → IsSubmoduleAbsProdEventuallyPred → IsZetaLseriesExistsPred → MatrixLinearNs806.IsMatrixLinearExistsPred538 → CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S → PolynomialRingsNs606.IsPrimeMemPred6 S → IsFinrankCardExistsPred12 S →
  IsMatrixLinearLePred12 S → PolynomialRingsNs1888 S
def IsCoreArithmeticEqPred2244 : Prop := IsPolynomialRingsEqPred1598 → E.PolynomialRingsMapsNs → ArtinGaloisNs1064.IsValIffPred16 → E.IsMatrixPrimeExistsPred6 → CoreArithmeticNs1450.IsPrimeExistsPred156 → PolynomialRingsNs606.IsDiscrPrimeValExistsPred S → E.IsDiscrFinrankLogExistsPred14 S → E.IsAbelianHeightsLtPred4 S → PolynomialRingsNs606.IsFinrankNcardValLePred S → IsCompactCardNormExistsPred → IsMatrixLinearLePred12 S →
  PolynomialRingsNs1888 S → IsFinrankNcardAbsLePred8 S
def IsCoreArithmeticEqPred1776 : Prop := IsValIffPred16 → IsCompactCardNormExistsPred → MatrixLinearNs986 → IsSubmoduleAbsProdEventuallyPred → TensorLiouvilleNs18 → MatrixLinearNs806.IsMatrixLinearEqPred1416 → E.artinGaloisDef_1054 S → IsFinrankCardExistsPred12 S → PolynomialRingsNs1888 S → IsFinrankNcardAbsLePred8 S → IsPolyDiscrFinrankExistsPred2 S → IsMatrixLinearExistsPred560 S

theorem core_arithmetic_prop_lem_904 (w : IsSubmoduleEqPred) (r : IsSubmoduleDerivAbsExistsPred) (fx : FinrankStruct108) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (pr : IsDiffCardNormEqZeroPred) (lc : TensorLiouvilleNs18) (pl : IsValIffPred16) (mvpoly_poly_ideal_mem_lem_34 : IsCompactCardNormExistsPred) (re : MatrixLinearNs986) (sp : IsSubmoduleAbsProdEventuallyPred)
    (polynomial_rings_eq_lem_3886 : IsZetaLseriesExistsPred) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (val_lt_lem_128 : IsFinrankExistsPred106) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (en : Top.IsArtinGaloisExistsPred26) (s0 : MatrixLinearNs806.IsMatrixLinearExistsPred538) (ch : E.PolynomialRingsMapsNs) (core_arithmetic_iff_lem_736 : ArtinGaloisNs1064.IsValIffPred16)
    (val_iff_lem_160 : E.IsMatrixPrimeExistsPred6) (abs_lt_lem_418 : CoreArithmeticNs1450.IsPrimeExistsPred156) (abelianHeightsDef_526 : IsMatrixLinearEqPred140 S) (ht : CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S) (rk : PolynomialRingsNs606.IsPrimeMemPred6 S) (mvpoly_poly_tot_deg_exists_lem_18 : PolynomialRingsNs606.IsDiscrPrimeValExistsPred S) (polynomial_rings_eq_lem : E.IsDiscrFinrankLogExistsPred14 S)
    (go : E.IsAbelianHeightsLtPred4 S) (ce : PolynomialRingsNs606.IsFinrankNcardValLePred S) (sum_eq_lem_1098 : E.artinGaloisDef_1054 S) (a : IsMatrixLinearEqPred1776 S) (b : IsMatrixLinearEqPred54 S) (g : IsCoreArithmeticEqPred112 S) (t : IsCoreArithmeticEqPred2244 S)
    (f : IsMatrixLinearEqPred438 S) (c : IsLinearRecurrenceEqPred48 S) (l : IsCoreArithmeticEqPred1776 S) (e : IsArtinGaloisEqPred1950 S) : Top.IsArtinGaloisEqPred986 S :=
  have a := a w pr polynomial_rings_eq_lem_3886 core_arithmetic_eq_lem_19620
  have b := b matrixLinearDef_900 val_lt_lem_128 matrixLinearDef_580 t1 core_arithmetic_eq_lem_19620 en abelianHeightsDef_526
  have g := g w r fx matrixLinearDef_900 pl mvpoly_poly_ideal_mem_lem_34 re sp polynomial_rings_eq_lem_3886 s0 ht rk a b
  have t := t matrixLinearDef_900 ch core_arithmetic_iff_lem_736 val_iff_lem_160 abs_lt_lem_418 mvpoly_poly_tot_deg_exists_lem_18 polynomial_rings_eq_lem go ce mvpoly_poly_ideal_mem_lem_34 b g
  e mvpoly_poly_ideal_mem_lem_34 sum_eq_lem_1098 (c pl mvpoly_poly_ideal_mem_lem_34 t) (l pl mvpoly_poly_ideal_mem_lem_34 re sp lc core_arithmetic_eq_lem_19620 sum_eq_lem_1098 a g t (f w pl g t))

end PureShimura.BinaryPolynomial
