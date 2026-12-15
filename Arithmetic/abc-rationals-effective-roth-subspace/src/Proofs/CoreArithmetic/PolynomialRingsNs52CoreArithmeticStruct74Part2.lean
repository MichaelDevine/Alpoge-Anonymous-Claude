import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1274Part2

section

namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.AbelianHeightsNs338

structure CoreArithmeticStruct74 : Prop where
  artinGaloisDef_70 : PolynomialRingsNs906
  inherit : PolynomialRingsNs1898
  cramer : MatrixLinearNs724
  tangent : PolynomialRingsNs1134
  natural : CoreArithmeticNs2590
  sizes : PolynomialRingsLawsNs
  val_fld_5714 : CombinatoricsGraphNs156
  span : MatrixLinearNs2304
  equations : PolynomialRingsNs1478
  matrixDef_68 : PolynomialRingsNs2024
  artin_galois_iff_of_mvpoly_poly_lem_72 : PolynomialRingsNs184
  values : PolynomialRingsNs1526
  etale : PolynomialRingsStruct242
  model : PolynomialRingsNs2208
  gate : CoreArithmeticNs3886
  norm_sum_exists_of_diff_on_diff_lem : AbelianHeightsNs466

theorem core_arithmetic_eq_lem_846 (t : CoreArithmeticStruct74) (bounded : CombinatoricsGraphNs518) : IsWittSubspaceEqPred100 :=
  t.norm_sum_exists_of_diff_on_diff_lem t.etale (t.values (t.tangent bounded t.cramer) t.artinGaloisDef_70 t.natural t.sizes t.val_fld_5714)
      t.span t.val_fld_5714
    (t.model bounded t.inherit t.equations t.matrixDef_68 t.artin_galois_iff_of_mvpoly_poly_lem_72 t.natural) t.gate

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
