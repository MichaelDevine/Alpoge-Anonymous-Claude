module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.CoreArithmetic.CorollariesMatrixDetPrime
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart7
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.CoreArithmetic.CorollariesInfPlaceSqrt
public import Proofs.CoreArithmetic.CorollariesMatrixPrimeCard

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def IsPrimeSpectrumPropPred18 {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure AbelianHeightsStruct128 : Prop where
  kronecker : IsMvpolyPolyPrimeExistsPred6
  val_fld_3508 : MvpolyPolyCoeffStruct14
  val_fld_4176 : IsMatrixDetPrimeExistsPred6
  val_fld_2392 : IsMatrixDetPrimeEqZeroPred
  val_fld_4716 : IsPolyPrimeNatDegExistsPred2
  symmetric : IsMvpolyPolySumExistsPred4
  val_fld_1110 : MvpolyPolyIdealStruct30
  val_fld_5564 : PolyIdealHasSumStruct
  separation : IsPrimeZmodExistsPred22
  linear : IsMatrixPrimeCardExistsPred
  card_prod_le_lem_2 : IsAbelianHeightsIffPred10
  coreArithmeticDef_992 : IsAnalyticOrderEqZeroPred
  zmodDef_170 : IsAbelianHeightsEqPred250
  val_fld_6510 : IsPrimeZmodEqPred4
  val_fld_4086 : IsPrimeZmodExistsPred2
  val_fld_5952 : IsPrimeZmodNeZeroPred2
  val_fld_4880 : IsPrimeZmodEqPred12

end Corollaries
