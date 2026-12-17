module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField34
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMatrixDet41
public import Proofs.NumberField.NumberFieldPolyMatrix21
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldFinrankIdeal21
public import Proofs.NumberField.NumberFieldMatrixTrace5

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def algHomDef_140 {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure AuxStruct167 : Prop where
  kronecker : mvpolyMatrixZmodDef
  fld_1560 : valuationMvpolyPolyDef_2
  fld_1843 : matrixDetZmodDef_7
  fld_1067 : matrixDetTraceDef_11
  fld_2067 : polyZmodPrimeDef_2
  symmetric : mvpolyPolyRingHomDef
  fld_514 : mvpolyIdealAlgHomDef_6
  fld_2444 : polyIdealAlgHomDef
  separation : zmodComplexDef_18
  linear : matrixZmodFinsetDef
  aux_sym_1287 : complexDef_569
  aux_sym_3699 : complexDef_539
  aux_sym_4549 : auxDef_3268
  fld_2885 : matrixZmodDef_19
  fld_1800 : zmodComplexDef_3
  fld_2626 : ringHomZmodComplexDef
  fld_2146 : zmodDef_293

end AuxNs3019
