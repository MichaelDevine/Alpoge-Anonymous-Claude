module
public import Proofs.Polynomial.PolyIdealLocalizationEqZero
public import Proofs.Ideal.IdealLocalizationAlgHomEqZero
public import Proofs.MvPolynomial.MvpolyPolyIdealEq4
public import Proofs.MvPolynomial.MvpolyMatrixRingHomExists
public import Proofs.MvPolynomial.MvpolyPolyMatrixMem2
public import Proofs.Measure.MeasureIntegralMatrixEq3
public import Proofs.MvPolynomial.MvpolyMatrixDet81
public import Proofs.Matrix.MatrixDetRingHomEq2
public import Proofs.Topology.AlgHomFilter
public import Proofs.Ideal.IdealLocalizationRingHomEqZero
public import Proofs.Convex.ConvexMvpolyPolyMem
public import Proofs.MvPolynomial.MvpolyPolySubmoduleMem3
public import Proofs.Polynomial.PolyAlgHomAevalLt
public import Proofs.MvPolynomial.MvpolyMatrixDetEq15
public import Proofs.Polynomial.PolyMatrixDet6
public import Proofs.Matrix.MatrixDetRingHom6
public import Proofs.Matrix.MatrixDetRingHom12
public import Proofs.Finset.ExpFinsetSum3
public import Proofs.Measure.MeasureIntegrableIntegral40
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq17
public import Proofs.MvPolynomial.MvpolyMatrixComplex12
public import Proofs.Finset.FinsetCardSum23
public import Proofs.MvPolynomial.MvpolyPolySubmoduleNeZero3
public import Proofs.Matrix.MatrixFinsetSumEq3
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap7
public import Proofs.Polynomial.PolyComplexNormLe
public import Proofs.Convex.ConvexMatrixLinIndep
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq8
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq16
public import Proofs.MvPolynomial.MvpolyMatrixComplexLe6
public import Proofs.MvPolynomial.MvpolyMatrixDetNeZero3
public import Proofs.MvPolynomial.MvpolyMatrixComplex14
public import Proofs.Convex.ConvexMatrixComplexIff
public import Proofs.Polynomial.PolyMatrixDet2
public import Proofs.Matrix.MatrixDetComplex52
public import Proofs.MvPolynomial.MvpolyPolyMatrix56
public import Proofs.Matrix.MatrixDetSubgroup
public import Proofs.MvPolynomial.MvpolyPolyMatrixSubset
public import Proofs.Measure.MeasureIntegralMatrixNeZero
public import Proofs.Matrix.MatrixComplexExpEq2
public import Proofs.Matrix.MatrixComplexFinset10
public import Proofs.Matrix.MatrixDetRingHom7
public import Proofs.MvPolynomial.MvpolyMatrixFinrank11
public import Proofs.Matrix.MatrixDetComplex9
public import Proofs.Matrix.MatrixDetSubgroup3
public import Proofs.Matrix.MatrixDetRingHom18
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq16
public import Proofs.MvPolynomial.MvpolyMatrixComplex19
public import Proofs.MvPolynomial.MvpolyMatrixComplexLe
public import Proofs.Measure.MeasureIntegrableIntegralLe
public import Proofs.MvPolynomial.MvpolyMatrixComplex27
public import Proofs.MvPolynomial.MvpolyComplexFinsetEq
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq39

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open MvpolyPolyNs6

theorem aux_lem_4962 : mvpolyMatrixComplexDef_8 :=
  aux_lem_24789 aux_lem_18859 aux_lem_13711

theorem aux_lem_7818 : mvpolyMatrixComplexDef_39 :=
  aux_lem_10078 aux_lem_4962

theorem aux_lem_29188 : algHomComplexTendstoDef_3 :=
  aux_lem_18982 aux_lem_17906
    (aux_lem_20039 (aux_lem_15468 aux_lem_12118))

theorem aux_lem_25937 : algHomComplexNormDef_3 :=
  aux_lem_3723 aux_lem_29188 aux_lem_27521

theorem aux_lem_16086 : polyIdealAlgHomDef_4 :=
  aux_lem_13214 aux_lem_29188 aux_lem_22882

theorem aux_lem_22907 : mvpolyMatrixComplexDef_2 :=
  aux_lem_6690 aux_lem_11473

theorem aux_lem_20941 : matrixComplexDef_187 :=
  aux_lem_7975 aux_lem_22907

theorem aux_lem_12940 : continuousDef_22 :=
  aux_lem_13221 aux_lem_22907 aux_lem_20941
    aux_lem_17031

theorem aux_lem_16741 : mvpolyPolyMatrixDef_6 :=
  aux_lem_4170 aux_lem_17031 aux_lem_10656
    aux_lem_32824

theorem aux_lem_32358 : matrixDetComplexDef_57 :=
  aux_lem_27621 aux_lem_15872 aux_lem_9014

theorem aux_lem_13831 (hA : matrixDetComplexDef_61) : matrixDetComplexDef_37 :=
  aux_lem_13447 aux_lem_32358 aux_lem_23481
    aux_lem_3145 aux_lem_29545 aux_lem_3592 hA

theorem aux_lem_23628 (hA : matrixDetComplexDef_61) :
    matrixDetComplexDef_64 :=
  aux_lem_8285 aux_lem_32358 aux_lem_23481
    aux_lem_3145 aux_lem_29545 aux_lem_3592 hA

theorem aux_lem_7556 (hA : matrixDetComplexDef_61) : matrixDetComplexDef_59 :=
  aux_lem_17002 (aux_lem_13831 hA) aux_lem_22907
    aux_lem_20941 hA aux_lem_33120

theorem aux_lem_29624 (hA : matrixDetComplexDef_61) : matrixDetComplexDef_53 :=
  aux_lem_829 (aux_lem_23628 hA) aux_lem_22907
    aux_lem_20941 hA aux_lem_33120

theorem aux_lem_31365 : mvpolyComplexAevalDef :=
  aux_lem_5632 (aux_lem_3004
    (aux_lem_15188 aux_lem_32358 aux_lem_23481
      aux_lem_29545)
    aux_lem_22907 aux_lem_20941 aux_lem_33120)

theorem aux_lem_25531 (hA : matrixDetComplexDef_61) (hR : matrixComplexDef_142) :
    matrixComplexNormDef_14 :=
  aux_lem_13072 (aux_lem_7556 hA) hA hR aux_lem_4962
    aux_lem_20941

theorem aux_lem_1343 (hA : matrixDetComplexDef_61) (hR : matrixComplexDef_142) :
    mvpolyMatrixComplexDef_27 :=
  aux_lem_13981 (aux_lem_23742 (aux_lem_29624 hA))
    (aux_lem_10231 aux_lem_12940 aux_lem_17031) hA
    aux_lem_7353 hR aux_lem_6450 aux_lem_5375
    (aux_lem_25840 aux_lem_11473 aux_lem_20941
      aux_lem_4962)

theorem aux_lem_31615 (hA : matrixDetComplexDef_61) (hR : matrixComplexDef_142) :
    mvpolyMatrixLinIndepDef_3 :=
  aux_lem_28496 aux_lem_10946 aux_lem_1985
    (aux_lem_1343 hA hR)

theorem aux_lem_32743 (hA : matrixDetComplexDef_61) (hR : matrixComplexDef_142) :
    mvpolyComplexAevalDef_12 :=
  aux_lem_4466 (aux_lem_4203 aux_lem_10946
    aux_lem_1985 (aux_lem_15083 (aux_lem_1343 hA hR)))

theorem aux_lem_17409 (hA : matrixDetComplexDef_61) (hR : matrixComplexDef_142)
    (hI : mvpolyComplexEvalDef_29) : MvpolyPolyNs6.mvpolyPolyCoeffDef_25 :=
  aux_lem_9609 (aux_lem_25531 hA hR) hI aux_lem_25937
    aux_lem_31365 (aux_lem_10487 aux_lem_10946) aux_lem_10656
    aux_lem_12940 aux_lem_17031

theorem aux_lem_11225 (hA : matrixDetComplexDef_61) (hR : matrixComplexDef_142)
    (hI : mvpolyComplexEvalDef_29) : auxDef_2149 :=
  aux_lem_31117 (aux_lem_17409 hA hR hI) aux_lem_31365
    aux_lem_10656 aux_lem_12940 aux_lem_17031
    aux_lem_16741

end aux_sym_5167.aux_sym_6953
