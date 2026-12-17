import Proofs.General.AuxDefs71
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.General.AuxDefs65
import Proofs.Prime.PrimeLt3
import Proofs.Finset.FinsetSumDefs4
import Proofs.Matrix.MatrixRingHomPrime5
import Proofs.Matrix.MatrixPrimeLogLe2
import Proofs.Matrix.MatrixComap
import Proofs.Polynomial.PolyMatrixIdeal4
import Proofs.Matrix.MatrixIdealRingHom15
import Proofs.Matrix.MatrixLocalRing2
import Proofs.Matrix.MatrixDetRingHom29
import Proofs.Matrix.MatrixRingHomPrime8
import Proofs.Matrix.MatrixIdealLocalRingLe2
import Proofs.Matrix.MatrixIdealRingHom13
import Proofs.Matrix.MatrixIdealRingHom27
import Proofs.Polynomial.PolyMatrixPrime
import Proofs.Matrix.MatrixRingHomAlgHomNeZero2
import Proofs.General.AuxLemmas1673
import Proofs.Polynomial.PolyMatrixLinearMap8
import Proofs.Polynomial.PolyMatrixLocalRing2
import Proofs.Padic.PadicPolyMatrixLt
import Proofs.General.AuxLemmas1517
import Proofs.IntermediateField.IntermediateFieldPolyMatrix32
import Proofs.Valuation.ValuationMatrixIdeal
import Proofs.Matrix.MatrixDetIdeal12
import Proofs.Matrix.MatrixRingHomSubring8
import Proofs.Matrix.MatrixLocalRingRingHom5
import Proofs.Matrix.MatrixSubmoduleLocalRing
import Proofs.Polynomial.PolyMatrixDetEqZero3
import Proofs.Polynomial.PolyMatrixFinrankLe4
import Proofs.Matrix.MatrixPrimeComplex4
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank10
import Proofs.MvPolynomial.MvpolyMatrixSubmodule54
import Proofs.Polynomial.PolyMatrixDet86
import Proofs.Padic.PadicMatrixDetLe
import Proofs.Matrix.MatrixRingHomPrime6
import Proofs.Matrix.MatrixIdealFilter
import Proofs.PowerSeries.PowerSeriesLaurentIdeal
import Proofs.Polynomial.PolyMatrixSubring
import Proofs.Matrix.MatrixNorm
import Proofs.Matrix.MatrixSubmoduleLinearMap58
import Proofs.Padic.PadicMatrixDet2
import Proofs.Matrix.MatrixPrimeComplex3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe8
import Proofs.Polynomial.PolyMatrixLinearMap9
import Proofs.PowerSeries.PowerSeriesMatrixAlgHom
import Proofs.MvPolynomial.MvpolyMatrixComplex75
import Proofs.Matrix.MatrixPrimeFilter4
import Proofs.PowerSeries.PowerSeriesMatrix
import Proofs.MvPolynomial.MvpolyMatrixComplex67
import Proofs.NumberField.NumberFieldDerivationMvpoly67
import Proofs.Matrix.MatrixPrimeComplex2
import Proofs.IntermediateField.IntermediateFieldPadicPoly4
import Proofs.IntermediateField.IntermediateFieldPolyMatrix29
import Proofs.IntermediateField.IntermediateFieldPolyMatrix25
import Proofs.Polynomial.PolyMatrixDet99
import Proofs.General.AuxLemmas1486
import Proofs.General.AuxLemmas1588
import Proofs.MvPolynomial.MvpolyMatrixRingHom36
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
namespace AuxNs3604
variable [aux_sym_4729.AuxNs5718.aux_sym_10496]
theorem aux_lem_3581 (o : AuxNs372) : aux_sym_6671.E.galoisNumberFieldFinrankDef_5 :=
  aux_sym_4729.AuxNs5718.aux_sym_10496.ch
theorem aux_lem_23052 (_o : AuxNs372) : aux_sym_6671.AuxNs5964.auxDef_4961 :=
  aux_sym_6671.AuxNs5964.aux_lem_16162
theorem aux_lem_753 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealDef_53 :=
  aux_sym_6671.aux_sym_6522.aux_lem_25129
theorem aux_lem_20229 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealRingHomDef_2 :=
  aux_sym_6671.aux_sym_6522.aux_lem_19089
theorem aux_lem_9270 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealDef_23 :=
  aux_sym_6671.aux_sym_6522.aux_lem_1726
theorem aux_lem_28392 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_30 :=
  aux_sym_6671.aux_sym_4504.aux_sym_10933.aux_lem_3894 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o)
theorem aux_lem_29050 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.derivationIdealRingHomDef :=
  aux_sym_6671.aux_sym_6522.aux_lem_3331
theorem aux_lem_11130 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.localRingRingHomSubringDef :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_2880 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).lang
theorem aux_lem_7874 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.subringDef_24 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_2676 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).rel
theorem aux_lem_7541 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.localRingSubringFinsetDef :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_30453 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aut
theorem aux_lem_10518 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_4504.primeComplexDef_17 S :=
  aux_sym_4729.AuxNs5718.aux_sym_10496.env S
theorem aux_lem_3066 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.AuxNs5964.auxDef_13807 S :=
  aux_lem_23052 o (aux_lem_32252 o) (aux_lem_2853 o) (aux_lem_10812 o) (aux_lem_21895 o) (aux_lem_8697 o) S (aux_lem_10518 o S)
theorem aux_lem_14238 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_11687 :=
  aux_sym_6671.aux_sym_4504.aux_lem_23900
theorem aux_lem_699 (_o : AuxNs372) : aux_sym_6671.AuxNs5964.auxDef_5534 :=
  aux_sym_6671.AuxNs5964.aux_lem_27806
theorem aux_lem_18673 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_4504.complexDef_660 S :=
  aux_lem_699 o (aux_lem_30656 o) (aux_lem_8019 o) (aux_lem_32252 o) (aux_lem_2853 o) (aux_lem_10812 o) (aux_lem_9584 o) (aux_lem_21895 o) (aux_lem_15285 o) S (aux_lem_3066 o S)
theorem aux_lem_20737 (_o : AuxNs372) : aux_sym_6671.AuxNs5964.auxDef_5429 :=
  aux_sym_6671.AuxNs5964.aux_lem_3809
theorem aux_lem_11719 (_o : AuxNs372) : aux_sym_6671.AuxNs5964.auxDef_5021 :=
  aux_sym_6671.AuxNs5964.AuxNs895.aux_lem_3159
theorem aux_lem_10334 (o : AuxNs372) : aux_sym_6671.AuxNs5964.polyDetPrimeDef :=
  aux_lem_11719 o (aux_lem_6313 o) (aux_lem_19227 o) (aux_lem_6946 o)
theorem aux_lem_28971 (_o : AuxNs372) : aux_sym_6671.AuxNs5964.primeDef_11 :=
  aux_sym_6671.AuxNs5964.AuxNs895.aux_lem_982
theorem aux_lem_9673 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.primeDef_62 :=
  aux_lem_20737 o (aux_lem_10812 o) (aux_lem_10334 o) (aux_lem_28971 o)
theorem aux_lem_32407 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealRingHomDef_8 :=
  aux_sym_6671.aux_sym_4504.aux_sym_6424.aux_lem_9872 (aux_lem_753 o) (aux_lem_29050 o) (aux_lem_9270 o) (aux_lem_31610 o)
theorem aux_lem_5207 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_161 :=
  aux_sym_6671.aux_sym_4504.aux_sym_5200.aux_lem_23851 (aux_lem_29050 o)
theorem aux_lem_27142 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_143 :=
  aux_sym_6671.aux_sym_4504.aux_sym_6424.aux_lem_25084 (aux_lem_31610 o)
theorem aux_lem_19914 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_7733 :=
  aux_sym_6671.aux_sym_4504.aux_sym_7689.aux_lem_7215 (aux_lem_31610 o) (aux_lem_29168 o) (aux_lem_5570 o)
theorem aux_lem_7302 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealDef_6 :=
  aux_sym_6671.aux_sym_4504.aux_sym_7689.aux_lem_5558 (aux_lem_31610 o) (aux_lem_5570 o)
theorem aux_lem_28838 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.coeffFinsuppDef_2 :=
  aux_sym_6671.aux_sym_4504.aux_sym_7689.aux_lem_1307 (aux_lem_5570 o)
theorem aux_lem_31141 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_10153 :=
  aux_sym_6671.aux_sym_4504.aux_sym_7689.aux_lem_18724 (aux_lem_31610 o) (aux_lem_5570 o)
theorem aux_lem_11569 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealDef_93 :=
  aux_sym_6671.aux_sym_4504.aux_sym_6424.aux_lem_24900 (aux_lem_753 o) (aux_lem_29050 o) (aux_lem_9270 o) (aux_lem_31610 o) (aux_lem_7302 o) (aux_lem_28838 o) (aux_lem_31141 o)
theorem aux_lem_20141 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.polyDetSubmonoidDef :=
  aux_sym_6671.aux_sym_4504.AuxNs2718.aux_lem_19971
theorem aux_lem_12859 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.subringComplexDef_12 :=
  aux_sym_4729.AuxNs5718.aux_sym_10325.aux_sym_3546 (aux_lem_17947 ‹_›)
theorem aux_lem_1322 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.subringDef_17 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_14295 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aux_sym_5282
theorem aux_lem_14839 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.B.auxDef_1204 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_2722 (aux_lem_7874 o) (aux_lem_7541 o) (aux_lem_1322 o) (aux_lem_12539 o) (aux_lem_25884 o)
theorem aux_lem_3220 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.coprimeDef_27 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_9565 (aux_lem_813 o) (aux_lem_20141 o) (aux_lem_12859 o) (aux_lem_25884 o) (aux_lem_12539 o) (aux_lem_14839 o)
theorem aux_lem_31404 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomCoprimeDef_2 :=
  aux_sym_6671.aux_sym_4504.X.aux_lem_10434
theorem aux_lem_7734 (o : AuxNs372) : aux_sym_6671.AuxNs5964.matrixDetRingHomDef_12 :=
  aux_sym_6671.AuxNs5964.aux_lem_14680 (aux_lem_29534 o) (aux_lem_5570 o)
theorem aux_lem_15635 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.subringDef_16 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_14590 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).lb
theorem aux_lem_2162 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.idealDef_77 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_28063 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).reg
theorem aux_lem_2962 (o : AuxNs372) : aux_sym_6671.aux_sym_6390.auxDef_11633 :=
  aux_sym_4729.AuxNs5718.prime_lt_lem_3 (aux_lem_9527 o) (aux_sym_4729.aux_sym_5566.aux_sym_4369 (aux_lem_5570 o))
theorem aux_lem_18848 (o : AuxNs372) : aux_sym_6671.aux_sym_6390.subringComplexDef_13 :=
  aux_sym_4729.AuxNs5718.prime_lt_lem_3 (aux_lem_29821 o) (aux_sym_4729.aux_sym_5566.aux_lem_29985 (aux_lem_5570 o))
theorem aux_lem_14368 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_12291 :=
  (aux_sym_6671.aux_sym_6390.aux_lem_33458 (aux_lem_5570 o) (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_32407 o) (aux_lem_5207 o) (aux_lem_31610 o) (aux_lem_27142 o) (aux_lem_19914 o) (aux_lem_11569 o) (aux_lem_28392 o) (aux_lem_3220 o) (aux_lem_31404 o) (aux_lem_25884 o) (aux_lem_20141 o) (aux_lem_12859 o) (aux_lem_7734 o) (aux_lem_7874 o) (aux_lem_7541 o) (aux_lem_11130 o) (aux_lem_15635 o) (aux_lem_2162 o) (aux_lem_813 o) (aux_sym_1984 o) (aux_lem_2962 o) (aux_lem_18848 o)).1
theorem aux_lem_28325 (o : AuxNs372) : aux_sym_6671.aux_sym_5566.subringDef_12 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_22106 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aux_sym_1814
theorem aux_lem_10192 (_o : AuxNs372) : aux_sym_6671.AuxNs2424.auxDef_7137 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_23176 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).fact
theorem aux_lem_15061 (_o : AuxNs372) : aux_sym_6671.AuxNs2424.polyRingHomEvalDef_6 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_23024 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aux_sym_719
theorem aux_lem_12173 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_13819 :=
  aux_sym_6671.aux_sym_4504.aux_sym_3159.aux_lem_20984 (aux_lem_5570 o) (aux_lem_1322 o) (aux_lem_28325 o) (aux_lem_10192 o) (aux_lem_15061 o)
theorem aux_lem_9116 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.A.subringComplexDef_3 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_3039 (aux_lem_813 o) (aux_lem_20141 o) (aux_lem_12859 o)
theorem aux_lem_7903 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_6625 :=
  aux_sym_6671.aux_sym_4504.A.aux_lem_29553 (aux_lem_3220 o) (aux_lem_9116 o) (aux_lem_5570 o) (aux_lem_29534 o) (aux_lem_28392 o) (aux_lem_29050 o) (aux_lem_1322 o)
theorem aux_lem_15695 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_715 :=
  aux_sym_6671.aux_sym_4504.aux_sym_10933.aux_lem_1869 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o)
theorem aux_lem_5541 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_84 :=
  aux_sym_6671.aux_sym_4504.A.aux_lem_17122 (aux_lem_3220 o) (aux_lem_6688 o)
theorem aux_lem_29399 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.localRingSubringDef_2 :=
  aux_sym_6671.aux_sym_4504.aux_sym_3159.aux_lem_20342
theorem aux_lem_20618 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_53 :=
  aux_sym_6671.aux_sym_4504.X.aux_lem_14222 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_29399 o) (aux_lem_7903 o) (aux_lem_15695 o)
theorem aux_lem_3752 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_166 :=
  (aux_sym_6671.aux_sym_6390.aux_lem_33458 (aux_lem_5570 o) (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_32407 o) (aux_lem_5207 o) (aux_lem_31610 o) (aux_lem_27142 o) (aux_lem_19914 o) (aux_lem_11569 o) (aux_lem_28392 o) (aux_lem_3220 o) (aux_lem_31404 o) (aux_lem_25884 o) (aux_lem_20141 o) (aux_lem_12859 o) (aux_lem_7734 o) (aux_lem_7874 o) (aux_lem_7541 o) (aux_lem_11130 o) (aux_lem_15635 o) (aux_lem_2162 o) (aux_lem_813 o) (aux_sym_1984 o) (aux_lem_2962 o) (aux_lem_18848 o)).2
theorem aux_lem_8008 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealRingHomCoprimeDef_4 :=
  aux_sym_6671.aux_sym_4504.AuxNs3979.aux_lem_2723 (aux_lem_753 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7302 o)
theorem aux_lem_5872 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_12 :=
  aux_sym_6671.aux_sym_4504.aux_sym_6424.aux_lem_20998
theorem aux_lem_18854 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_7667 :=
  aux_sym_6671.aux_sym_4504.aux_sym_3159.aux_lem_10666 (aux_lem_27142 o) (aux_lem_5872 o) (aux_lem_28838 o)
theorem aux_lem_27091 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.coprimeDef :=
  aux_sym_6671.aux_sym_4504.AuxNs3979.aux_lem_9577 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_3752 o) (aux_lem_8008 o) (aux_lem_7302 o) (aux_lem_18854 o) (aux_lem_29399 o) (aux_lem_7541 o) (aux_lem_15695 o) (aux_lem_29534 o) (aux_lem_11569 o)
theorem aux_lem_22772 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_6225 :=
  aux_sym_6671.aux_sym_4504.X.aux_lem_19272 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_3752 o) (aux_lem_8008 o) (aux_lem_7302 o) (aux_lem_18854 o) (aux_lem_27091 o) (aux_lem_15695 o) (aux_lem_29399 o) (aux_lem_7541 o) (aux_lem_813 o) (aux_lem_20141 o) (aux_lem_12859 o)
theorem aux_lem_19281 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.powerSeriesRingHomDef :=
  aux_sym_6671.aux_sym_4504.aux_sym_7689.aux_lem_31772 (aux_lem_31610 o)
theorem aux_lem_10549 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_7071 :=
  aux_sym_6671.aux_sym_4504.AuxNs3979.aux_lem_31387 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_29168 o) (aux_lem_19281 o)
theorem aux_lem_20033 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealCoprimeDef_2 :=
  aux_sym_6671.aux_sym_4504.Y.aux_lem_2709 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o)
theorem aux_lem_19607 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_9081 :=
  aux_sym_6671.aux_sym_4504.AuxNs3979.aux_lem_1910 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_29168 o) (aux_lem_15695 o) (aux_lem_20033 o)
theorem aux_lem_7635 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_6333 :=
  aux_sym_6671.aux_sym_4504.X.aux_lem_11486 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_3752 o) (aux_lem_8008 o) (aux_lem_7302 o) (aux_lem_18854 o) (aux_lem_27091 o) (aux_lem_7903 o) (aux_lem_15695 o) (aux_lem_3220 o)
theorem aux_lem_2159 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_10864 :=
  aux_sym_6671.aux_sym_4504.Y.aux_lem_18350 (aux_lem_6688 o) (aux_lem_32252 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_3220 o) (aux_lem_5541 o)
theorem aux_lem_16564 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.idealRingHomCoprimeDef :=
  aux_sym_6671.aux_sym_4504.X.aux_lem_5690 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o)
theorem aux_lem_26276 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.coprimeDef_16 :=
  aux_sym_6671.aux_sym_4504.X.aux_lem_10230 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_3752 o) (aux_lem_8008 o) (aux_lem_7302 o) (aux_lem_18854 o) (aux_lem_27091 o)
theorem aux_lem_4111 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_14103 :=
  aux_sym_6671.aux_sym_4504.Y.aux_lem_23773 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_31610 o) (aux_lem_32407 o) (aux_lem_5207 o) (aux_lem_27142 o) (aux_lem_12173 o) (aux_lem_18854 o) (aux_lem_7302 o) (aux_lem_25884 o) (aux_lem_16564 o) (aux_lem_31404 o) (aux_lem_26276 o) (aux_lem_8008 o) (aux_lem_19607 o) (aux_lem_10549 o)
theorem aux_lem_28893 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_1361 :=
  aux_sym_6671.aux_sym_4504.AuxNs3979.aux_lem_2289 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_5570 o) (aux_lem_14368 o) (aux_lem_19914 o) (aux_lem_12173 o) (aux_lem_15695 o) (aux_lem_5541 o) (aux_lem_20618 o) (aux_lem_22772 o) (aux_lem_10549 o) (aux_lem_19607 o) (aux_lem_7635 o) (aux_lem_2159 o) (aux_lem_4111 o)
theorem aux_lem_9828 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_2518 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_26822 (aux_lem_813 o) (aux_lem_20141 o) (aux_lem_12859 o) (aux_lem_25884 o)
theorem aux_lem_9799 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_9953 :=
  aux_sym_6671.aux_sym_4504.aux_lem_29056 (aux_lem_5570 o) (aux_lem_28392 o) (aux_lem_29050 o) (aux_lem_7734 o) (aux_lem_3220 o) (aux_lem_15695 o)
theorem aux_lem_16121 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_14024 :=
  aux_sym_6671.aux_sym_4504.aux_lem_16202 (aux_lem_3220 o) (aux_lem_7903 o) (aux_lem_15695 o) (aux_lem_5541 o) (aux_lem_25884 o)
theorem aux_lem_5081 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_9568 :=
  aux_sym_6671.aux_sym_4504.aux_lem_12017 (aux_lem_5570 o)
theorem aux_lem_13506 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.finsetCardDef_35 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_27262 (aux_lem_813 o) (aux_lem_20141 o) (aux_lem_12859 o) (aux_lem_25884 o) (aux_lem_7903 o) (aux_lem_5541 o)
theorem aux_lem_9748 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_7990 :=
  aux_sym_6671.aux_sym_4504.aux_lem_22623 (aux_lem_5081 o) (aux_lem_28893 o) (aux_lem_3220 o) (aux_lem_7903 o) (aux_lem_15695 o) (aux_lem_5541 o) (aux_lem_16121 o) (aux_lem_13506 o)
theorem aux_lem_13210 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.finsetCardDef_24 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_29292 (aux_lem_813 o) (aux_lem_20141 o) (aux_lem_12859 o) (aux_lem_25884 o) (aux_lem_7903 o) (aux_lem_5541 o)
theorem aux_lem_33242 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_6757 :=
  aux_sym_6671.aux_sym_4504.aux_lem_25071 (aux_lem_3220 o) (aux_lem_9828 o) (aux_lem_7903 o) (aux_lem_16121 o) (aux_lem_13210 o)
theorem aux_lem_15875 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.coprimeDef_15 :=
  aux_sym_6671.aux_sym_4504.aux_lem_3913 (aux_lem_3220 o) (aux_lem_9828 o) (aux_lem_7903 o) (aux_lem_16121 o) (aux_lem_13506 o) (aux_lem_33242 o) (aux_lem_3134 o) (aux_lem_32252 o) (aux_lem_20088 o) (aux_lem_14716 o) (aux_lem_10812 o)
theorem aux_lem_28587 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.subringDef_18 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_32209 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aux_sym_9323
theorem aux_lem_7772 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.finsetDef_397 :=
  aux_sym_6671.aux_sym_4354.aux_lem_2377 (aux_lem_28587 o) (aux_lem_5570 o)
theorem aux_lem_11170 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_4599 :=
  aux_sym_6671.aux_sym_5566.AuxNs3190.aux_lem_2426
theorem aux_lem_30002 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomSubringDef_6 :=
  aux_sym_6671.aux_sym_5566.AuxNs3190.aux_lem_15568
theorem aux_lem_23910 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomSubringSubfieldDef :=
  aux_sym_6671.aux_sym_5566.AuxNs3190.aux_lem_5016
theorem aux_lem_25099 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_736 :=
  aux_sym_6671.aux_sym_5566.AuxNs3190.aux_lem_828
theorem aux_lem_5349 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_1491 :=
  aux_sym_6671.aux_sym_5566.AuxNs3190.aux_lem_2549
theorem aux_lem_9104 (_o : AuxNs372) : aux_sym_6671.aux_sym_5566.localRingRingHomSubringDef_2 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 (aux_lem_15237 ‹_›) (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aux_sym_939
theorem aux_lem_23074 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomSubringDef_8 :=
  aux_lem_5349 o (aux_lem_11130 o) (aux_lem_9104 o)
theorem aux_lem_10623 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomSubringComplexDef_3 :=
  aux_lem_11170 o (aux_lem_26431 o) (aux_lem_30002 o) (aux_lem_23910 o) (aux_lem_25099 o) (aux_lem_23074 o)
theorem aux_lem_5389 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.ringHomDef_185 :=
  aux_sym_6671.aux_sym_4504.aux_sym_5200.aux_lem_8516
theorem aux_lem_7837 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_9384 :=
  aux_sym_6671.aux_sym_4504.aux_sym_10933.aux_lem_6916 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_5389 o) (aux_lem_32407 o)
theorem aux_lem_4435 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_10141 :=
  aux_sym_6671.aux_sym_4504.aux_sym_10933.aux_lem_10929 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_5207 o)
theorem aux_lem_24214 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_8612 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_26451
theorem aux_lem_19785 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_11100 :=
  aux_sym_6671.aux_sym_4504.aux_lem_7868 (aux_lem_10623 o) (aux_lem_3220 o) (aux_lem_7903 o) (aux_lem_15695 o) (aux_lem_5541 o) (aux_lem_7837 o) (aux_lem_4435 o) (aux_lem_24214 o)
theorem aux_lem_16294 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.finrankCoprimeDef :=
  aux_sym_6671.aux_sym_4504.aux_lem_5127 (aux_lem_9828 o) (aux_lem_28048 o) (aux_lem_28819 o) (aux_lem_24687 o)
theorem aux_lem_14353 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_5409 :=
  aux_sym_4729.AuxNs5718.aux_sym_10325.aux_sym_153 (aux_lem_10812 o)
theorem aux_lem_29990 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.polyFinrankDef_4 :=
  aux_sym_6671.aux_sym_4504.H.aux_lem_4406 (aux_lem_2853 o) (aux_lem_10812 o)
theorem aux_lem_18649 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_4961 :=
  aux_sym_6671.aux_sym_5162.Q.aux_lem_20998 (aux_lem_25444 o) (aux_lem_25270 o) (aux_lem_29894 o)
theorem aux_lem_21609 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_4198 :=
  aux_sym_6671.aux_sym_5162.T.aux_lem_23019 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_14157 o)
theorem aux_lem_4391 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.ringHomDef_121 :=
  aux_sym_6671.aux_sym_5162.T.aux_lem_28894 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_14157 o) (aux_lem_5207 o)
theorem aux_lem_15631 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_12742 :=
  aux_sym_6671.aux_sym_5162.Q.aux_lem_14062 (aux_lem_16239 o)
theorem aux_lem_10267 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.ringHomAlgHomDef_30 :=
  aux_sym_6671.aux_sym_5162.T.aux_lem_4135 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_14157 o) (aux_lem_33059 o)
theorem aux_lem_32403 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_9310 :=
  aux_sym_6671.aux_sym_5162.T.aux_lem_27543 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o)
theorem aux_lem_5151 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.powerSeriesIdealRingHomDef_2 :=
  aux_sym_6671.aux_sym_5162.aux_lem_7083 (aux_lem_5570 o)
theorem aux_lem_27410 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.powerSeriesAlgHomDef :=
  aux_lem_32403 o (aux_lem_7903 o) (aux_lem_15695 o) (aux_lem_28392 o) (aux_lem_14157 o) (aux_lem_33059 o) (aux_lem_25226 o) (aux_lem_31533 o) (aux_lem_13101 o) (aux_lem_5151 o) (aux_lem_29738 o) (aux_lem_21609 o) (aux_lem_10267 o)
theorem aux_lem_9639 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_8325 :=
  aux_lem_15631 o (aux_lem_7903 o) (aux_lem_14157 o) (aux_lem_33059 o) (aux_lem_29738 o) (aux_lem_21609 o) (aux_lem_10267 o) (aux_lem_27410 o) (aux_lem_4391 o)
theorem aux_lem_12885 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_4197 :=
  aux_sym_6671.aux_sym_5162.Q.aux_lem_21147
theorem aux_lem_32192 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_9932 :=
  aux_sym_6671.aux_sym_5162.Q.aux_lem_16418 (aux_lem_6745 o) (aux_lem_18456 o) (aux_lem_32447 o) (aux_lem_32169 o) (aux_lem_31280 o)
theorem aux_lem_17220 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_6735 :=
  aux_lem_32192 o (aux_lem_14157 o) (aux_lem_33059 o) (aux_lem_29738 o) (aux_lem_21609 o) (aux_lem_27410 o)
theorem aux_lem_24351 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_12219 :=
  aux_lem_12885 o (aux_lem_7903 o) (aux_lem_14157 o) (aux_lem_21107 o) (aux_lem_21609 o) (aux_lem_4391 o) (aux_lem_9639 o) (aux_lem_17220 o)
theorem aux_lem_27592 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_13807 :=
  aux_lem_18649 o (aux_lem_7903 o) (aux_lem_7837 o) (aux_lem_15695 o) (aux_lem_14157 o) (aux_lem_13618 o) (aux_lem_4346 o) (aux_lem_19850 o) (aux_lem_21107 o) (aux_lem_21609 o) (aux_lem_4391 o) (aux_lem_9639 o) (aux_lem_24351 o) (aux_lem_14044 o)
theorem aux_lem_27993 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_4504.auxDef_7588 S :=
  ⟨(aux_lem_10518 o S), ⟨(aux_lem_18673 o S), ⟨(aux_lem_9673 o), ⟨(aux_lem_28893 o), ⟨(aux_lem_3220 o), ⟨(aux_lem_7903 o), ⟨(aux_lem_9828 o), ⟨(aux_lem_9799 o), ⟨(aux_lem_16121 o), ⟨(aux_lem_9748 o), ⟨(aux_lem_15875 o), ⟨(aux_lem_7772 o), ⟨(aux_lem_19785 o), ⟨(aux_lem_16294 o), ⟨(aux_lem_14353 o), ⟨(aux_lem_28048 o), ⟨(aux_lem_29990 o), ⟨(aux_lem_27592 o), ⟨(aux_lem_15695 o), (aux_lem_32252 o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem aux_lem_15796 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_12433 :=
  aux_sym_6671.aux_sym_5162.Q.aux_lem_22145 (aux_lem_9656 o) (aux_lem_3585 o)
theorem aux_lem_6428 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_6037 :=
  aux_lem_15796 o (aux_lem_33059 o) (aux_lem_7461 o)
theorem aux_lem_8079 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_3696 :=
  aux_sym_6671.aux_sym_4504.aux_sym_8015.aux_lem_21003 (aux_lem_12551 o) (aux_lem_4039 o) (aux_lem_30094 o) (aux_lem_5695 o) (aux_lem_3220 o) (aux_lem_7903 o) (aux_lem_16121 o) (aux_lem_5570 o) (aux_lem_13506 o) (aux_lem_9828 o) aux_sym_4729.AuxNs5718.aux_sym_10496.cn aux_sym_4729.AuxNs5718.aux_sym_10496.ce (aux_lem_25884 o)
theorem aux_lem_14334 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.AuxNs2424.primeComplexDef_10 S :=
  aux_lem_14238 o S (aux_lem_27993 o S) (aux_lem_6428 o) (aux_lem_8079 o)
theorem aux_lem_8029 (_o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_11358 :=
  aux_sym_6671.aux_sym_4504.aux_lem_12455
theorem aux_lem_7540 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_1883 :=
  aux_sym_6671.aux_sym_5162.aux_sym_9049.aux_lem_32995 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_7541 o)
theorem aux_lem_18933 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_8404 :=
  aux_sym_6671.aux_sym_5162.AuxNs4929.aux_lem_2958 (aux_lem_28377 o)
theorem aux_lem_2704 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_2639.mvpolyFinrankComplexDef_2 S :=
  aux_sym_4729.AuxNs5718.aux_sym_10496.aux_sym_8430 S
theorem aux_lem_16745 (o : AuxNs372) : aux_sym_6671.aux_sym_2639.auxDef_11109 :=
  aux_sym_4729.AuxNs5718.aux_sym_10496.aux_sym_7439
theorem aux_lem_33544 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.mvpolyComplexCoeffDef_2 :=
  aux_sym_4729.AuxNs5718.aux_sym_10325.aux_lem_18154 (aux_lem_28024 ‹_›)
theorem aux_lem_24116 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.ringHomComplexCoeffDef_2 :=
  aux_sym_4729.AuxNs5718.aux_sym_10496.aux_sym_5827
theorem aux_lem_3272 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.matrixComplexCoeffDef :=
  aux_sym_4729.AuxNs5718.aux_sym_10325.aux_lem_25888 (aux_lem_29217 ‹_›)
theorem aux_lem_6740 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_5162.matrixFinrankComplexDef S :=
  aux_lem_18933 o S (aux_lem_2704 o S) (aux_lem_16745 o) (aux_lem_14353 o) (aux_lem_14157 o) (aux_lem_19850 o) (aux_lem_24907 o) (aux_lem_11090 o) (aux_lem_33544 o) (aux_lem_29994 o) (aux_lem_24116 o) (aux_lem_3272 o)
theorem aux_lem_10095 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.finrankRingHomSubringDef :=
  aux_sym_4729.AuxNs5718.aux_sym_10325.aux_sym_4255 (aux_lem_24242 ‹_›)
theorem aux_lem_11628 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.intermediateFieldNumberFieldFinrankDef_55 :=
  aux_sym_4729.AuxNs5718.aux_sym_10325.aux_lem_1634 (aux_lem_17512 ‹_›)
theorem aux_lem_15957 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_4504.intermediateFieldNumberFieldFinrankDef_11 S :=
  aux_lem_7540 o S aux_sym_4729.AuxNs5718.aux_sym_10496.gen (aux_lem_7874 o) (aux_lem_5570 o) (aux_lem_28392 o) (aux_lem_29050 o) (aux_lem_7903 o) (aux_lem_15695 o) (aux_lem_5541 o) (aux_lem_27137 o) (aux_lem_24907 o) (aux_lem_12910 o S) (aux_lem_6740 o S) (aux_lem_10095 o) (aux_lem_11628 o)
theorem aux_lem_11580 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_4504.primeDef_28 S :=
  aux_sym_4729.AuxNs5718.aux_sym_10496.hb S
theorem aux_lem_27351 (_o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_3944 :=
  aux_sym_6671.aux_sym_5162.Q.aux_lem_13309
theorem aux_lem_3120 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.complexDef_45 :=
  aux_sym_6671.aux_sym_5162.aux_sym_9049.aux_lem_2963 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_19948 o) (aux_lem_9828 o) (aux_lem_16121 o) (aux_lem_21609 o)
theorem aux_lem_23966 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_11601 :=
  aux_sym_6671.aux_sym_5162.aux_sym_9049.aux_lem_13241 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_21001 o) (aux_lem_20496 o) (aux_lem_5194 o) (aux_lem_13183 o)
theorem aux_lem_2114 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.matrixAlgHomComplexDef_2 :=
  aux_sym_6671.aux_sym_5162.T.aux_lem_16038 (aux_lem_753 o) (aux_lem_20229 o) (aux_lem_9270 o) (aux_lem_29050 o) (aux_lem_7541 o) (aux_lem_5570 o) (aux_lem_7903 o) (aux_lem_14157 o)
theorem aux_lem_1746 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.submoduleDef_78 :=
  aux_lem_23966 o (aux_lem_3220 o) (aux_lem_16121 o) (aux_lem_15695 o) (aux_lem_9270 o) (aux_lem_14157 o) (aux_lem_19850 o) (aux_lem_33059 o) (aux_lem_29738 o) (aux_lem_21609 o) (aux_lem_27410 o) (aux_lem_2114 o) (aux_lem_32572 o) (aux_lem_20524 o)
theorem aux_lem_16623 (o : AuxNs372) : aux_sym_6671.aux_sym_5162.auxDef_3854 :=
  aux_sym_6671.aux_sym_5566.aux_lem_14104 (aux_lem_5570 o) (aux_lem_2162 o)
theorem aux_lem_13676 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.submoduleDef_62 :=
  aux_lem_27351 o (aux_lem_7874 o) (aux_lem_21609 o) (aux_lem_11090 o) (aux_lem_3120 o) (aux_lem_1746 o) (aux_lem_16623 o)
theorem aux_lem_13020 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.primeDef_172 :=
  aux_sym_6671.aux_sym_4504.A.aux_lem_4821 (aux_lem_3220 o) (aux_lem_9828 o) (aux_lem_28048 o) (aux_lem_15349 o) (aux_lem_26820 o) (aux_lem_3134 o) (aux_lem_32252 o) (aux_lem_10812 o)
theorem aux_lem_17902 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.polyCoprimeLogDef_2 :=
  aux_sym_6671.aux_sym_4504.A.aux_lem_7164 (aux_lem_3220 o) (aux_lem_9828 o) (aux_lem_13506 o) (aux_lem_16121 o) (aux_lem_28048 o) (aux_lem_10812 o) (aux_lem_32349 o) (aux_lem_12862 o) aux_sym_4729.AuxNs5718.aux_sym_10496.hd (fun _ => (aux_lem_3581 o))
theorem aux_lem_3229 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.auxDef_1967 :=
  aux_sym_6671.aux_sym_4504.B.aux_lem_807 (aux_lem_15635 o) (aux_lem_10812 o)
theorem aux_lem_15842 (o : AuxNs372) : aux_sym_6671.aux_sym_4504.coprimeDef_25 :=
  aux_sym_6671.aux_sym_4504.aux_sym_8015.aux_lem_33071 (aux_lem_12551 o) (aux_lem_4039 o) (aux_lem_30094 o) (aux_lem_5695 o) (aux_lem_3220 o) (aux_lem_7903 o) (aux_lem_16121 o) (aux_lem_5570 o) (aux_lem_13506 o) (aux_lem_9828 o) aux_sym_4729.AuxNs5718.aux_sym_10496.cn aux_sym_4729.AuxNs5718.aux_sym_10496.aux_sym_6407 (aux_lem_25884 o)
theorem aux_lem_17981 (o : AuxNs372) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_4504.intermediateFieldNumberFieldFinrankDef_62 S :=
  aux_lem_8029 o S (aux_lem_27993 o S) (aux_lem_15957 o S) (aux_lem_11580 o S) (aux_lem_13676 o) (aux_lem_13020 o) (aux_lem_17902 o) (aux_lem_3229 o) (aux_lem_15842 o)
end AuxNs3604
