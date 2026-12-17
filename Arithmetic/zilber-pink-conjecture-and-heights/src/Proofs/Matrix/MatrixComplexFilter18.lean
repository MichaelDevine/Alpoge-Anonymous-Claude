import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero14
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero19
import Proofs.MvPolynomial.MvpolyPolyMatrix256
import Proofs.MvPolynomial.MvpolyPolyMatrix188
import Proofs.MvPolynomial.MvpolyMatrixSubgroup12
import Proofs.Convex.ConvexMvpolyMatrix9
import Proofs.Analytic.ComplexAnalyticNhds2
import Proofs.Topology.ComplexNhdsFilter4
import Proofs.MvPolynomial.MvpolyPolyMatrixEq99
import Proofs.MvPolynomial.MvpolyPolyMatrixEq101
import Proofs.Matrix.MatrixDetComplex65
import Proofs.MvPolynomial.MvpolyPolyMatrix252
import Proofs.MvPolynomial.MvpolyPolyMatrix171
import Proofs.Matrix.MatrixDetSubmodule60
import Proofs.Matrix.MatrixFinrankSubmodule52
import Proofs.MvPolynomial.MvpolyMatrixSubgroup10
import Proofs.MvPolynomial.MvpolyPolyMatrix179
import Proofs.MvPolynomial.MvpolyPolyLinearMapEq
import Proofs.MvPolynomial.MvpolyPolyComplex9
import Proofs.Analytic.ComplexAnalyticDerivEq2
import Proofs.Matrix.MatrixDetTrace
import Proofs.MvPolynomial.MvpolyPolySubmodule13
import Proofs.Matrix.MatrixComplexAnalytic4
import Proofs.Matrix.MatrixDetComplexEq7
import Proofs.MvPolynomial.MvpolyMatrixDet91
import Proofs.Matrix.MatrixSubmoduleLinIndep6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq3
import Proofs.Convex.ConvexMatrixDetEq
import Proofs.Matrix.MatrixDetTraceEqZero
import Proofs.Matrix.MatrixDetTrace9
import Proofs.Matrix.MatrixComplexAnalytic6
import Proofs.Matrix.MatrixDetSubmoduleInjective
import Proofs.MvPolynomial.MvpolyPolyMatrix63
import Proofs.MvPolynomial.MvpolyPolyMatrix40
import Proofs.MvPolynomial.MvpolyPolyMatrixEq40
import Proofs.MvPolynomial.MvpolyPolyMatrix61
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero4
import Proofs.Derivation.DerivationMvpolyPolyEq9
import Proofs.MvPolynomial.MvpolyPolyIdeal2
import Proofs.MvPolynomial.MvpolyPolyRingHom7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

theorem aux_lem_18512 : complexAnalyticDef_5 := aux_sym_4079 
theorem aux_lem_26633 : AuxNs195 := aux_sym_9078.aux_sym_5475.aux_lem_7285 
theorem aux_lem_1818 : complexAnalyticDerivDef_5 := aux_sym_9078.aux_sym_5475.aux_lem_15424 
theorem aux_lem_18584 : auxDef_13623 := aux_lem_33077 aux_lem_26633 aux_lem_1818
theorem aux_lem_3445 : mvpolyComplexEventuallyDef_6 := aux_lem_5071 
theorem aux_lem_8626 : mvpolyComplexDistDef_2 := aux_lem_22425 aux_lem_18584 aux_lem_3445
theorem aux_lem_8134 : AuxNs335 := aux_lem_17509 aux_lem_18512 aux_lem_18584 aux_lem_8626
theorem aux_lem_2582 : auxDef_11752 := aux_lem_30511 aux_lem_18512
theorem aux_lem_18627 : aux_sym_3759 := aux_sym_9078.aux_sym_5475.R.aux_lem_28841 
theorem aux_lem_4231 : aux_sym_10678 := aux_sym_9078.aux_sym_5475.aux_lem_28231 
theorem aux_lem_6516 : mvpolyPolyComplexDef_6 := aux_sym_9078.aux_sym_5475.aux_lem_1460 aux_lem_1818
theorem aux_lem_31244 : mvpolyPolyComplexDef_13 := aux_sym_9078.aux_sym_5475.aux_lem_32061 aux_lem_18627
theorem aux_lem_2800 : mvpolyPolyComplexDef_3 := aux_sym_9078.aux_sym_5475.aux_lem_14438 
theorem aux_lem_14383 : aux_sym_7669 := aux_sym_9078.aux_sym_5475.aux_lem_14707 aux_lem_18627 aux_lem_2800
theorem aux_lem_28042 : complexDerivDef_4 := aux_lem_31029 aux_lem_18627 aux_lem_4231 aux_lem_6516 aux_lem_31244 aux_lem_14383
theorem aux_lem_2309 : aux_sym_4540 := aux_sym_9078.aux_sym_5475.aux_lem_19748 
theorem aux_lem_27736 : aux_sym_9513 := aux_sym_9078.aux_sym_5475.aux_lem_30843 aux_lem_2309
theorem aux_lem_13288 : aux_sym_10289 := aux_lem_2312 aux_lem_2309 aux_lem_27736 aux_lem_18627 aux_lem_6516 aux_lem_31244 aux_lem_14383
theorem aux_lem_9586 : complexDef_319 := aux_sym_9078.aux_sym_5475.aux_lem_9571 aux_lem_2309 aux_lem_27736
theorem aux_lem_29404 : complexDef_247 := aux_sym_9078.aux_sym_5475.aux_lem_28168 aux_lem_2309 aux_lem_18627 aux_lem_4231
theorem aux_sym_3649 : aux_sym_9577 := aux_sym_9078.aux_sym_5475.aux_lem_18587 
theorem aux_lem_5051 : complexDef_580 := aux_sym_9078.aux_sym_5475.aux_lem_18601 aux_sym_3649
theorem aux_lem_33236 : aux_sym_10729 := aux_sym_9078.aux_sym_5475.aux_lem_26989 aux_lem_18627 aux_lem_4231 aux_lem_9586 aux_lem_29404 aux_lem_5051
theorem aux_lem_25159 : aux_sym_7296 := aux_sym_9078.aux_sym_5475.aux_lem_15076 aux_lem_2309 aux_lem_27736 aux_sym_3649 aux_lem_9586
theorem aux_lem_29156 : complexDef_538 := aux_lem_25446 aux_lem_2309
theorem aux_lem_18454 : complexSumDef_40 := aux_lem_21373 
theorem aux_lem_30219 : auxDef_14008 := H.aux_lem_29322 aux_lem_18512
theorem aux_lem_17707 : AuxNs475 := aux_lem_14441 aux_lem_2309 aux_lem_30219
theorem aux_lem_27936 : auxDef_11668 := aux_lem_30624 aux_lem_8134 aux_lem_2582 aux_lem_28042 aux_lem_13288 aux_lem_33236 aux_lem_25159 aux_lem_29156 aux_lem_18454 aux_lem_17707
theorem aux_lem_24130 : complexFinsetDef_20 := aux_sym_9078.aux_sym_5475.aux_lem_10281 
theorem aux_lem_7087 : aux_sym_5841 := aux_lem_12778 aux_lem_4231 aux_lem_6516 aux_lem_31244 aux_lem_24130
theorem aux_lem_8864 : complexDef_286 := aux_lem_23976 aux_lem_26633 aux_lem_4231 aux_lem_2800
theorem aux_lem_1459 : complexDef_340 := aux_lem_9021 aux_lem_2309 aux_lem_1818
theorem aux_lem_29764 : aux_sym_5369 := aux_sym_9078.aux_sym_5475.aux_lem_5105 
theorem aux_lem_686 : mvpolyComplexEvalDef_10 := aux_sym_9078.aux_sym_5475.aux_lem_17883 
theorem aux_lem_29218 : aux_sym_10335 := aux_lem_32883 aux_lem_686 aux_lem_8626
theorem aux_lem_8461 : aux_sym_4354 := aux_sym_9078.aux_sym_5475.R.aux_lem_18222 
theorem aux_lem_13485 (fill : aux_sym_9078.mvpolyIdealComplexDef_48) : aux_sym_4995 := aux_lem_31080 fill aux_lem_8461
theorem aux_lem_1471 (fill : aux_sym_9078.mvpolyIdealComplexDef_48) : mvpolyIdealSubgroupDef := aux_lem_19376 aux_lem_24130 aux_lem_2800 aux_lem_8134 aux_lem_2582 aux_lem_30219 aux_lem_29764 aux_lem_29218 (aux_lem_13485 fill)
theorem aux_lem_18869 : mvpolySubgroupComplexDef_6 := aux_lem_8750 aux_lem_30219
theorem aux_lem_21123 : auxDef_1825 := H.aux_lem_19551 aux_lem_686
theorem aux_lem_10936 : normDef_35 := aux_sym_9078.aux_sym_5475.aux_lem_13903 
theorem aux_lem_17989 : AuxNs452 := aux_sym_9078.aux_sym_5475.aux_lem_30427 aux_lem_10936
theorem aux_lem_33055 : mvpolySubgroupComplexDef_12 := H.aux_lem_19336 aux_lem_18512
theorem aux_lem_9559 : mvpolySubgroupComplexDef_14 := H.aux_lem_27338 aux_lem_18512 aux_lem_33055
theorem aux_lem_13803 : mvpolySubgroupComplexDef_21 := P.aux_lem_11821 aux_lem_18512 aux_lem_9559
theorem aux_lem_31398 : mvpolySubgroupComplexDef_22 := P.aux_sym_7886 aux_lem_21123 aux_lem_30219 aux_lem_17989 aux_lem_13803
theorem aux_lem_8474 : aux_sym_10454 := aux_lem_15171 aux_lem_30219
theorem aux_lem_4496 : matrixTraceDef_5 := aux_sym_9078.aux_sym_5475.aux_lem_16220 
theorem aux_lem_15555 : AuxNs249 := aux_sym_9078.aux_sym_5475.aux_lem_31613 aux_lem_2309 aux_lem_27736 aux_lem_4496
theorem aux_lem_33239 : auxDef_14145 := aux_sym_9078.aux_sym_5475.aux_lem_29597 
theorem aux_lem_19009 : complexDerivNormDef_19 := aux_sym_9078.aux_sym_5475.aux_lem_10218 
end aux_sym_6671.aux_sym_298
