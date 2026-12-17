import Proofs.General.AuxLemmas326
import Proofs.MvPolynomial.MvpolyIdealAlgHomEq
import Proofs.MvPolynomial.MvpolyIdealRingHom13
import Proofs.MvPolynomial.MvpolyIdealRingHomIff2
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleEq3
import Proofs.Submodule.SubmoduleLinearMapIdeal
import Proofs.MvPolynomial.MvpolyPolySubmoduleMem4
import Proofs.MvPolynomial.MvpolyIdealRingHomNeZero2
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEq
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleMem
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankIff
import Proofs.Measure.MeasurableMeasureMvpolyIff
import Proofs.General.AuxLemmas564
import Proofs.MvPolynomial.MvpolyComplexOption3
import Proofs.MvPolynomial.MvpolyFilterEval
import Proofs.MvPolynomial.MvpolyIdealRingHom29
import Proofs.IntermediateField.IntermediateFieldRingHomEventuallyIff
import Proofs.MvPolynomial.MvpolyComputableOption
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq4
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom6
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule14
import Proofs.MvPolynomial.MvpolyComplexComputableIff
import Proofs.Complex.ComplexLogComputable
import Proofs.MvPolynomial.MvpolyRingHomAlgHom14
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom13
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule4
import Proofs.General.AuxLemmas310
import Proofs.Matrix.MatrixMod5
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal12
import Proofs.MvPolynomial.Mvpoly24
import Proofs.General.AuxLemmas545
import Proofs.MvPolynomial.MvpolyFinsetCard4
import Proofs.General.AuxLemmas623
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleIff5
import Proofs.IntermediateField.IntermediateFieldMvpolyComputable2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly16
set_option autoImplicit false
namespace AuxNs2186.Top
theorem aux_lem_14490 : aux_sym_10601.A.aux_sym_3208 := (aux_sym_10601.MeasurableMeasureNs88.MeasurableMeasureNs.aux_sym_9338)
theorem aux_lem_9870 : aux_sym_10601.A.AuxNs3028 := (aux_sym_10601.MvpolyIdealNs16.aux_sym_94 (aux_lem_14490))
theorem aux_lem_27833 : aux_sym_4970.AuxNs378.auxDef_5456 := (aux_sym_4970.AuxNs2988.aux_lem_306)
theorem aux_lem_8426 : aux_sym_4970.AuxNs4361 := (aux_sym_4970.AuxNs6692.aux_sym_23)
theorem aux_lem_10164 : aux_sym_10601.V.auxDef_11668 := (aux_sym_10601.V.aux_sym_216)
theorem aux_lem_28379 : aux_sym_10601.aux_sym_7528.idealComplexFrequentlyDef := (aux_sym_10601.MvpolyIdealNs7.aux_lem_28201 (aux_lem_14490) (aux_lem_10164))
theorem aux_lem_13027 : aux_sym_4970.complexEvalDef_4 := (aux_sym_4970.AuxNs4226.aux_sym_9101 (aux_lem_14490) (aux_lem_8426) (aux_lem_28379))
theorem aux_lem_30887 : aux_sym_10601.A.auxDef_13186 := (aux_sym_10601.AuxNs4710.aux_lem_15115)
theorem aux_lem_2359 : aux_sym_10601.A.auxDef_9379 := (aux_sym_10601.AuxNs4710.aux_decl_809)
theorem aux_lem_25328 : aux_sym_10601.A.aux_sym_8611 := (aux_sym_10601.MvpolyPolyNs13.aux_sym_6 (aux_lem_14490))
theorem aux_lem_13079 : aux_sym_10601.A.auxDef_14215 := (aux_sym_10601.IntermediateFieldMvpolyNs11.aux_sym_6058.aux_lem_5631)
theorem aux_lem_15749 : aux_sym_10601.A.intermediateFieldComplexAevalDef := (aux_sym_10601.IntermediateFieldMvpolyNs25.aux_lem_31975 (aux_lem_2359))
theorem aux_lem_13557 : aux_sym_10601.A.auxDef_10264 := ((aux_lem_13079) (aux_lem_2359) (aux_lem_15749))
theorem aux_lem_23915 : aux_sym_10601.A.auxDef_6093 := (aux_sym_10601.IntermediateFieldMvpolyNs48.V.aux_sym_1416 (aux_lem_2359) (aux_lem_13557))
theorem aux_lem_29118 : aux_sym_10601.A.auxDef_4962 := ((aux_lem_30887) (aux_lem_2359) (aux_lem_25328) (aux_lem_23915))
theorem aux_lem_28713 : aux_sym_4970.idealComplexEventuallyDef_2 := (aux_sym_4970.AuxNs6745.aux_sym_1460 (aux_lem_14490) (aux_lem_9870) (aux_lem_29118))
theorem aux_lem_10639 : AuxNs2186.auxDef_13312 := AuxNs2186.AuxNs4716.aux_sym_1776 aux_lem_21284
theorem aux_lem_19201 (cert : aux_sym_4033.aux_sym_7037.numberFieldFinrankLogDef_19) : AuxNs2186.aux_sym_9037 := AuxNs2186.AuxNs4716.aux_lem_127 aux_sym_4033.aux_sym_7037.aux_lem_28129 aux_sym_4033.aux_sym_7037.aux_lem_5751 cert aux_lem_21284
theorem aux_lem_24565 : AuxNs2186.aux_sym_2594 := AuxNs2186.AuxNs5219.aux_decl_322 aux_sym_9017.Top.aux_lem_14536 (aux_sym_4033.aux_sym_7037.aux_lem_26087 aux_sym_4033.aux_sym_7037.aux_lem_5751) (aux_sym_4033.aux_sym_7037.aux_lem_21295 aux_sym_4033.aux_sym_7037.aux_lem_5751)
theorem aux_lem_8024 : AuxNs2186.intermediateFieldSubmoduleDef_3 := AuxNs2186.AuxNs2027.aux_sym_8445 aux_lem_18514 aux_lem_24565 aux_sym_9017.Top.aux_lem_796 aux_sym_9017.Top.aux_lem_6469 aux_sym_9017.Top.aux_lem_9649 aux_sym_9017.Top.aux_lem_29535
theorem aux_lem_21525 : AuxNs2186.aux_sym_3882 := AuxNs2186.AuxNs2720.aux_decl_38 aux_sym_9017.Top.aux_lem_1220 aux_sym_9017.Top.aux_lem_2246 aux_lem_10639 aux_lem_8024 aux_lem_23306 aux_lem_23483 aux_lem_28632
theorem aux_lem_29166 : AuxNs2186.complexComputableDef := AuxNs2186.AuxNs1925.aux_sym_7471 aux_sym_4033.aux_sym_7037.aux_lem_30759
theorem aux_lem_27296 : AuxNs2186.auxDef_13119 := AuxNs2186.AuxNs1925.of_log_lem_12 aux_sym_4033.aux_sym_7037.aux_lem_15626 aux_sym_4033.aux_sym_7037.aux_lem_30759 aux_sym_4033.aux_sym_7037.aux_lem_16918 aux_lem_29166
theorem aux_lem_11686 (cert : aux_sym_4033.aux_sym_7037.numberFieldFinrankLogDef_19) : AuxNs2186.auxDef_12220 := AuxNs2186.AuxNs907.snd aux_lem_16651 aux_lem_18514 (aux_lem_19201 cert) aux_lem_10639 aux_lem_23483 aux_lem_21543
theorem aux_lem_29495 : AuxNs2186.ringHomComplexDef_38 := AuxNs2186.AuxNs5290.aux_sym_5995 aux_lem_16699
theorem aux_lem_7086 : AuxNs2186.auxDef_6280 := AuxNs2186.AuxNs907.top
theorem aux_lem_30404 : AuxNs2186.auxDef_8773 := AuxNs2186.AuxNs5219.aux_sym_10990 aux_lem_21053 aux_lem_7819 aux_lem_15464 aux_sym_9017.Top.aux_lem_1220 aux_sym_9017.Top.aux_lem_7810 aux_sym_4033.aux_sym_7037.aux_lem_5751
theorem aux_lem_30071 : AuxNs2186.mvpolyEvalDef_33 := AuxNs2186.AuxNs2720.aux_sym_3988 aux_sym_9017.Top.aux_lem_1220
theorem aux_lem_999 : AuxNs2186.auxDef_10081 := AuxNs2186.AuxNs2488.aux_sym_5928 aux_sym_4033.aux_sym_7037.aux_lem_28129
theorem aux_lem_1509 : AuxNs2186.auxDef_9742 := AuxNs2186.AuxNs2720.aux_lem_11424 aux_lem_9870 aux_sym_4033.aux_sym_7037.aux_lem_30759 aux_sym_4033.aux_sym_7037.aux_lem_15626 aux_lem_27833 aux_lem_13027 aux_lem_28713
theorem aux_lem_25246 : AuxNs2186.auxDef_10413 := AuxNs2186.AuxNs3097.aux_lem_22729
theorem aux_lem_28562 : AuxNs2186.auxDef_7005 := AuxNs2186.AuxNs2720.aux_lem_14984
theorem aux_lem_16627 : AuxNs2186.auxDef_5321 := AuxNs2186.AuxNs2015.aux_lem_1923 aux_sym_4033.aux_sym_7037.aux_lem_28129
theorem aux_lem_5074 : AuxNs2186.auxDef_1820 := AuxNs2186.AuxNs5783.aux_lem_246 aux_sym_9017.Top.aux_lem_1220 aux_sym_4033.aux_sym_7037.aux_lem_28129 aux_lem_21053 aux_lem_7819 aux_lem_32189
theorem aux_lem_11288 : AuxNs2186.auxDef_11075 := AuxNs2186.AuxNs2934.aux_sym_8229
theorem aux_lem_19265 : AuxNs2186.auxDef_12649 := AuxNs2186.AuxNs1502.aux_sym_8025 aux_sym_9017.Top.aux_lem_1220 aux_sym_9017.Top.aux_lem_7714 aux_sym_9017.Top.aux_lem_19714 aux_sym_9017.Top.aux_lem_15181
theorem aux_lem_5890 : AuxNs2186.auxDef_10406 := aux_lem_28562 (aux_lem_25246 aux_lem_1509)
theorem aux_decl_351 (cert : aux_sym_4033.aux_sym_7037.numberFieldFinrankLogDef_19) : AuxNs2186.AuxNs305 ∧ AuxNs2186.auxDef_8430 :=
  have m := AuxNs2186.aux_decl_21 aux_lem_30404 aux_lem_21525 aux_lem_27296 (aux_lem_11686 cert) aux_lem_29495 aux_lem_7086 aux_lem_30071 aux_lem_5890 aux_lem_999
  ⟨m, AuxNs2186.aux_sym_1678 m.1 aux_lem_5890 aux_lem_16627 aux_lem_5074 aux_lem_11288 aux_lem_31594 aux_sym_9017.Top.aux_decl_408 aux_lem_19265⟩
end AuxNs2186.Top
