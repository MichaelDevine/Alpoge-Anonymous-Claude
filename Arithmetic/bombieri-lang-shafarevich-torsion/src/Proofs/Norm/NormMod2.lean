import Proofs.Matrix.MatrixFinrankLinearMapEq
import Proofs.Topology.ComplexTendstoEventuallyNe
import Proofs.Norm.ComplexNormEnnrealLe
import Proofs.Norm.ComplexNormEnnrealEq
import Proofs.Topology.ComplexEventuallyNhdsEq
import Proofs.Submodule.SubmoduleIdealSubringEq
import Proofs.Complex.ComplexEnnrealNnreal
import Proofs.Matrix.MatrixDetFinrankExists2
import Proofs.MvPolynomial.MvpolyPolyIdealNeZero4
import Proofs.LinearMap.LinearMapComplexAnalytic3
import Proofs.LinearMap.LinearMapComplexAnalyticExists
import Proofs.Topology.TendstoEventuallyFilterNeZero
import Proofs.MvPolynomial.MvpolyPolyMatrix52
import Proofs.LinearMap.LinearMapComplexAnalytic
import Proofs.Matrix.MatrixDetFinrank
import Proofs.MvPolynomial.MvpolyLinearMapRingHom
import Proofs.Polynomial.PolyLinearMapComplex3
import Proofs.MvPolynomial.MvpolyMatrixDet89
import Proofs.Matrix.MatrixDetComplex26
import Proofs.Matrix.MatrixDetFinrankExists
import Proofs.MvPolynomial.MvpolyComplexEventuallyNonempty
import Proofs.Scheme.SchemeMvpolySubmoduleEq
import Proofs.LinearMap.LinearMapComplexAnalyticEq
import Proofs.Matrix.MatrixDetFinrankEq2
import Proofs.Scheme.SchemeMvpolyPoly2
import Proofs.MvPolynomial.MvpolyLinearMapRingHom4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.aux_sym_214

theorem aux_lem_18022 : aux_sym_2662.F.mvpolyComplexDerivDef_5 := by
  have aux_sym_498 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_29408
  have aux_sym_4234 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_6677
  have aux_sym_10191 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_6759
  have aux_sym_5769 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_33060
  have h_step_33152 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_9963
  have h_step_27774 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_25715
  have h_step_6818 := aux_sym_2662.B.ComplexTendstoNs.aux_lem_18094
  have aux_sym_6995 := aux_sym_2662.B.ComplexNormNs2.aux_lem_25623
  have aux_sym_8371 := aux_sym_2662.B.ComplexNormNs2.aux_lem_21373
  have h_step_1493 := aux_sym_2662.B.ComplexNormNs2.aux_lem_10764
  have h_step_31291 := aux_sym_2662.B.ComplexNormNs.aux_lem_24001
  have aux_sym_9087 := aux_sym_2662.B.ComplexEventuallyNs3.aux_lem_16185
  have h_step_54153 := aux_sym_2662.B.ComplexEventuallyNs3.aux_lem_20503
  have h_step_6105 := aux_sym_2662.B.ComplexEventuallyNs3.aux_lem_29747
  have h_step_23641 := aux_sym_2662.B.SubmoduleIdealNs6.aux_lem_20261 aux_sym_498 aux_sym_4234 aux_sym_10191 aux_sym_9087
  have h_step_21981 := aux_sym_2662.B.SubmoduleIdealNs6.aux_lem_10106 aux_sym_498 aux_sym_4234 aux_sym_10191 aux_sym_9087
  have aux_sym_3940 := aux_sym_2662.B.SubmoduleIdealNs6.aux_lem_9993 aux_sym_498 aux_sym_4234 aux_sym_10191 aux_sym_8371 h_step_23641 h_step_21981
  have h_step_40029 := aux_sym_2662.B.aux_lem_13430
  have h_step_9850 := aux_sym_2662.B.MatrixDetNs55.aux_lem_30937
  have aux_sym_1126 := aux_sym_2662.B.AuxNs95.aux_lem_14430
  obtain ⟨aux_sym_1135, aux_sym_860, aux_sym_8814, h_step_26875, -⟩ := aux_sym_2662.B.aux_lem_1730 aux_sym_498 aux_sym_4234 aux_sym_10191 aux_sym_5769 h_step_33152 h_step_27774 h_step_6818 aux_sym_6995 aux_sym_8371 h_step_1493 h_step_31291
    aux_sym_9087 h_step_54153 h_step_6105 h_step_23641 h_step_21981 aux_sym_3940 h_step_40029 h_step_9850 aux_sym_1126
  have h_step_22922 : aux_sym_2662.F.auxDef_10371 := ⟨aux_sym_1135, aux_sym_860, aux_sym_8814, h_step_26875⟩
  have pf := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_7374
  have pc := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_29290
  have h_step_10873 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_16976
  have h_step_39516 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_12838
  have h_step_1040 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_11176
  have h_step_52134 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_31197
  have h_step_42927 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_3563
  have h_step_41707 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_20036
  have h_step_3488 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_14981
  have h_step_21141 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_4058
  have h_step_44563 := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_20241
  have h_step_41923 := aux_sym_2662.F.LinearMapComplexNs2.aux_lem_24073
  have h_step_13072 := aux_sym_2662.F.LinearMapComplexNs2.aux_lem_22050
  have h_step_47388 := aux_sym_2662.F.LinearMapComplexNs2.aux_lem_27964
  have h_step_369 := aux_sym_2662.F.LinearMapComplexNs2.aux_lem_25518
  have h_step_29816 := aux_sym_2662.F.LinearMapComplexNs2.aux_lem_14090
  have h_step_10724 := aux_sym_2662.F.aux_lem_24374
  have f2 := aux_sym_2662.F.aux_lem_18222
  have h_step_7329 := aux_sym_2662.F.MvpolyPolyNs21.aux_lem_32228 aux_sym_1135
  have h_step_11872 := aux_sym_2662.F.MvpolyPolyNs21.aux_lem_11614 aux_sym_1135
  have norm : aux_sym_2662.F.auxDef_12942 := aux_sym_2662.F.aux_lem_11063 f2 h_step_10873 h_step_42927 h_step_44563 pf
  have aux_sym_3748 := aux_sym_2662.F.LinearMapComplexNs5.aux_lem_18261 f2 h_step_7329 h_step_11872 norm h_step_22922
  have ga := aux_sym_2662.F.aux_lem_22410
  have gb := aux_sym_2662.F.aux_lem_7768
  have aux_sym_1247 := aux_sym_2662.F.MvpolyLinearMapNs.aux_lem_19613 h_step_7329
  have h_step_42127 := aux_sym_2662.F.PolyLinearMapNs2.aux_decl_919 h_step_11872
  have h_step_21988 := aux_sym_2662.F.PolyLinearMapNs2.aux_lem_9006 h_step_11872
  have aux_sym_8097 := aux_sym_2662.F.aux_lem_1730 h_step_22922 pf pc h_step_10873 h_step_39516 h_step_1040 h_step_52134 h_step_42927 h_step_41707 h_step_3488 h_step_21141
    h_step_41923 h_step_13072 h_step_47388 h_step_369 h_step_29816 h_step_10724 aux_sym_3748 ga gb aux_sym_1247 h_step_42127 h_step_21988
  exact aux_sym_8097

end aux_sym_2662.aux_sym_214
