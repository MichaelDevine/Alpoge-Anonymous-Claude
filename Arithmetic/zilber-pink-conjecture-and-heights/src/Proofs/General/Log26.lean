import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe5
import Proofs.Matrix.MatrixDetTraceLe11
import Proofs.Padic.PadicMatrixDetEqZero2
import Proofs.IntermediateField.IntermediateFieldValuationPadicEq
import Proofs.Matrix.MatrixDetSubmoduleEq34
import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem4
import Proofs.Polynomial.PolyMatrixTrace5
import Proofs.Matrix.MatrixFinrankSubmodule31
import Proofs.Valuation.ValuationPolyMatrix6
import Proofs.Padic.PadicPolyMatrix7
import Proofs.Finrank.FinrankMod8
import Proofs.Polynomial.PolyMatrixFinrankEqZero2
import Proofs.MvPolynomial.MvpolyMatrixDet235
import Proofs.Submodule.SubmoduleLinearMapFinset5
import Proofs.Valuation.ValuationPadicIdealLt
import Proofs.Matrix.MatrixDetTraceEq28
import Proofs.General.AuxLemmas1514
import Proofs.Polynomial.PolyMatrixLinearMapEq2
import Proofs.General.AuxLemmas1685

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_3199.AuxNs366

theorem aux_decl_371 (dyn : Lie.matrixDef_135) (aux_sym_10417 : Lie.matrixDef_312) (aux_sym_5355 : Lie.auxDef_229) : auxDef_10044 := W.aux_lem_9585 aux_lem_13809 (X.aux_lem_16084 W.aux_sym_4088 W.aux_sym_5610 dyn aux_sym_10417 aux_sym_5355)
theorem aux_sym_6827 {S : aux_sym_10109} (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (h_step_7280 : aux_sym_9078.aux_sym_3740) (aux_sym_5791 : aux_sym_9078.aux_sym_10759) (h_step_42558 : aux_sym_9078.AuxNs5713) (aux_sym_9088 : aux_sym_9078.AuxNs5361)
    (aux_sym_6849 : aux_sym_9078.aux_sym_11004) (aux_sym_407 : aux_sym_9078.auxDef_9569) (base : aux_sym_9078.auxDef_369) (a1 : aux_sym_9078.auxDef_7294) (aux_sym_7631 : aux_sym_9078.aux_sym_7375) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (aux_sym_8034 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369)
    (dyn : Lie.matrixDef_135) (aux_sym_10417 : Lie.matrixDef_312) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (c2 : F.aux_sym_2246) (aux_sym_10146 : F.aux_sym_6164) (aux_sym_5923 : auxDef_2904) (aux_sym_4629 : finrankDef_51)
    (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (s0 : aux_sym_2902.linearMapDef_113) (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (m0 : aux_sym_2902.aux_sym_67) (k : aux_sym_2902.K) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (aux_sym_2096 : aux_sym_2902.auxDef_9101) (pc : aux_sym_2902.aux_sym_5976)
    (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_9828 : aux_sym_2902.auxDef_11408) (en : Top.auxDef_407) (aux_sym_1734 : AuxNs5964.auxDef_13856) (sep : AuxNs5964.auxDef_13919) (aux_sym_1524 : AuxNs5964.detNormAevalDef) (fin : AuxNs5964.auxDef_5734) (aux_sym_1573 : AuxNs5964.auxDef_1748) (ord : AuxNs5964.auxDef_6686 S)
    (aux_sym_3308 : aux_sym_3065.mvpolyMatrixRingHomDef_6) (ne : aux_sym_2639.mvpolyMatrixAevalDef) (aux_sym_4826 : aux_sym_3065.auxDef_146) (aux_sym_1457 : E.aux_sym_8136 → aux_sym_3065.auxDef_1838) (h_step_21356 : aux_sym_3065.numberFieldFinrankDef_77) (aux_sym_7536 : aux_sym_3065.primeDef_80) (log : aux_sym_2639.auxDef_13449) (h_step_52353 : aux_sym_3065.submoduleComplexFinsetDef_5)
    (aux_sym_3817 : aux_sym_3065.complexDef_482) (mk : aux_sym_3065.auxDef_1862) (x : aux_sym_2639.Ext S) (rk : aux_sym_2639.primeDef_49 S) (aux_sym_4847 : E.auxDef_9023 S) (aux_sym_2257 : auxDef_12631 S) (gen : auxDef_701 S) : Top.auxDef_6147 S :=
  aux_sym_1065.of_log_lem_10 aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x a2 log h_step_52353 aux_sym_3817 mk W.aux_sym_4088 W.aux_lem_31245 (aux_decl_371 dyn aux_sym_10417 x.lie.2.2.1) aux_lem_10590 aux_lem_21801 (W.aux_sym_10752 aux_sym_9640.aux_lem_28417) aux_lem_1152
    (AuxNs176.aux_sym_39 a2) (aux_sym_4958.aux_lem_29 W.aux_sym_4088 a2 aux_sym_10256 aux_sym_5655) (aux_sym_4958.aux_decl_369 l1 aux_sym_1247 aux_sym_3490 h_step_7280 aux_sym_5791 h_step_42558 aux_sym_9088 aux_sym_6849 aux_sym_407 base a1 aux_sym_7631 aux_sym_3338 aux_sym_8034 f1) aux_sym_5923 aux_sym_8463 aux_sym_4629 aux_sym_4002 t1 en s0
    (A.aux_sym_5006 aux_lem_10590 aux_lem_1152 aux_sym_8421 aux_sym_1734 sep aux_sym_1524 fin S ord) rk aux_sym_4847 aux_sym_2257
    (aux_sym_6671.aux_sym_3199.aux_sym_8546.aux_sym_5907 aux_lem_1152 lv aux_sym_10256 aux_sym_5655 aux_sym_1033 c2 aux_sym_10146 aux_sym_2616 m0 k aux_sym_1771 aux_sym_2096 pc aux_sym_8421 aux_sym_9828 sep aux_sym_1524 fin aux_sym_1573 S) gen (aux_sym_789.aux_lem_2981 S) (aux_lem_29136 S)
    (Ab.aux_sym_10957 l1 aux_sym_1247 base a1 aux_sym_3338 aux_sym_8034 f1 aux_sym_10256 aux_sym_5655 t1 S) (aux_lem_27984 S)

end aux_sym_6671.aux_sym_3199.AuxNs366
