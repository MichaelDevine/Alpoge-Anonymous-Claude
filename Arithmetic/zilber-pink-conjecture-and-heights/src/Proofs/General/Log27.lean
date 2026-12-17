import Proofs.General.Log26
import Proofs.IntermediateField.IntermediateFieldPadicMatrix2
import Proofs.Polynomial.PolyMatrixFinrank6
import Proofs.IntermediateField.IntermediateFieldPadicMatrix3
import Proofs.Padic.PadicMatrixAlgHomMem
import Proofs.Padic.PadicMatrixSubmoduleEq5
import Proofs.Polynomial.PolyMatrixSubmoduleEq12
import Proofs.Matrix.MatrixSubmoduleLinearMapEq37
import Proofs.Matrix.MatrixLinearMapLocalizationMem
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero12
import Proofs.Matrix.MatrixLinearMapAlgHom5
import Proofs.Padic.PadicPolyMatrixEq6
import Proofs.Matrix.MatrixSubmoduleLinearMap90
import Proofs.Valuation.ValuationIdealRingHom
import Proofs.Galois.GaloisIntermediateFieldNumberFieldSurjective2

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_3199.AuxNs366
open aux_sym_4958

theorem aux_sym_2257 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (red : aux_sym_9078.auxDef_12687) (s1 : aux_sym_9078.AuxNs238) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_9858 : aux_sym_9078.aux_sym_448) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (base : aux_sym_9078.auxDef_369)
    (a1 : aux_sym_9078.auxDef_7294) (a3 : aux_sym_9078.auxDef_798) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_4870 : auxDef_11765)
    (S : aux_sym_10109) : auxDef_12631 S := fun _ _ aux_sym_5923 aux_sym_8463 =>
  have aux_sym_6612 := AuxNs6908.aux_lem_13155 l1
  have r1 := AuxNs6908.aux_lem_21419 l1 aux_sym_10256
  aux_sym_4958.aux_sym_2257 l1 aux_sym_1247 red s1 aux_sym_7098 aux_sym_9858 aux_sym_4813 base a1 aux_sym_3338 c2 f1 aux_sym_4870 r1 (AuxNs6908.aux_lem_30889 (AuxNs6908.aux_sym_2050 l1)) (AuxStruct292.aux_lem_14092 l1 aux_sym_5655 aux_sym_6612 r1) (aux_sym_2197.aux_decl_187 a2 l1 aux_sym_10256 aux_sym_5655 aux_sym_6612 r1)
    (aux_lem_27267 l1 aux_sym_6612 r1 (AuxNs6908.aux_sym_2050 l1)) (AuxNs2759.aux_decl_29 r1 (aux_sym_7296.aux_sym_4978 aux_sym_2206.AuxNs998.aux_decl_456) aux_lem_1152) S (AuxNs2526.aux_sym_4629 a1 a3 aux_sym_8421 aux_sym_5923 aux_sym_8463 r1 S)
theorem all {S : aux_sym_10109} (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (h_step_7280 : aux_sym_9078.aux_sym_3740) (aux_sym_5791 : aux_sym_9078.aux_sym_10759) (h_step_42558 : aux_sym_9078.AuxNs5713) (aux_sym_9088 : aux_sym_9078.AuxNs5361)
    (aux_sym_6849 : aux_sym_9078.aux_sym_11004) (aux_sym_407 : aux_sym_9078.auxDef_9569) (red : aux_sym_9078.auxDef_12687) (s1 : aux_sym_9078.AuxNs238) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_9858 : aux_sym_9078.aux_sym_448) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (base : aux_sym_9078.auxDef_369) (a1 : aux_sym_9078.auxDef_7294)
    (a3 : aux_sym_9078.auxDef_798) (aux_sym_7631 : aux_sym_9078.aux_sym_7375) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (aux_sym_8034 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369)
    (dyn : Lie.matrixDef_135) (aux_sym_10417 : Lie.matrixDef_312) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (c2 : F.aux_sym_2246) (aux_sym_10146 : F.aux_sym_6164) (aux_sym_5923 : auxDef_2904) (aux_sym_4629 : finrankDef_51)
    (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (s0 : aux_sym_2902.linearMapDef_113) (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (m0 : aux_sym_2902.aux_sym_67) (k : aux_sym_2902.K) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (aux_sym_2096 : aux_sym_2902.auxDef_9101) (pc : aux_sym_2902.aux_sym_5976)
    (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_9828 : aux_sym_2902.auxDef_11408) (hk : aux_sym_2902.aux_sym_7685) (aux_sym_6886 : aux_sym_2902.aux_sym_4958) (sk : aux_sym_2902.auxDef_5028) (en : Top.auxDef_407) (aux_sym_1734 : AuxNs5964.auxDef_13856) (sep : AuxNs5964.auxDef_13919) (aux_sym_1524 : AuxNs5964.detNormAevalDef)
    (fin : AuxNs5964.auxDef_5734) (aux_sym_1573 : AuxNs5964.auxDef_1748) (ord : AuxNs5964.auxDef_6686 S) (aux_sym_3308 : aux_sym_3065.mvpolyMatrixRingHomDef_6) (ne : aux_sym_2639.mvpolyMatrixAevalDef) (aux_sym_4826 : aux_sym_3065.auxDef_146) (aux_sym_1457 : E.aux_sym_8136 → aux_sym_3065.auxDef_1838) (h_step_21356 : aux_sym_3065.numberFieldFinrankDef_77)
    (aux_sym_7536 : aux_sym_3065.primeDef_80) (log : aux_sym_2639.auxDef_13449) (h_step_52353 : aux_sym_3065.submoduleComplexFinsetDef_5) (aux_sym_3817 : aux_sym_3065.complexDef_482) (mk : aux_sym_3065.auxDef_1862) (x : aux_sym_2639.Ext S) (rk : aux_sym_2639.primeDef_49 S) (aux_sym_4847 : E.auxDef_9023 S) :
    Top.auxDef_6147 S :=
  aux_sym_6827 a2 l1 aux_sym_1247 aux_sym_3490 h_step_7280 aux_sym_5791 h_step_42558 aux_sym_9088 aux_sym_6849 aux_sym_407 base a1 aux_sym_7631 aux_sym_3338 aux_sym_8034 f1 dyn aux_sym_10417 lv aux_sym_10256 aux_sym_5655 aux_sym_1033 c2 aux_sym_10146 aux_sym_5923 aux_sym_4629 aux_sym_4002 t1 aux_sym_8463 s0 aux_sym_2616 m0 k aux_sym_1771 aux_sym_2096 pc aux_sym_8421 aux_sym_9828 en aux_sym_1734
    sep aux_sym_1524 fin aux_sym_1573 ord aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 log h_step_52353 aux_sym_3817 mk x rk aux_sym_4847
    (aux_sym_2257 a2 l1 aux_sym_1247 red s1 aux_sym_7098 aux_sym_9858 aux_sym_4813 base a1 a3 aux_sym_3338 aux_sym_8034 f1 aux_sym_10256 aux_sym_5655 aux_sym_8421 (aux_sym_2902.AuxNs2056.aux_lem_10085 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 s0 sk aux_sym_6886) S)
    (aux_sym_9917.gen l1 aux_sym_1247 base a1 aux_sym_3338 aux_sym_8034 f1 aux_sym_10256 aux_sym_5655 aux_sym_8463 hk aux_sym_6886 sk fin S)

end aux_sym_6671.aux_sym_3199.AuxNs366
