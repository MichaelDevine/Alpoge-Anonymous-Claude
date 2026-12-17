import Proofs.Matrix.MatrixLinearMapRingHomExists
import Proofs.MvPolynomial.MvpolyPolyMatrixEq65
import Proofs.Norm.ComplexNormEq3
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomEq2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq80
import Proofs.MvPolynomial.MvpolyPolyMatrix251
import Proofs.Matrix.MatrixSubmoduleLinIndepLe
import Proofs.Matrix.MatrixDetSubring6
import Proofs.Matrix.MatrixTraceSubmoduleLe6
import Proofs.MvPolynomial.MvpolyMatrixSubgroupLe
import Proofs.Matrix.MatrixSubmoduleSubgroupEq5
import Proofs.General.AuxLemmas1467
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero6
import Proofs.MvPolynomial.MvpolyMatrixLinearMapLe2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq33
import Proofs.MvPolynomial.MvpolyMatrixDet203
import Proofs.Topology.ComplexEventuallyNhdsEq2
import Proofs.General.AuxLemmas1472

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445.AuxNs366
open aux_sym_6671
structure aux_sym_6941 : Prop where
  (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_6886 : aux_sym_10665.aux_sym_4958) (aux_sym_5314 : aux_sym_10665.AuxNs317.complexTendstoEventuallyDef_2) (bp : aux_sym_10665.auxDef_6114) (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (aux_sym_10091 : aux_sym_10665.auxDef_9742) (aux_sym_3836 : aux_sym_10665.AuxNs317.auxDef_7998)
  (ch : aux_sym_6671.N.aux_sym_8136) (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_10578 : Z.AuxNs3713) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_4870 : aux_sym_9078.F.auxDef_11238)
  (lv : aux_sym_6671.F.aux_sym_3085) (c2 : aux_sym_6671.F.aux_sym_2246) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_5655 : aux_sym_6671.F.AuxNs5713) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_7538 : aux_sym_6671.F.auxDef_3095)
  (aux_sym_10261 : auxDef_369) (aux_sym_3555 : aux_sym_6671.auxDef_12687) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2) (nu : AuxStruct23.AuxNs1720) (aux_sym_9982 : AuxStruct23.auxDef_13616)
  (aux_sym_6806 : aux_sym_10278.aux_sym_8323) (tr : aux_sym_10278.aux_sym_10769) (gp : aux_sym_10278.auxDef_144) (pr : aux_sym_10278.compactDef_4) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (aux_sym_4077 : aux_sym_6529.auxDef_9049) (f1 : aux_sym_6529.matrixComplexNormDef_4) (fg : aux_sym_6529.auxDef_7921) (aux_sym_1028 : aux_sym_7188.complexDef_243) (aux_sym_9054 : aux_sym_7188.mvpolyIdealComplexDef_3)
  (ja : aux_sym_7188.auxDef_6107)
  (aux_sym_822 : aux_sym_2962.aux_sym_7375) (aux_sym_7353 : aux_sym_2962.mvpolyTraceRingHomDef) (aux_sym_4658 : aux_sym_2962.complexDef_624) (id : aux_sym_2962.auxDef_4442) (aux_sym_4960 : aux_sym_2962.auxDef_11178) (pf : aux_sym_2962.aux_sym_7729) (aux_sym_3724 : aux_sym_2962.auxDef_11151) (sp : aux_sym_2962.auxDef_11956) (aux_sym_4565 : aux_sym_2962.auxDef_10205)
  (aux_sym_3452 : aux_sym_2962.matrixNhdsIUnionDef) (aux_sym_6691 : aux_sym_2962.matrixCompactNormDef) (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (un : aux_sym_2962.auxDef_10752) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (aux_sym_8116 : aux_sym_2962.complexEventuallyNhdsDef_17) (el : aux_sym_2962.nhdsNormExpDef) (fx : aux_sym_2962.auxDef_10392) (aux_sym_8248 : aux_sym_2962.algHomDef_153)
  (aux_sym_8265 : aux_sym_2962.auxDef_9343) (hk : aux_sym_2962.auxDef_11297) (h2 : aux_sym_2962.auxDef_8715) (aux_sym_741 : aux_sym_2962.auxDef_12067)
variable (H : aux_sym_6941) {F : ℕ → ℕ}
include H
theorem aux_sym_265 : AuxStruct4.aux_sym_10496 := ⟨H.cn, H.ch, H.aux_sym_1524, H.aux_sym_822, H.aux_sym_7353, H.aux_sym_4658, H.id, H.aux_sym_6198, H.aux_sym_9982, H.aux_sym_4960, H.pf, H.aux_sym_3724, H.sp, H.aux_sym_4565, H.aux_sym_3452, H.aux_sym_6691, H.aux_sym_2926, H.gp,
  AuxNs5188.aux_sym_18 H.aux_sym_1403 H.aux_sym_10578, AuxNs2714.aux_sym_378⟩
theorem aux_lem_18181 : complexNormDef_24 := AuxNs1202.aux_lem_25537 H.aux_sym_10261 H.f1
theorem aux_sym_2316 : AuxNs3181 (A 20) := AuxNs5188.aux_sym_2316 H.aux_sym_4870 H.gp
theorem aux_sym_8914 : matrixComplexCompactDef := AuxNs674.aux_sym_8914 H.aux_sym_10261 H.aux_sym_9054 H.aux_sym_1028 H.f1
theorem aux_lem_14570 : complexFinsetDef_15 := AuxNs5188.aux_lem_14570 H.ch H.aux_sym_1771 H.aux_sym_1403 H.aux_sym_6198 H.aux_sym_5314 H.aux_sym_6249 H.aux_sym_10091 H.aux_sym_3836 H.aux_sym_1028 H.pr (aux_sym_8914 H)
theorem aux_lem_32130 (b : ∀ G, AuxStruct114 G → auxDef_13555 G) (g : AuxStruct114 F) (en : auxDef_5586 F) (sr : auxDef_5516 F) (aux_sym_521 : auxDef_14081 F) (sp : AuxNs1962 F) (de : AuxNs6432 F) (aux_sym_3555 : auxDef_12687 F) :
    auxDef_12427 (aux_sym_8270^[9] F) := AuxNs1125.aux_lem_11717 F g en sr aux_sym_521 sp de aux_sym_3555 fun G g =>
  ⟨fun _ => AuxNs674.aux_lem_3615 H.lv H.aux_sym_10261 H.it H.ho H.hc H.aux_sym_6806 H.tr H.gp H.aux_sym_1028 H.aux_sym_9054 H.f1 AuxNs6331.aux_sym_5033 (aux_sym_2316 H) g,
    AuxNs1203.aux_sym_1265 H.cn H.aux_sym_6806 H.aux_sym_9570 H.aux_sym_3555 H.aux_sym_7538 H.aux_sym_6198 H.bp H.sl H.aux_sym_6249 H.fg H.aux_sym_6849 g, AuxNs1203.aux_sym_10405 H.cn H.aux_sym_6806 g H.aux_sym_6886 H.fg,
    AuxNs6331.pull H.aux_sym_10261 H.aux_sym_1028 H.cn H.aux_sym_6198 H.aux_sym_4077 H.f1 (aux_lem_18181 H) (AuxNs6331.aux_sym_7193 H.lv H.aux_sym_10256 H.aux_sym_6849 H.aux_sym_1033) g, b G g⟩
theorem top (g : AuxStruct114 F) (al : auxDef_12427 F) (de : AuxNs6432 F) (aux_sym_4565 : AuxNs845 F) : auxDef_11663 (aux_sym_8270^[9] F) := AuxNs1125.aux_lem_27367 F g H.aux_sym_741 H.h2 al de aux_sym_4565 fun G g =>
  have co := AuxNs2161.aux_decl_194 (aux_sym_8914 H) (AuxNs674.aux_sym_6588 H.aux_sym_1028 AuxNs6331.aux_sym_5033) G g
  ⟨AuxNs3549.aux_lem_10409 H.cn H.aux_sym_6806 H.aux_sym_9570 g, co, AuxNs2161.aux_lem_27654 H.lv H.ho H.nu AuxNs674.aux_sym_205 G g, AuxNs1258.aux_lem_29051 H.aux_sym_7353 H.lv H.aux_sym_10256 H.aux_sym_6849 H.aux_sym_1033 H.cn H.aux_sym_6198 H.hc H.ce H.aux_sym_9982
    H.aux_sym_2 H.el H.id H.aux_sym_3724 H.pf (AuxStruct4.aux_sym_7970 (aux_sym_265 H)) (aux_lem_18181 H) (aux_sym_2316 H) g (AuxNs2714.aux_lem_24864 H.lv H.aux_sym_10261 H.it H.ho (aux_lem_27188 g three_pos))
      (AuxNs2714.aux_sym_10528 H.lv H.aux_sym_10261 H.it H.ho H.aux_sym_10256 H.aux_sym_6849 H.aux_sym_1033 H.cn H.aux_sym_6198 g) co, AuxNs1170.aux_decl_336 H.cn H.aux_sym_822 H.aux_sym_7353 H.id H.aux_sym_6198 H.c2 H.un H.aux_sym_9982 H.aux_sym_10256 H.aux_sym_5655 H.aux_sym_1033
        H.aux_sym_2926 H.aux_sym_2 H.aux_sym_8116 H.el H.fx H.aux_sym_8248 H.aux_sym_4565 H.aux_sym_3452 H.aux_sym_8265 H.hk g⟩
theorem aux_lem_18428 (b : ∀ G, AuxStruct114 G → auxDef_13555 G) (g : AuxStruct114 F) (en : auxDef_5586 F) (sr : auxDef_5516 F) (aux_sym_521 : auxDef_14081 F) (sp : AuxNs1962 F) (de : AuxNs6432 F) (aux_sym_3555 : auxDef_12687 F) :
    auxDef_11663 (aux_sym_8270^[9] (aux_sym_8270^[9] F)) := by
  have a := aux_lem_32130 H b g en sr aux_sym_521 sp de aux_sym_3555
  rw [aux_lem_14892 F] at a ⊢
  exact top H (aux_lem_27188 g (by norm_num)) a (de.mono (aux_lem_14776 g (j := 1) (by norm_num))) ((aux_sym_8426.aux_sym_7063 g aux_sym_3555).mono (aux_lem_14776 g (j := 99) (by norm_num)))
end aux_sym_4729.aux_sym_6445.AuxNs366
