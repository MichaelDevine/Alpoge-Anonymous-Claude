import Mathlib
import Proofs.Matrix.MatrixComplexFilterDefs2
import Proofs.Matrix.MatrixComplexFilterDefs
import Proofs.Matrix.MatrixComplexFilterDefs3
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_14575 (c : aux_sym_9078.aux_sym_5475.Core) (m : aux_sym_9078.aux_sym_5475.AuxNs400) (G : AuxStruct184) (fl : aux_sym_3875) (aux_sym_3939 : aux_sym_6675) (fb : aux_sym_10213) : Ext :=
  have h_step_12571 : aux_sym_9078.aux_sym_5475.aux_sym_4540 := c.u1 
  have h_step_39451 : aux_sym_9078.aux_sym_5475.complexAnalyticDef_5 := c.aux_sym_4079 h_step_12571
  have h_step_52721 : aux_sym_9078.aux_sym_5475.mvpolySubgroupComplexDef_12 := c.aux_sym_10084 h_step_39451
  have h_step_27592 : aux_sym_9078.aux_sym_5475.mvpolySubgroupComplexDef_14 := c.aux_sym_7749 h_step_39451 h_step_52721
  have h_step_9720 : aux_sym_9078.aux_sym_5475.mvpolyComplexEvalDef_10 := c.aux_sym_7365 
  have h_step_37621 : aux_sym_9078.aux_sym_5475.auxDef_1825 := c.aux_sym_3181 h_step_9720
  have h_step_34444 : aux_sym_9078.aux_sym_5475.auxDef_14008 := c.aux_sym_6006 h_step_39451
  have h_step_33060 : aux_sym_9078.aux_sym_5475.normDef_35 := c.aux_sym_1224 
  have h_step_40913 : aux_sym_9078.aux_sym_5475.AuxNs452 := c.aux_sym_5555 h_step_33060
  have h_step_53275 : aux_sym_9078.aux_sym_5475.complexDerivNormDef_19 := c.aux_sym_4229 
  have h_step_12975 : aux_sym_9078.aux_sym_5475.aux_sym_6704 := c.aux_sym_7167 
  have h_step_55620 : aux_sym_9078.aux_sym_5475.aux_sym_2033 := c.aux_sym_4350 
  have h_step_44715 : aux_sym_9078.aux_sym_5475.aux_sym_8014 := c.aux_sym_725 h_step_12571 h_step_12975 h_step_55620
  have h_step_21012 : aux_sym_9078.aux_sym_5475.aux_sym_5891 := c.aux_sym_5151 h_step_12571 h_step_12975 h_step_44715
  have h_step_30479 : aux_sym_9078.aux_sym_5475.aux_sym_9513 := c.aux_sym_8753 h_step_12571
  have h_step_47430 : aux_sym_9078.aux_sym_5475.auxDef_14145 := c.aux_sym_10616 
  have h_step_42124 : aux_sym_9078.aux_sym_5475.matrixTraceDef_5 := c.aux_sym_3496 
  have h_step_7234 : aux_sym_9078.aux_sym_5475.AuxNs249 := c.aux_sym_5336 h_step_12571 h_step_30479 h_step_42124
  have h_step_4117 : aux_sym_9078.aux_sym_5475.AuxNs864 := c.aux_sym_10527 h_step_12571 h_step_44715 h_step_7234
  have h_step_5258 : aux_sym_9078.aux_sym_5475.aux_sym_5953 := c.aux_sym_3657 h_step_53275
  have h_step_55834 : aux_sym_9078.aux_sym_5475.mvpolySubgroupComplexDef_23 := c.aux_sym_7023 h_step_39451 h_step_27592 h_step_5258
  have h_step_50297 : aux_sym_9078.aux_sym_5475.mvpolySubgroupComplexDef_15 := c.aux_sym_8262 h_step_37621 h_step_40913 h_step_55834
  have h_step_35062 : aux_sym_9078.aux_sym_5475.mvpolySubgroupComplexDef_3 := c.aux_sym_2707 
  have h_step_49289 : aux_sym_9078.aux_sym_5475.mvpolySubmoduleSubgroupDef_2 := c.aux_sym_791 h_step_44715 h_step_34444
  have h_step_14519 : aux_sym_9078.aux_sym_5475.aux_sym_10644 := aux_lem_22272 h_step_44715 h_step_47430 h_step_4117 h_step_50297 h_step_35062 h_step_49289
  have h_step_45724 : aux_sym_9078.aux_sym_5475.auxDef_7665 := c.aux_sym_5150 h_step_12571 h_step_12975 h_step_55620 h_step_44715 h_step_21012
  have h_step_51889 : aux_sym_9078.aux_sym_5475.auxDef_7933 := c.aux_sym_9344 
  have h_step_47820 : aux_sym_9078.aux_sym_5475.auxDef_10251 := c.aux_sym_9967 
  have h_step_7305 : aux_sym_9078.aux_sym_5475.aux_sym_8971 := c.a3 
  have h_step_40514 : aux_sym_9078.aux_sym_5475.finrankSubmoduleContinuousDef := c.aux_sym_5123 
  have h_step_32008 : aux_sym_9078.aux_sym_5475.aux_sym_8648 := c.aux_sym_6135 
  have h_step_3778 : aux_sym_9078.aux_sym_5475.mvpolySubgroupComplexDef_18 := aux_lem_20513 h_step_12975 h_step_44715 h_step_21012 h_step_49289 h_step_47820 h_step_40514 h_step_32008
  have h_step_36493 : aux_sym_9078.aux_sym_5475.matrixDef_11 := c.hsum 
  have h_step_15591 : aux_sym_9078.aux_sym_5475.aux_sym_2402 := aux_lem_10470 h_step_45724 h_step_36493 h_step_14519
  have h_step_38525 : aux_sym_9078.aux_sym_5475.auxDef_5172 := c.aux_sym_5580 
  have h_step_10066 : aux_sym_9078.aux_sym_5475.subgroupComplexDef_7 := c.aux_sym_4147 
  have h_step_25783 : aux_sym_9078.aux_sym_5475.auxDef_11167 := aux_lem_17839 h_step_12975 h_step_44715 h_step_15591 h_step_51889 h_step_38525 h_step_10066
  have h_step_23795 : aux_sym_9078.aux_sym_5475.aux_sym_3759 := c.n0 
  have h_step_12321 : aux_sym_9078.aux_sym_5475.complexFinsetDef_20 := c.aux_sym_8021 
  have h_step_8884 : aux_sym_9078.aux_sym_5475.mvpolyPolyComplexDef_3 := c.aux_sym_10609 
  have h_step_22030 : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_5 := c.aux_sym_3677 
  have h_step_25374 : aux_sym_9078.aux_sym_5475.AuxNs195 := c.c0 
  have h_step_3399 : aux_sym_9078.aux_sym_5475.auxDef_13623 := c.aux_sym_10257 h_step_25374 h_step_22030
  have h_step_55215 : aux_sym_9078.aux_sym_5475.mvpolyComplexEventuallyDef_6 := c.aux_sym_3004 
  have h_step_51735 : aux_sym_9078.aux_sym_5475.mvpolyComplexDistDef_2 := c.aux_sym_2445 h_step_3399 h_step_55215
  have h_step_4917 : aux_sym_9078.aux_sym_5475.AuxNs335 := c.c1 h_step_39451 h_step_3399 h_step_51735
  have h_step_6323 : aux_sym_9078.aux_sym_5475.aux_sym_5369 := m.f1 
  have h_step_41518 : aux_sym_9078.aux_sym_5475.aux_sym_4354 := m.f2 
  have h_step_6053 : aux_sym_9078.aux_sym_5475.aux_sym_10335 := m.aux_sym_2616 h_step_9720 h_step_51735
  have h_step_17704 : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_4 := m.aux_sym_581 
  have h_step_22673 : aux_sym_9078.aux_sym_5475.matrixComplexAnalyticDef_3 := m.aux_sym_5755 h_step_17704
  have h_step_9455 : aux_sym_9078.aux_sym_5475.auxDef_8528 := m.aux_sym_5306 
  have h_step_5893 : aux_sym_9078.aux_sym_5475.complexDef_287 := m.aux_sym_4388 
  have h_step_28126 : aux_sym_9078.aux_sym_5475.auxDef_6462 := m.aux_sym_9997 G.aux_sym_1992 h_step_55620 h_step_39451 h_step_22673 h_step_5893
  have h_step_16078 : aux_sym_9078.aux_sym_5475.detComplexDerivDef_6 := aux_lem_8343 h_step_12571 h_step_39451
  have h_step_36680 : aux_sym_9078.aux_sym_5475.complexDef_634 := m.aux_sym_5948 h_step_22673
  have h_step_16859 : aux_sym_9078.aux_sym_5475.auxDef_11752 := c.aux_sym_8034 h_step_39451
  have h_step_42750 : aux_sym_9078.aux_sym_5475.aux_sym_9577 := c.aux_sym_3389 
  have h_step_8048 : aux_sym_9078.aux_sym_5475.complexDef_319 := c.aux_sym_498 h_step_12571 h_step_30479
  have h_step_40373 : aux_sym_9078.aux_sym_5475.aux_sym_7296 := c.aux_sym_6691 h_step_12571 h_step_30479 h_step_42750 h_step_8048
  have h_step_5711 : aux_sym_9078.aux_sym_5475.AuxNs475 := c.t1 h_step_12571 h_step_34444
  have h_step_47723 : aux_sym_9078.aux_sym_5475.aux_sym_10678 := c.n1 
  have h_step_34396 : aux_sym_9078.aux_sym_5475.mvpolyPolyComplexDef_6 := c.aux_sym_3207 h_step_22030
  have h_step_10124 : aux_sym_9078.aux_sym_5475.mvpolyPolyComplexDef_13 := c.aux_sym_2544 h_step_23795
  have h_step_42866 : aux_sym_9078.aux_sym_5475.aux_sym_5841 := c.aux_sym_9878 h_step_47723 h_step_34396 h_step_10124 h_step_12321
  have h_step_46170 : aux_sym_9078.aux_sym_5475.complexDef_286 := c.aux_sym_4083 h_step_25374 h_step_47723 h_step_8884
  have h_step_27661 : aux_sym_9078.aux_sym_5475.complexDef_340 := c.aux_sym_10570 h_step_12571 h_step_22030
  have h_step_8822 : aux_sym_9078.aux_sym_5475.aux_sym_7669 := c.aux_sym_9071 h_step_23795 h_step_8884
  have h_step_15595 : aux_sym_9078.aux_sym_5475.complexDerivDef_4 := c.aux_sym_4656 h_step_23795 h_step_47723 h_step_34396 h_step_10124 h_step_8822
  have h_step_54972 : aux_sym_9078.aux_sym_5475.aux_sym_10289 := c.aux_sym_9923 h_step_12571 h_step_30479 h_step_23795 h_step_34396 h_step_10124 h_step_8822
  have h_step_12896 : aux_sym_9078.aux_sym_5475.complexDef_247 := c.aux_sym_4234 h_step_12571 h_step_23795 h_step_47723
  have h_step_55513 : aux_sym_9078.aux_sym_5475.complexDef_580 := c.aux_sym_10191 h_step_42750
  have h_step_42830 : aux_sym_9078.aux_sym_5475.aux_sym_10729 := c.aux_sym_8407 h_step_23795 h_step_47723 h_step_8048 h_step_12896 h_step_55513
  have h_step_22397 : aux_sym_9078.aux_sym_5475.complexDef_538 := c.aux_sym_6995 h_step_12571
  have h_step_28635 : aux_sym_9078.aux_sym_5475.complexSumDef_40 := c.aux_sym_8371 
  have h_step_47201 : aux_sym_9078.aux_sym_5475.aux_sym_4995 := aux_lem_31080 G.f.fld_1734 h_step_41518
  ⟨h_step_39451, h_step_27592, h_step_37621, h_step_34444, h_step_40913, h_step_9720, h_step_53275, h_step_12975, h_step_55620, h_step_44715, h_step_12571, h_step_21012, h_step_30479, h_step_47430, h_step_14519, h_step_45724, h_step_51889, h_step_47820, h_step_7305, 
    h_step_3778, fl.aux_sym_1008, fl.fld_164, G.f.fld_1768, fl.fld_558, G.f.fld_2676, fl.aux_sym_8447, fl.fld_664, fl.fld_2166, h_step_25783, G.f.fld_2292, G.f.fld_700, 
    G.f.fld_2217, h_step_23795, G.f.fld_547, G.f.fld_267, fb.hB1, fl.fld_1691, fb.aux_sym_9596, fb.aux_sym_7773, G.f.fld_1605, h_step_12321, h_step_8884, h_step_22030, h_step_4917, h_step_6323, h_step_41518, 
    h_step_6053, fb.aux_sym_5275, h_step_22673, h_step_9455, h_step_28126, h_step_16078, G.f.fld_1734, fb.fld_134, h_step_36680, h_step_16859, h_step_40373, h_step_5711, h_step_47723, h_step_42866, h_step_46170, h_step_27661, 
    h_step_15595, h_step_54972, h_step_42830, h_step_22397, h_step_28635, fl.fld_256, h_step_47201, h_step_8048, h_step_25374, h_step_8822, fl.fld_2917, aux_sym_3939.fld_2307⟩

theorem aux_lem_16725 (r : AuxNs5479) (c : aux_sym_9078.aux_sym_5475.Core) (m : aux_sym_9078.aux_sym_5475.AuxNs400) (G : AuxStruct184) (fl : aux_sym_3875) (aux_sym_3939 : aux_sym_6675) (fb : aux_sym_10213) :
    aux_sym_4146 ∧ mvpolyComplexDef_3 ∧ auxDef_2834 ∧ auxDef_13858 :=
  have h := aux_lem_1904 r (aux_lem_14575 c m G fl aux_sym_3939 fb)
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

end aux_sym_2832.aux_sym_5475
