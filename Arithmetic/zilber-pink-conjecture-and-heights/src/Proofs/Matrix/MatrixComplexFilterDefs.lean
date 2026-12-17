import Mathlib
import Proofs.Matrix.MatrixDetSubmodule18
import Proofs.MvPolynomial.MvpolyPolyMatrix25
import Proofs.MvPolynomial.MvpolyPolyMatrix33
import Proofs.MvPolynomial.MvpolyMatrixDetEq10
import Proofs.Matrix.MatrixDetSubalgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Core : Prop where
  u1 : aux_sym_4540
  aux_sym_8753 : auxDef_2339
  aux_sym_7167 : aux_sym_6704
  aux_sym_4350 : aux_sym_2033
  aux_sym_4079 : auxDef_9380
  aux_sym_725 : aux_decl_689
  aux_sym_5151 : auxDef_2198
  aux_sym_5150 : auxDef_14005
  hsum : matrixDef_11
  aux_sym_3496 : matrixTraceDef_5
  aux_sym_5336 : aux_decl_687
  aux_sym_1224 : normDef_35
  aux_sym_5555 : auxDef_4345
  aux_sym_4229 : complexDerivNormDef_19
  aux_sym_3657 : aux_decl_1002
  c0 : AuxNs195
  aux_sym_3677 : complexAnalyticDerivDef_5
  aux_sym_10257 : auxDef_3502
  aux_sym_3004 : mvpolyComplexEventuallyDef_6
  aux_sym_2445 : auxDef_527
  c1 : auxDef_442
  aux_sym_7365 : mvpolyComplexEvalDef_10
  aux_sym_8034 : aux_decl_742
  aux_sym_3181 : aux_decl_746
  aux_sym_6006 : auxDef_9425
  aux_sym_10084 : auxDef_10046
  aux_sym_7749 : auxDef_9765
  aux_sym_10616 : auxDef_14145
  aux_sym_10527 : aux_decl_702
  aux_sym_7023 : auxDef_11039
  aux_sym_8262 : auxDef_10470
  aux_sym_2707 : mvpolySubgroupComplexDef_3
  aux_sym_791 : auxDef_2968
  aux_sym_9344 : auxDef_7933
  aux_sym_5580 : auxDef_5172
  aux_sym_4147 : subgroupComplexDef_7
  aux_sym_9967 : auxDef_10251
  a3 : aux_sym_8971
  aux_sym_5123 : finrankSubmoduleContinuousDef
  aux_sym_9149 : auxDef_9340
  aux_sym_6135 : aux_sym_8648
  n0 : aux_sym_3759
  n1 : aux_sym_10678
  aux_sym_3207 : auxDef_1159
  aux_sym_2544 : auxDef_11126
  aux_sym_8021 : complexFinsetDef_20
  aux_sym_10609 : mvpolyPolyComplexDef_3
  aux_sym_9071 : auxDef_7376
  aux_sym_9878 : auxDef_12466
  aux_sym_4083 : auxDef_10598
  aux_sym_10570 : auxDef_11691
  aux_sym_4656 : auxDef_3551
  aux_sym_9923 : auxDef_981
  aux_sym_3389 : aux_sym_9577
  aux_sym_498 : auxDef_10136
  aux_sym_4234 : auxDef_6786
  aux_sym_10191 : auxDef_3382
  aux_sym_8407 : auxDef_4003
  aux_sym_6691 : auxDef_11329
  aux_sym_6995 : auxDef_10916
  aux_sym_8371 : complexSumDef_40
  t1 : aux_decl_861
  t2 : aux_sym_1183
  aux_sym_9222 : aux_decl_736
structure AuxNs400 : Prop where
  aux_sym_581 : complexAnalyticDerivDef_4
  aux_sym_5755 : auxDef_7577
  aux_sym_5948 : auxDef_7709
  aux_sym_4388 : complexDef_287
  aux_sym_520 : auxDef_14223
  aux_sym_1753 : auxDef_7402
  aux_sym_5306 : auxDef_8528
  aux_sym_9997 : auxDef_12871
  aux_sym_3045 : auxDef_7358
  aux_sym_4520 : auxDef_4351
  aux_sym_7474 : auxDef_9490
  aux_sym_9946 : auxDef_13894
  aux_sym_1112 : aux_decl_723
  full : auxDef_7624
  aux_sym_3404 : auxDef_2747
  f1 : aux_sym_5369
  f2 : aux_sym_4354
  aux_sym_2616 : auxDef_2884
  aux_sym_3991 : aux_sym_3149
  aux_sym_2362 : auxDef_7962

theorem Core.aux_sym_176 (r : Core) : auxDef_11167 :=
  aux_lem_15916 r.u1 r.aux_sym_8753 r.aux_sym_7167 r.aux_sym_4350 r.aux_sym_4079 r.aux_sym_725 r.aux_sym_5151 r.aux_sym_5150 r.hsum r.aux_sym_3496 r.aux_sym_5336 r.aux_sym_1224 r.aux_sym_5555 r.aux_sym_4229 r.aux_sym_3657 r.aux_sym_7365 r.aux_sym_3181 r.aux_sym_6006
    r.aux_sym_10084 r.aux_sym_7749 r.aux_sym_10616 r.aux_sym_10527 r.aux_sym_7023 r.aux_sym_8262 r.aux_sym_2707 r.aux_sym_791 aux_lem_22272 aux_lem_10470 r.aux_sym_9344 r.aux_sym_5580 r.aux_sym_4147 aux_lem_17839
theorem Core.aux_sym_6696 (r : Core) : complexAnalyticEventuallyDef_22 :=
  aux_lem_11724 r.aux_sym_176 r.u1 r.aux_sym_8753 r.aux_sym_7167 r.aux_sym_4350 r.aux_sym_4079 r.aux_sym_725 r.c0 r.aux_sym_3677 r.aux_sym_10257 r.aux_sym_3004 r.aux_sym_2445 r.c1 r.aux_sym_8034 r.aux_sym_6006 r.aux_sym_4147 r.aux_sym_9967 r.a3
    r.aux_sym_5123 r.aux_sym_9149 r.n0 r.n1 r.aux_sym_3207 r.aux_sym_2544 r.aux_sym_8021 r.aux_sym_10609 r.aux_sym_9071 r.aux_sym_9878 r.aux_sym_4083 r.aux_sym_10570 r.aux_sym_4656 r.aux_sym_9923 r.aux_sym_3389 r.aux_sym_498 r.aux_sym_4234 r.aux_sym_10191 r.aux_sym_8407
    r.aux_sym_6691 r.aux_sym_6995 r.aux_sym_8371 r.t1 r.t2 r.aux_sym_9222 aux_lem_30624 aux_lem_5063 aux_lem_30107
theorem Core.aux_sym_10867 (r : Core) : mvpolySubgroupComplexDef_18 :=
  have aux_sym_725 := r.aux_sym_725 r.u1 r.aux_sym_7167 r.aux_sym_4350
  aux_lem_20513 r.aux_sym_7167 aux_sym_725 (r.aux_sym_5151 r.u1 r.aux_sym_7167 aux_sym_725) (r.aux_sym_791 aux_sym_725 (r.aux_sym_6006 (r.aux_sym_4079 r.u1))) r.aux_sym_9967 r.aux_sym_5123 r.aux_sym_6135

theorem aux_sym_3108 (r : Core) (s : AuxNs400) (aux_sym_7594 : ringHomComplexDef_24) (aux_sym_5190 : auxDef_1590) (a2 : aux_sym_9078.aux_sym_10) (a7 : aux_sym_10471) (loc : aux_sym_672) (fill : mvpolyIdealComplexDef_48) :
    aux_sym_9078.aux_sym_5475 ∧ aux_sym_9078.aux_sym_122 :=
  have aux_sym_725 := r.aux_sym_725 r.u1 r.aux_sym_7167 r.aux_sym_4350
  have h_step_14905 := r.aux_sym_4079 r.u1
  have aux_sym_10257 := r.aux_sym_10257 r.c0 r.aux_sym_3677
  have c := aux_lem_10589 aux_sym_7594 aux_sym_5190 a2 a7 loc r.u1 r.aux_sym_7167 r.aux_sym_4350 h_step_14905 aux_sym_725 r.aux_sym_9344 r.aux_sym_5580 (r.aux_sym_9149 r.aux_sym_7167) r.n0 s.aux_sym_581 s.aux_sym_5755 s.aux_sym_5948
    s.aux_sym_4388 s.aux_sym_520 s.aux_sym_1753 s.aux_sym_5306 s.aux_sym_9997 s.aux_sym_3045 s.aux_sym_4520 s.aux_sym_7474 s.aux_sym_9946 s.aux_sym_1112 s.full aux_lem_20053 aux_lem_25930 aux_lem_23286
    aux_lem_8343 aux_lem_31871 aux_lem_4569 aux_lem_27995
  ⟨aux_lem_20272 aux_sym_5190 r.aux_sym_4350 r.aux_sym_9967 (r.aux_sym_9222 r.aux_sym_7167 aux_sym_725 r.aux_sym_5123) c.1 r.aux_sym_6696,
    aux_lem_33079 aux_sym_5190 fill r.aux_sym_4350 h_step_14905 c.2.2 c.2.1 r.aux_sym_176 r.aux_sym_10867 r.aux_sym_8021 r.aux_sym_10609 (r.c1 h_step_14905 aux_sym_10257 (r.aux_sym_2445 aux_sym_10257 r.aux_sym_3004))
      (r.aux_sym_2445 aux_sym_10257 r.aux_sym_3004) r.aux_sym_7365 (r.aux_sym_8034 h_step_14905) (r.aux_sym_6006 h_step_14905) s.aux_sym_3404 s.f1 s.f2 s.aux_sym_2616 aux_lem_31080 aux_lem_9538 s.aux_sym_3991 s.aux_sym_2362
      aux_lem_11437⟩

end aux_sym_9078.aux_sym_5475
