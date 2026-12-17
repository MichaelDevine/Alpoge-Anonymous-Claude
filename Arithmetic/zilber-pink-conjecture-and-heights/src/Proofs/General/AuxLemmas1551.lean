import Proofs.NumberField.NumberFieldMvpolyMatrixDefs9
import Proofs.Convex.ConvexMatrixDetDefs2

set_option autoImplicit false
namespace AuxNs1671
open aux_sym_6671
def auxDef_11786 : Prop := primeDef_188 → auxDef_12089 → ∀ S, H.auxDef_1514 S → auxDef_37 S → numberFieldDef_88 S
structure AuxStruct3 : Prop where
  (base : auxDef_369) (red : auxDef_12687) (aux_sym_1650 : auxDef_1901) (conj : finrankDef_51) (m0 : aux_sym_2902.aux_sym_67) (k : aux_sym_2902.K) (aux_sym_4985 : aux_sym_2902.normDef_19) (t1 : aux_sym_2902.AuxNs475) (t2 : aux_sym_2902.aux_sym_1183) (aux_sym_9222 : aux_sym_2902.aux_sym_6445)
  (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_9739 : aux_sym_2902.AuxNs81) (aux_sym_10448 : aux_sym_2902.aux_sym_5618) (aux_sym_8975 : aux_sym_2902.auxDef_10222) (aux_sym_1932 : aux_sym_298.mvpolyComplexFinsetDef_11) (aux_lem_3326 : H.mvpolyComplexDef_25) (atlas : aux_sym_2832.aux_sym_5475.auxDef_7488) (en : aux_sym_2832.aux_sym_5475.auxDef_11421)
  (aux_sym_9878 : aux_sym_298.aux_sym_5841) (aux_sym_4083 : aux_sym_298.complexDef_286) (aux_sym_10570 : aux_sym_298.complexDef_340) (core : aux_sym_298.auxDef_11668) (aux_sym_11031 : G.auxDef_10212) (aux_lem_3049 : aux_sym_2832.aux_sym_7288.auxDef_3423) (lcm : aux_sym_2832.aux_sym_7288.numberFieldFinrankDef_8)
  (aux_sym_5449 : Z.complexDef_655) (plus : Z.auxDef_6612) (aux_sym_5807 : Z.AuxNs4880) (aux_sym_7594 : Z.AuxNs6879) (aux_sym_2410 : Z.complexDef_82) (aux_sym_8712 : ∀ S, H.auxDef_1514 S) (aux_sym_822 : ∀ S, auxDef_37 S → aux_sym_7375 S)
structure aux_decl_471 : Prop where
  (aux_sym_7690 : auxDef_7238) (aux_sym_8424 : auxDef_6380) (aux_sym_5138 : auxDef_3978) (aux_lem_15235 : ∀ S, ringHomComplexDef_7 S) (aux_sym_10099 : finrankDef_40) (aux_lem_26774 : convexMvpolyDetDef) (aux_lem_30089 : complexEventuallyNhdsDef_6) (aux_lem_28209 : auxDef_4440) (aux_lem_13414 : auxDef_13348) (aux_lem_1214 : finrankDef_73)
  (aux_sym_2838 : complexDef_334) (aux_lem_8352 : auxDef_4306) (aux_sym_7999 : finrankSubfieldComplexDef) (aux_sym_5013 : compactDef_2) (aux_lem_31783 : subfieldComplexDef_13) (alg : aux_decl_490) (aux_lem_11787 : auxDef_12661) (aux_sym_7193 : auxDef_11857) (spec : auxDef_14132)
  (two : aux_sym_7009) (aux_lem_21623 : subfieldComplexDef_15) (aux_sym_1727 : complexDistDef_27 → auxDef_11638 → complexDistDef_17) (h_step_52678 : auxDef_11638 → auxDef_13669) (aux_sym_4293 : mvpolyComplexDistDef_6) (aux_sym_7872 : auxDef_8844) (aux_lem_32898 : auxDef_11638 → finrankDef_24)
  (aux_sym_8219 : auxDef_11638 → iUnionDef_5) (wz : auxDef_7260) (ar : auxDef_11978) (em : auxDef_8187) (core : auxDef_11668) (aux_sym_3374 : auxDef_2580) (ind : auxDef_7889)
  (aux_sym_2543 : complexOptionDef_7) (aux_sym_6955 : auxDef_9228) (aux_sym_1338 : auxDef_8214) (kin : auxDef_4153) (as : auxDef_12013) (aux_sym_7426 : mvpolyDetComplexDef_3) (aux_lem_27734 : auxDef_8797) (aux_sym_3431 : auxDef_11621)
  (aux_sym_6233 : numberFieldMvpolyFinrankDef_86) (aux_sym_8326 : intermediateFieldNumberFieldFinrankDef_61) (aux_sym_806 : complexDef_158) (arith : auxDef_13326) (aux_sym_10231 : auxDef_5338) (aux_sym_3105 : auxDef_13664) (aux_lem_951 : primeDef_188) (aux_sym_1814 : auxDef_12089) (h_step_17168 : auxDef_11786)
  (emb : auxDef_6233) (dom : AuxNs3028) (aut : auxDef_11238) (aux_sym_4706 : auxDef_8653) (grp : auxDef_14198) (aux_sym_1796 : auxDef_8021) (aux_sym_1389 : auxDef_11117) (aux_sym_6591 : auxDef_14252) (st : auxDef_537)
theorem aux_lem_12318 (o : AuxStruct3) (n : aux_decl_471) : auxDef_3637 := by
  rintro ⟨S, e⟩
  have al := n.alg n.aux_sym_8424 n.aux_sym_10099 n.aux_lem_26774 n.aux_sym_7999 n.aux_sym_5013 n.aux_lem_31783
  have sp := fun S => n.spec o.conj n.aux_sym_8424 n.aux_sym_5138 n.aux_sym_10099 n.aux_lem_26774 n.aux_lem_30089 n.aux_lem_13414 n.aux_lem_8352 n.aux_sym_7999 al n.aux_lem_11787 n.aux_sym_7193 S (n.aux_lem_15235 S)
  have as := n.as o.atlas o.en o.aux_sym_9878 o.aux_sym_4083 o.aux_sym_10570 o.core n.aux_sym_10099 n.aux_lem_30089 n.aux_lem_28209 n.aux_sym_2543 (n.kin o.aux_sym_1932 o.aux_lem_3326 n.aux_sym_6955 n.aux_sym_1338)
  have aux_sym_6643 := n.aux_sym_8219 al
  have ge := n.aux_sym_3431 n.aux_sym_8424 n.aux_sym_10099 n.aux_lem_30089 n.aux_sym_7999 al aux_sym_6643 (n.aux_lem_27734 o.aux_sym_11031 n.aux_sym_8424 n.aux_sym_10099 n.aux_lem_26774 n.aux_lem_30089 n.aux_sym_7999 al aux_sym_6643 n.aux_lem_21623 n.aux_sym_2543 as n.aux_sym_7426)
  have nb := n.aux_sym_7872 n.aux_sym_7690 n.aux_sym_8424 n.aux_sym_5138 n.aux_sym_10099 n.aux_lem_30089 n.aux_lem_8352 n.aux_sym_7999 al n.two (n.aux_sym_1727 as al) n.aux_sym_4293
  have aux_sym_5026 := n.h_step_17168 n.aux_lem_951 n.aux_sym_1814 S (o.aux_sym_8712 S) e
  have sz := n.aux_sym_10231 o.aux_sym_5449 o.plus o.aux_sym_5807 o.aux_sym_7594 o.aux_sym_2410 n.aux_sym_8326 S
  have aux_sym_1319 := n.aux_sym_3105 o.red o.aux_sym_1650 o.conj o.m0 o.k o.aux_sym_4985 o.t1 o.t2 o.aux_sym_9222 o.aux_sym_8421 o.aux_sym_9739 o.aux_sym_10448 o.aux_sym_8975 n.aux_sym_8326 S aux_sym_5026 sz
  exact n.st o.base n.aux_sym_8424 n.aux_sym_10099 aux_sym_6643 n.emb n.dom n.aut n.aux_sym_4706 n.grp n.aux_sym_1796 n.aux_sym_1389 n.aux_sym_6591 sp n.aux_lem_8352 al ⟨S,
    n.ind n.core n.aux_sym_3374 (n.wz n.aux_sym_8424 n.aux_sym_10099 n.aux_lem_1214 al aux_sym_6643 ge (n.aux_lem_32898 al))
      (n.ar o.conj n.aux_sym_8424 n.aux_sym_5138 n.aux_sym_10099 n.aux_lem_13414 n.aux_lem_1214 al n.aux_lem_15235 (n.aux_lem_32898 al)) (n.em n.aux_sym_10099 n.aux_sym_2838 n.aux_sym_7999 al) n.aux_lem_8352 al ge nb.2 S (sp S)
      (n.arith o.aux_lem_3049 o.lcm n.aux_sym_6233 n.aux_sym_8326 n.aux_sym_806 n.aux_sym_8424 n.aux_sym_10099 n.aux_sym_2838 n.aux_lem_8352 al (n.h_step_52678 al) nb.1 S (n.aux_lem_15235 S) (sp S) aux_sym_5026 sz aux_sym_1319 (o.aux_sym_822 S e))⟩
end AuxNs1671
