import Proofs.Finrank.FinrankCard
import Proofs.MvPolynomial.MvpolyMatrixSubgroup17
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation52
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly147
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly157
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly165
import Proofs.General.AuxLemmas1682
import Proofs.General.AuxLemmas1565
import Proofs.MvPolynomial.MvpolyMatrixIdeal32
import Proofs.Derivation.DerivationMvpolyMatrixNeZero7
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly102
import Proofs.Polynomial.PolyMatrixDet83
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero16
import Proofs.MvPolynomial.MvpolyPolyMatrixLe25
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix67
import Proofs.Galois.GaloisIntermediateFieldPolyNeZero
import Proofs.Matrix.MatrixFinrankSubmoduleMem6
import Proofs.MvPolynomial.MvpolyPolyMatrixLe34
import Proofs.General.AuxLemmas1480
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq22
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix56
import Proofs.MvPolynomial.MvpolyPolyMatrix212
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly155

set_option autoImplicit false
namespace aux_sym_4729.H.AuxNs366
open aux_sym_6671 aux_sym_6671.H
theorem aux_sym_1982 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6077 : aux_sym_9078.aux_sym_6091.aux_sym_8464) (aux_sym_8744 : aux_sym_9078.aux_sym_6091.submoduleLinIndepCardDef) (aux_sym_3181 : aux_sym_298.auxDef_1825)
    (bp : aux_sym_9078.aux_sym_6091.mvpolyComplexDistDef_8) (aux_sym_8248 : aux_sym_9078.aux_sym_6091.auxDef_4554) (ind : aux_sym_9078.aux_sym_6091.auxDef_3543) (aux_sym_425 : aux_sym_4730.auxDef_4949) (aux_sym_6753 : aux_sym_298.auxDef_11976) (ub : aux_sym_298.aux_sym_9017) (c0 : aux_sym_9078.aux_sym_5475.AuxNs195) (c1 : aux_sym_298.auxDef_13623)
    (c2 : aux_sym_298.auxDef_11752) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (h3 : aux_sym_9078.aux_sym_3096.aux_sym_5587) (aux_sym_6249 : aux_sym_9078.aux_sym_3096.auxDef_10730) (f2 : aux_sym_2859.aux_sym_4354) (re : aux_sym_9078.aux_sym_6091.auxDef_10561) (eq : aux_sym_9078.aux_sym_6091.mvpolyPolyRingHomDef_14) (op : aux_sym_9078.aux_sym_6091.auxDef_13882)
    (hs : finrankComplexDef_7) (sp : auxDef_12418) (aux_sym_3644 : aevalDef_7) (li : AuxNs5132) (aux_sym_1028 : subgroupPrimeDef_4) (fr : aux_sym_9078.aux_sym_6091.mvpolyCardDef_18) (u1 : aux_sym_9078.aux_sym_6091.complexDef_549) (aux_sym_8753 : aux_sym_9078.aux_sym_6091.mvpolyComplexDef_15) (sh : aux_sym_9078.aux_sym_6091.subgroupDef_57)
    (un : aux_sym_9078.aux_sym_6091.iUnionDef_8) (sc : aux_sym_9078.aux_sym_3096.mvpolyRingHomAevalDef_8) (aux_sym_3354 : aux_sym_9078.aux_sym_3096.intermediateFieldMvpolyFinrankDef_3) (st : aux_sym_9078.aux_sym_3096.auxDef_13006) (aux_sym_3308 : aux_sym_9078.aux_sym_6091.auxDef_9282) (aux_sym_2124 : aux_sym_9078.aux_sym_6091.auxDef_663) (pf : aux_sym_9078.aux_sym_6091.numberFieldFinrankRingHomDef_47) (aux_sym_4629 : intermediateFieldRingHomAlgHomDef_4)
    (sk : auxDef_5028) (a1 : aux_sym_9078.F.auxDef_11238) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (q : mvpolyFinsetOptionDef_7) (ho : mvpolyOptionAevalDef_5) (cn : aux_sym_9078.aux_sym_6091.complexDef_83) (hg : aux_sym_9078.aux_sym_6091.finrankDef_7) (ta : auxDef_3080) (pu : mvpolyPolyAlgHomDef_34)
    (bi : aux_sym_9078.aux_sym_6091.auxDef_10264) (aux_sym_1814 : auxDef_3158) (co : finrankDef_51) (t1 : auxDef_10135) : auxDef_9219 :=
  aux_sym_4730.aux_sym_5800.aux_lem_17594 (aux_sym_1814 aux_sym_10256 co t1) aux_sym_9883 (U.aux_lem_27667 aux_sym_10256 aux_sym_5212 (U.aux_lem_21200 sc aux_sym_3354 st re aux_sym_3308 aux_sym_2124 pf aux_sym_4629 sk a1 (E.aux_lem_21025 aux_sym_6753 ub c0 c1 c2 aux_sym_3181 p1 h3 aux_sym_6249 f2 re eq op
    hs sp aux_sym_3644 li aux_sym_1028 fr u1 aux_sym_8753 sh un (aux_sym_4730.aux_sym_5800.aux_lem_8878 aux_sym_3181 bp aux_sym_8248 ind aux_sym_425 (G.aux_decl_137 ch aux_sym_1524 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6077 aux_sym_8744)))) (AuxNs2420.aux_sym_5615 q ho sk cn hg)
    (AuxNs2420.aux_lem_21096 q ho sk ta pu bi hg)) aux_sym_4730.aux_sym_5800.aux_sym_799
variable (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (wo : aux_sym_298.complexDef_385) (wz : aux_sym_2902.auxDef_628) (aux_sym_8253 : aux_sym_2902.complexDef_375) (sl : aux_sym_2902.SL) (pc : aux_sym_2902.aux_sym_5976)
  (hk : aux_sym_2902.aux_sym_7685) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_1033 : F.auxDef_6035) (aux_sym_1771 : aux_sym_298.auxDef_11976) {F : ℕ → ℕ} {S : aux_sym_10109}
include hc ce cn lv wo wz aux_sym_8253 sl pc hk it ho aux_sym_10256 aux_sym_6849 aux_sym_1033 aux_sym_1771
theorem aux_sym_2804 (g : AuxStruct114 F) (nm : AuxNs3439 F S) (cm : aux_sym_3388.aux_sym_3590 F) (aux_sym_7115 : AuxNs3530.auxDef_8850 F) (va : AuxNs3530.auxDef_663 F S) (wr : AuxNs3530.auxDef_1840 F S) : X.AuxNs6120 (aux_sym_8270 (aux_sym_8270^[3] F)) S :=
  aux_sym_7103.aux_lem_994 (aux_sym_7103.AuxStruct4.aux_lem_4166 aux_sym_7103.AuxNs238.aux_decl_12 (aux_sym_7103.AuxStruct4.aux_lem_29855 hc ce cn lv wo wz aux_sym_8253 sl) hc ce cn wz pc hk) (J.aux_lem_27188 g 3)
    (aux_sym_7103.AuxNs1895.aux_sym_374 lv it cn sl ho aux_sym_10256 aux_sym_6849 aux_sym_1033 aux_sym_1771 g nm cm aux_sym_7115 va wr)
theorem aux_sym_8712 (a1 : aux_sym_9078.F.auxDef_11238) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (bs : auxDef_369) (aux_sym_403 : mvpolyComplexEventuallyDef_14) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347) (ch : N.aux_sym_8136) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_3558 : aux_sym_6671.F.linIndepComplexCardDef)
    (m0 : aux_sym_2902.aux_sym_67) (ex : aux_sym_6671.aux_sym_7103.matrixDetAlgHomDef) (cos : aux_sym_6671.aux_sym_7103.auxDef_12415) (sym : aux_sym_6671.aux_sym_7103.auxDef_3028) (aux_sym_2756 : aux_sym_6671.aux_sym_7103.aux_sym_10922) (aux_sym_8784 : aux_sym_6671.aux_sym_7103.auxDef_7493) (aux_sym_5829 : aux_sym_6671.aux_sym_7103.auxDef_13169)
    (sep : aux_sym_6671.aux_sym_7103.auxDef_13919) (g : AuxStruct114 F) (nm : AuxNs3439 F S) (cm : aux_sym_3388.aux_sym_3590 F) (aux_sym_7115 : AuxNs3530.auxDef_8850 F) (va : AuxNs3530.auxDef_663 F S) (wr : AuxNs3530.auxDef_1840 F S) :
    X.auxDef_1514 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270^[3] F))) S :=
  aux_sym_7103.aux_sym_8712 (aux_sym_7103.AuxStruct4.aux_lem_30337 aux_sym_7103.AuxNs238.aux_decl_12 (aux_sym_7103.AuxNs3230.aux_sym_216 lv bs aux_sym_403 a1 (aux_sym_7103.AuxNs1202.aux_lem_1922 K.AuxNs366.aux_lem_23891 K.AuxNs366.aux_decl_395)) (aux_sym_6671.aux_sym_7103.AuxNs4111.aux_lem_28085 a1 aux_sym_7103.AuxNs238.aux_decl_12 AuxNs822.aux_lem_32721)
    (aux_sym_7103.AuxStruct4.aux_lem_29855 hc ce cn lv wo wz aux_sym_8253 sl) (aux_sym_7103.AuxStruct4.aux_lem_22068 ch aux_sym_10256 aux_sym_3558 h_step_5116 cn cos sym aux_sym_2756 (aux_sym_6671.aux_sym_7103.P.aux_lem_22138 a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk
      ch h_step_5116 aux_sym_3558 aux_sym_7103.aux_sym_6279.aux_decl_804 ex (aux_sym_7103.AuxNs1202.aux_lem_28140 K.AuxNs366.aux_lem_30067) aux_sym_6671.aux_sym_7103.AuxNs1660.aux_lem_5793 aux_sym_6671.aux_sym_7103.AuxNs1660.aux_lem_27065 aux_sym_7103.AuxNs238.aux_decl_12) aux_sym_7103.aux_sym_6279.rel aux_sym_6671.aux_sym_7103.AuxNs1660.aux_lem_30033 aux_sym_6671.aux_sym_7103.aux_sym_5800.aux_lem_23817)
    lv cn m0 pc hk cos aux_sym_8784 aux_sym_5829 aux_sym_2756 sep) (J.aux_lem_27188 g 3) (aux_sym_7103.AuxNs1895.aux_sym_374 lv it cn sl ho aux_sym_10256 aux_sym_6849 aux_sym_1033 aux_sym_1771 g nm cm aux_sym_7115 va wr)
end aux_sym_4729.H.AuxNs366
