import Proofs.General.AuxLemmas1515
import Proofs.MvPolynomial.MvpolyFinsuppAeval2
import Proofs.MvPolynomial.MvpolyComplexFinset7
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero8
import Proofs.MvPolynomial.MvpolyMatrixSubfield2
import Proofs.MvPolynomial.MvpolyPolyMatrix183
import Proofs.MvPolynomial.MvpolyMatrixComplex79
import Proofs.Matrix.MatrixSubgroupContinuous
import Proofs.Matrix.MatrixRingHomComplex11
import Proofs.MvPolynomial.MvpolyMatrixSubmodule77
import Proofs.MvPolynomial.MvpolyMatrixFinrank41
import Proofs.MvPolynomial.MvpolyMatrixComplex72
import Proofs.MvPolynomial.MvpolyMatrixSubmodule89
import Proofs.MvPolynomial.MvpolyMatrixComplex86
import Proofs.MvPolynomial.MvpolySubmoduleComplex7

set_option autoImplicit false
namespace AuxNs5269
open aux_sym_6671 AuxNs1671
structure aux_sym_7894 : Prop where
  (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033) (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_7649 : aux_sym_2281.auxDef_12162) (en : aux_sym_2832.aux_sym_5475.auxDef_11421) (aux_sym_6384 : A.aux_sym_10635) (aux_sym_10669 : aux_sym_1764.aux_sym_924)
  (aux_sym_2543 : complexOptionDef_7) (aux_sym_3798 : auxDef_4049) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_3490 : auxDef_4440) (aux_sym_5013 : compactDef_2) (aux_sym_5138 : auxDef_3978) (fin : auxDef_13348) (aux_sym_5615 : auxDef_12661)
  (aux_sym_7193 : auxDef_11857) (min : finrankDef_73) (aux_sym_2838 : complexDef_334) (two : aux_sym_7009) (aux_sym_4293 : mvpolyComplexDistDef_6) (aux_sym_7690 : auxDef_7238) (aux_sym_1306 : auxDef_11374) (aux_sym_976 : auxDef_5763) (dom : AuxNs3028) (aut : auxDef_11238)
  (aux_sym_4706 : auxDef_8653) (den : auxDef_4243) (aux_lem_16291 : auxDef_13417) (aux_lem_32327 : linearMapComplexNormDef) (aux_sym_806 : complexDef_158)
variable {k : ℕ} (b : aux_sym_7894)
include b
theorem aux_decl_371 (lb : aux_sym_1288 k) (aux_sym_1979 : aux_sym_2832.aux_sym_5475.auxDef_4621 k) : aux_sym_4831 k :=
  have aux_sym_1403 := aux_lem_8352 b.a
  have aux_sym_10135 := aux_sym_7999 lb b.a b.x
  have cl := aux_lem_24482 lb b.a b.x b.y.wp b.y.wz b.st b.aux_sym_4350 b.aux_sym_9701 b.aux_sym_7649
  have aux_sym_10673 := aux_lem_5752 lb b.a
  have al := aux_lem_11204 lb b.a b.x aux_sym_1403 b.aux_sym_8424 b.l1 b.aux_sym_1247 aux_sym_10135 b.aux_sym_5013 (aux_lem_31783 lb b.a b.x b.aux_sym_3798 b.l1 b.aux_sym_1247 aux_sym_10135 cl aux_sym_10673)
  have as := aux_lem_28795 b.a b.x b.aux_sym_6384 aux_sym_1979 b.en b.l1 b.aux_sym_2187 b.aux_sym_3490 b.aux_sym_2543
  have ju := aux_lem_19165 lb b.a b.x b.aux_sym_8424 b.l1 b.aux_sym_1247 b.aux_sym_2187 aux_sym_1403 as al
  have mk := aux_lem_15235 lb b.a b.y
  have nb := aux_lem_11409 b.a b.x lb b.y b.aux_sym_1247 b.aux_sym_1306 b.aux_sym_976 b.aux_sym_7690 b.aux_sym_8424 b.aux_sym_5138 b.l1 b.aux_sym_2187 aux_sym_1403 aux_sym_10135 al b.two ju b.aux_sym_4293
  ⟨lb, aux_sym_1403, aux_sym_10135, cl, aux_sym_10673, al, aux_sym_1285 lb b.a b.aux_sym_3798 aux_sym_10135 al, aux_lem_24581 b.a b.x b.aux_sym_8424 b.l1 aux_sym_1403 al, as, ju,
    aux_lem_11340 lb b.a b.x b.aux_sym_3798 b.aux_sym_8424 b.l1 b.aux_sym_3490 aux_sym_10135 aux_sym_1403 al, mk,
    fun S => aux_lem_19881 lb b.a b.x b.y.conj b.aux_sym_8424 b.aux_sym_5138 b.l1 b.aux_sym_1247 b.aux_sym_2187 b.fin aux_sym_1403 aux_sym_10135 al b.aux_sym_5615 b.aux_sym_7193 S (mk S), aux_sym_1796 b.aut b.a b.x,
    aux_lem_13440 lb b.a b.x b.aux_sym_10669 b.aux_sym_3798 b.aux_sym_8424 b.aux_sym_5013 aux_sym_1403 aux_sym_10135 al b.dom b.aut b.aux_sym_4706 b.den b.aux_lem_16291 b.aux_lem_32327, nb.1, nb.2⟩
theorem aux_sym_10730 (f : aux_sym_4831 k) (f' : aux_sym_4831 (k + 1)) : aux_sym_8003 (k + 1) :=
  have rel := aux_lem_21623 f.lb b.a b.x b.y b.l1 f.aux_sym_10135 f.alg b.aux_sym_5615 b.two
  ⟨f', rel, aux_lem_32898 f'.lb b.a b.x b.y b.aux_sym_3798 b.aux_sym_8424 b.l1 b.min b.aux_sym_2838 f'.mod b.aux_sym_7193 rel f'.aux_sym_8219 f'.alg⟩
theorem aux_decl_347 (hk : 8 ≤ k) (f : aux_sym_4831 k) (aux_sym_5026 : AuxNs893.auxDef_4151) (hb : AuxNs893.auxDef_2190) (lc : ∀ g, AuxNs893.AuxNs873 k g (aux_sym_2832.aux_sym_7288.numberFieldFinrankDef_75 g)) (S : aux_sym_10109)
    (aux_sym_10513 : numberFieldDef_88 S) (sz : numberFieldFinrankDef_115 S) (aux_sym_1319 : numberFieldFinrankDef_58 S) (aux_sym_822 : aux_sym_7375 S) : ringHomSubfieldComplexDef_4 k S ∧ aux_sym_4146 k S := by
  have aux_sym_5436 := aux_lem_3536 f.lb b.a b.x (aux_lem_3049 aux_sym_5026 hk) (aux_lem_28519 b.a.l lc) (aux_sym_6233 hb (by omega)) b.aux_sym_806 f.mod f.h_step_52678 f.aux_sym_7872 S (f.aux_lem_15235 S) (f.spec S) aux_sym_10513 sz aux_sym_1319 aux_sym_822
  refine ⟨aux_sym_5436, fun g M l a => ?_⟩
  have h3 := aux_sym_162 l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.aux_sym_1032 g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, aux_sym_5436 g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end AuxNs5269
