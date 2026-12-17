import Proofs.General.AuxLemmas1654
import Proofs.MvPolynomial.Mvpoly47
import Proofs.Submodule.SubmoduleCard
import Proofs.Polynomial.PolyMatrixDetLe20
import Proofs.General.CardLe18
import Proofs.General.AuxLemmas1538
import Proofs.General.AuxLemmas1571
import Proofs.General.AuxLemmas1663
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe30
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe34
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyIff6
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEqZero
import Proofs.MvPolynomial.MvpolyMatrixCard3
import Proofs.General.AuxLemmas1564
import Proofs.Matrix.MatrixSubmodule10
import Proofs.Matrix.MatrixSubmoduleLinearMapEq49
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix37
import Proofs.Matrix.MatrixSubmoduleComplex22
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation49
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation41
import Proofs.General.AuxLemmas1548
import Proofs.Matrix.MatrixSubmoduleSubgroupLe
import Proofs.Matrix.MatrixDetTraceLe15
import Proofs.General.AuxLemmas1570
import Proofs.Matrix.MatrixEventuallyFilter2

set_option autoImplicit false
namespace AuxNs5875.J
open aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_10509
open aux_sym_4729 (AuxStruct114 aux_decl_957 aux_sym_8270)
open aux_sym_4729.J (B)
open aux_sym_4729.K.AuxNs366 AuxNs893.J
theorem aux_sym_175 : aux_sym_2504 6 0 auxDef_13947 := fun F g _ => AuxNs4860.aux_lem_6724 aux_lem_4410 aux_lem_6225 aux_sym_1298 aux_sym_8625.good F g
structure AuxStruct269 (S : aux_sym_10109) : Prop where
  (aux_sym_6833 : ∀ D, aux_sym_4729.AuxStruct65 (S.C D)) (aux_sym_6827 : auxDef_37 S)
  a : aux_sym_2504 16 900 fun F => aux_decl_957 F ∧ aux_sym_4729.AuxNs3439 F S ∧ aux_sym_4729.auxDef_12687 F ∧ aux_sym_4729.auxDef_12833 F
  (aux_sym_3724 : aux_sym_2504 16 900 aux_sym_4729.aux_sym_3388.auxDef_11151) (ge : aux_sym_2504 16 900 aux_sym_4729.AuxNs475.auxDef_4500) (aux_sym_9570 : aux_sym_2504 16 900 (aux_sym_4729.AuxNs3530.auxDef_4023 · S)) (sub : aux_sym_2504 16 900 aux_sym_4729.aux_sym_5021.matrixLinearMapDef_8)
  (aux_sym_7115 : aux_sym_2504 16 900 aux_sym_4729.AuxNs3530.auxDef_8850) (val : aux_sym_2504 16 900 (aux_sym_4729.AuxNs3530.auxDef_663 · S)) (aux_sym_4897 : aux_sym_2504 16 900 (auxDef_3848 · S)) (aux_sym_8571 : aux_sym_2504 16 900 aux_sym_4729.auxDef_13442)
  aux_sym_7472 : aux_sym_2504 16 900 fun F => ∀ D R, aux_sym_4729.aux_sym_2788 D R → aux_sym_4729.H.AuxStruct101 S D (F R)
  (aux_sym_6713 : aux_sym_4729.AuxNs475.auxDef_12761) (ac : aux_sym_4729.AuxNs3530.auxDef_3169) (cls : aux_sym_4729.aux_sym_6445.auxDef_6581) (aux_sym_8914 : aux_sym_4729.aux_sym_6445.matrixComplexCompactDef) (aux_sym_6588 : aux_sym_4729.aux_sym_6445.matrixComplexCardDef) (aux_sym_1716 : aux_sym_4729.AuxNs4685.auxDef_2683) (aux_sym_1552 : aux_sym_4729.AuxNs4685.aux_sym_3618)
  (aux_sym_6211 : aux_sym_4729.AuxNs4685.finrankDef_46) (aux_sym_10103 : aux_sym_4729.AuxNs4685.intermediateFieldFinrankComplexDef_5) (aux_sym_2814 : aux_sym_4729.Z.AuxNs366.AuxStruct3)
theorem aux_sym_3843 {S : aux_sym_10109} (x : AuxStruct269 S) : aux_sym_2504 16 900 (aux_sym_703 · S) := fun F g l =>
  let ⟨a, b, c, d⟩ := x.a F g l; ⟨a, x.aux_sym_6833, b, c, d, x.aux_sym_6827, up aux_sym_7690 16 900 (by decide) (by decide) F g l⟩
theorem mid {S : aux_sym_10109} (x : AuxStruct269 S) : auxDef_3690 := by
  have aux_sym_3843 := aux_sym_3843 x
  have aux_sym_10448 := aux_sym_6671.aux_sym_2902.aux_sym_5562.aux_sym_4836
  have aux_sym_1009 := aux_sym_9078.N.aux_lem_17742
  have aux_sym_8326 := AuxNs236.aux_lem_14978 aux_lem_4410.G.f.fld_1436
  have pd : aux_sym_2504 6 1 auxDef_566 := fun _ g _ => AuxNs3427.aux_lem_32755 g aux_sym_6483.pd
  have aux_sym_1564 : aux_sym_2504 6 0 auxDef_2329 := fun _ g _ => AuxNs5435.aux_sym_1564 aux_lem_4410 (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_4039 ⟨⟩) (AuxNs3166.aux_lem_28737 ⟨⟩) (AuxNs3166.aux_lem_5158 ⟨⟩) (AuxNs3166.aux_lem_30094 ⟨⟩) g
  have aux_sym_9830 := aux_sym_212 (X := (aux_sym_703 · S)) (Y := auxDef_9422) (fun _ g p => AuxNs3427.aux_sym_9830 g aux_sym_10448 p.red) aux_sym_3843
  have aux_sym_4985 := aux_sym_212 (Y := aux_sym_4729.AuxNs5415.auxDef_6750) aux_sym_4729.AuxNs4685.AuxNs4093.aux_lem_30849 x.aux_sym_3724
  have aux_sym_5498 := aux_sym_212 (Y := (auxDef_11797 · S)) (fun _ g (p : aux_sym_703 _ S ∧ _) => AuxNs1666.aux_sym_5498 aux_lem_6225 aux_lem_4410 aux_sym_6483.t1 aux_sym_120 aux_sym_10448 S g p.1.red p.2) (aux_sym_5420 (up aux_sym_3843 16 901) aux_sym_4985)
  have two := aux_sym_212 (X := (aux_sym_703 · S)) (Y := auxDef_4554) (fun F _ p => T.aux_lem_10245 aux_lem_4410 aux_lem_6225 aux_sym_10448 F S p) aux_sym_3843
  have fa := fun k h S e => (AuxNs5269.aux_sym_10509.aux_decl_347 (k := k) h S e).2
  have aux_sym_6272 := AuxNs5269.aux_sym_10509.aux_sym_10730 (k := 7) le_rfl
  have h_step_51542 := AuxNs5269.aux_sym_10509.aux_sym_10730 (k := 8) (by decide)
  have h_step_55132 := AuxNs5269.aux_sym_10509.aux_sym_10730 (k := 9) (by decide)
  have aux_sym_10146 : aux_sym_2504 16 (2 + 900) fun F => auxDef_13299 F S ∧ mvpolyComplexDistDef_9 F S ∧ auxDef_8218 F S := aux_sym_4729.J.aux_sym_2504.aux_decl_131 fun F g l => C.all aux_lem_4410 aux_lem_6225 aux_sym_1298 x.aux_sym_6713 x.ac aux_lem_24820 (aux_sym_3843 F g l).aux_sym_8744
    (x.ge F g l) (x.aux_sym_9570 F g l) (aux_lem_7589 ⟨⟩) (aux_lem_7006 ⟨⟩) (aux_lem_24753 ⟨⟩) aux_sym_1009 aux_lem_23676 (aux_sym_3843 F g l).red
  have aux_sym_4293 : aux_sym_2504 16 911 fun F => auxDef_13299 F S ∧ mvpolyComplexDistDef_9 F S := fun F g l => (up aux_sym_10146 16 911 (by decide) (by decide) F g l).imp_right And.left
  have aux_sym_6931 : aux_sym_2504 16 911 (auxDef_8218 · S) := fun F g l => (up aux_sym_10146 16 911 (by decide) (by decide) F g l).2.2
  have hs : aux_sym_2504 16 (2 + 900) (complexDef_620 · S) := aux_sym_4729.J.aux_sym_2504.aux_decl_131 fun F g l => H.aux_sym_1270 aux_lem_4410 aux_lem_6225 (AuxNs813.aux_lem_32447 ⟨⟩) (aux_lem_24665 ⟨⟩) (aux_lem_26218 ⟨⟩) (AuxNs3166.aux_lem_5190 ⟨⟩)
    (AuxNs3166.aux_lem_20992 ⟨⟩) aux_sym_7649 (AuxNs813.aux_lem_6879 ⟨⟩) aux_lem_23196 aux_sym_6174 aux_sym_1270 aux_sym_10224 h_step_51542.cl h_step_51542.aux_sym_10135 aux_sym_407 x.cls x.aux_sym_8914 x.aux_sym_6588 aux_sym_10448 x.aux_sym_1716 x.aux_sym_1552 x.aux_sym_6211 x.aux_sym_10103 _ S
    (aux_sym_4729.J.aux_lem_27188 g _) (aux_sym_3843 F g l).nm (aux_sym_3843 F g l).red (x.sub F g l) (x.aux_sym_3724 F g l) (x.aux_sym_7115 F g l) (x.val F g l)
  have aux_sym_3555 := aux_sym_212 (Y := (auxDef_4151 · S)) (fun _ g p => R.aux_lem_28327 g p) x.aux_sym_7472
  have aux_sym_806 := aux_sym_212 (X := (aux_sym_703 · S)) (Y := (numberFieldComplexDef_2 · S)) (fun _ g p => aux_sym_6599.aux_lem_16781 aux_lem_4410 o.aux_sym_2410 o.aux_lem_2220 aux_sym_4696 aux_sym_4729.Z.AuxNs3119.aux_sym_2405 (aux_sym_4729.Z.AuxNs366.aux_sym_5789 x.aux_sym_2814) g p.nm p.red) aux_sym_3843
  have sz : aux_sym_2504 17 0 (auxDef_7254 · S) := lo (m := 16) (i := 900) aux_lem_3444 0 2 (fun F _ (p : aux_sym_703 F S ∧ _) =>
    aux_sym_4729.Z.aux_lem_27832 (AuxNs3166.aux_lem_20124 ⟨⟩) x.aux_sym_2814 aux_sym_8326 F S p.1.aux_sym_8744 p.1.nm p.2) (aux_sym_5420 aux_sym_3843 x.aux_sym_4897)
  have aux_sym_7872 := aux_sym_5035 (AuxNs1671.J.aux_lem_33208 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_7006 ⟨⟩) (aux_lem_5294 ⟨⟩) (aux_lem_13503 ⟨⟩) (AuxNs813.aux_lem_21355 ⟨⟩) aux_sym_1009 le_rfl aux_sym_6272.lb.good aux_sym_6272.mod aux_sym_6272.aux_sym_10135
    aux_sym_6272.alg aux_sym_6272.aux_sym_1727) (up aux_sym_3843 16 911) (aux_sym_5420 (up pd 16 911) (aux_sym_5420 (up two 16 911) aux_sym_4293))
  have deg := aux_sym_5035 (aux_sym_235.aux_sym_9757 aux_lem_4410 aux_lem_6225 (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_5294 ⟨⟩) aux_sym_3620.aux_decl_371 aux_sym_1009 aux_lem_23196 aux_lem_23676 aux_sym_1298) (up aux_sym_3843 16 911) aux_sym_6931
  have aux_sym_4565 := aux_sym_5035 (AuxNs5273.aux_lem_11696 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_7589 ⟨⟩) aux_sym_1203.good h_step_51542.alg (fa 8 le_rfl)) (up aux_sym_3843 16 920) (up hs 16 920)
  have fac : aux_sym_2504 16 921 (auxDef_14276 · S) := fun F g l => (aux_sym_4565 F g l).2
  have mk := aux_sym_212 (X := (aux_sym_703 · S)) (Y := (ringHomComplexDef_37 · S)) (fun _ g p => AuxNs6376.aux_lem_8799 g p.nm aux_lem_4410 aux_sym_6483 aux_sym_1203.good) aux_sym_3843
  have rel := aux_sym_5035 (T.aux_lem_30204 aux_lem_4410 aux_lem_6225 (aux_lem_7589 ⟨⟩) aux_sym_1203.good (aux_sym_2832.C.aux_lem_12110 aux_lem_4410.G aux_lem_4410.l aux_lem_4410.b.hB1 aux_lem_4410.b.aux_sym_9596 aux_lem_4410.b.aux_sym_7773) aux_sym_10448 (fa 8 le_rfl))
    (up aux_sym_3843 16 920) (aux_sym_5420 (up pd 16 920) (up hs 16 920))
  have aux_sym_3105 : aux_sym_2504 18 0 (numberFieldFinrankDef_106 · S) := lo (m := 17) (i := 920) aux_lem_1980 0 1 (fun F _ (p : _ ∧ _ ∧ _ ∧ _) =>
    AuxNs236.aux_lem_12254 aux_lem_4410 aux_lem_6225 aux_sym_6483 (AuxNs813.aux_lem_32349 ⟨⟩) o.t2 o.aux_sym_8421 aux_sym_4729.AuxNs4685.AuxNs4093.aux_lem_30849 aux_sym_8326 F S p.1 p.2.1 p.2.2.1 p.2.2.2)
    (aux_sym_5420 (up aux_sym_3843 17 920) (aux_sym_5420 (up x.aux_sym_3724 17 920) (aux_sym_5420 (up aux_sym_3555 17 920) (up sz 17 920))))
  have aux_sym_4329 := aux_sym_212 (Y := (auxDef_10423 · S)) (fun F g (p : aux_sym_703 F S ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) => AuxNs6568.aux_lem_8227 aux_lem_4410 aux_sym_6483 aux_sym_6483.conj (aux_lem_7589 ⟨⟩) aux_sym_4696
    (AuxNs1620.aux_lem_26234 aux_sym_1298 aux_sym_407 aux_sym_4696) aux_sym_1203.good h_step_51542.alg h_step_51542.h_step_52678 (aux_sym_2832.aux_sym_7288.aux_lem_26770 aux_lem_4410.G aux_lem_4410.l aux_lem_4410.b aux_lem_23196) aux_sym_5108.hb aux_sym_5108.aux_sym_6549 g p.1.nm p.2.1 p.2.2.1
    p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) (aux_sym_5420 (up aux_sym_3843 18 930) (aux_sym_5420 (up mk 18 930) (aux_sym_5420 (up aux_sym_806 18 930) (aux_sym_5420 (up aux_sym_7872 18 930)
    (aux_sym_5420 (up aux_sym_3555 18 930) (aux_sym_5420 (up sz 18 930) (up aux_sym_3105 18 930)))))))
  have aux_sym_822 := aux_sym_5035 (aux_sym_6599.aux_sym_8875 aux_lem_4410 aux_lem_6225 aux_sym_4696 (AuxNs3166.aux_lem_7133 ⟨⟩) aux_lem_23196 aux_lem_10976) (up aux_sym_3843 16 901) mk
  have aux_sym_8829 := aux_sym_5035 (aux_sym_8829 aux_lem_4410 aux_lem_6225 aux_sym_6483 o.aux_sym_3763 (aux_lem_24665 ⟨⟩) (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_21762 ⟨⟩) (aux_lem_8087 ⟨⟩) (aux_lem_3631 ⟨⟩) h_step_55132.mod h_step_55132.rel h_step_55132.aux_sym_8219 h_step_55132.alg aux_sym_8625.alg
    (fun _ _ => AuxNs5269.aux_sym_162) aux_sym_7063) (up aux_sym_3843 18 931) (aux_sym_5420 (up pd 18 931) (aux_sym_5420 (up mk 18 931) (aux_sym_5420 (up aux_sym_1564 18 931) (aux_sym_5420 (up aux_sym_9830 18 931)
    (aux_sym_5420 (up aux_sym_5498 18 931) (aux_sym_5420 (up rel 18 931) (aux_sym_5420 (up fac 18 931) aux_sym_4329)))))))
  have zp : aux_sym_2504 19 1 (auxDef_2178 · S) := lo (m := 18) (i := 932) (aux_lem_11790 aux_lem_4410.h0) 1 1 (fun F g (p : _ ∧ _ ∧ _ ∧ _ ∧ _) =>
    aux_lem_28915 aux_lem_4410.h0 (aux_lem_7589 ⟨⟩) (aux_lem_24753 ⟨⟩) aux_sym_283 AuxNs5875.J.aux_sym_8578 (AuxNs893.A.all aux_sym_3620.aux_decl_371 (AuxNs3166.aux_lem_27564 ⟨⟩)) g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (aux_sym_5420 (up fac 18 932) (aux_sym_5420 (up aux_sym_7872 18 932) (aux_sym_5420 (up deg 18 932) (aux_sym_5420 (up aux_sym_822 18 932) aux_sym_8829))))
  have al : aux_sym_2504 20 0 (auxDef_3325 · S) := lo (m := 19) (i := 930) aux_lem_33227 0 1 (fun F _ (p : _ ∧ _ ∧ _) => aux_sym_10665.aux_lem_25066 aux_lem_4410 aux_sym_3620.aux_decl_371
    (AuxNs4663.aux_lem_19956 ⟨⟩) aux_lem_10622 aux_sym_407 aux_sym_1298 aux_sym_4696 aux_sym_4729.U.aux_sym_9569 (aux_sym_10665.aux_sym_10830 (AuxNs813.aux_lem_28377 ⟨⟩) aux_lem_6225.cone aux_lem_6225.lv aux_lem_6225.base (AuxNs813.aux_lem_25270 ⟨⟩) (AuxNs813.aux_lem_23234 ⟨⟩) S)
    aux_sym_7739 aux_sym_10224 (aux_lem_28371 aux_lem_24949) aux_lem_24949 p.1 p.2.1 p.2.2 aux_lem_6225 (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) AuxNs5875.J.aux_sym_110)
    (aux_sym_5420 (up aux_sym_3843 19 930) (aux_sym_5420 (up fac 19 930) (up zp 19 930)))
  have aux_sym_3798 := aux_sym_5035 (AuxNs6561.aux_lem_7432 aux_lem_4410 aux_lem_6225 aux_sym_3620.aux_decl_371 (AuxNs813.aux_lem_21660 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_25454 ⟨⟩) aux_sym_10224 aux_sym_8351 (fa 9 (by decide)) aux_sym_1298 aux_sym_4729.B.AuxNs3076.aux_sym_378 aux_sym_10448 aux_decl_90
    (AuxNs399.aux_decl_139 aux_sym_4729.B.AuxNs3076.aux_sym_378) (AuxNs399.aux_sym_9226 aux_lem_4410 aux_lem_6225 (aux_lem_14139 ⟨⟩) aux_sym_2804) aux_sym_5037 aux_decl_321) (up aux_sym_3843 16 920) (aux_sym_5420 (up x.aux_sym_8571 16 920) (up deg 16 920))
  have g := aux_sym_4729.J.aux_lem_28081 (m := 20) (by decide)
  obtain ⟨p, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := aux_sym_5420 (up aux_sym_3843 20 940) (aux_sym_5420 (up aux_sym_240 20 940) (aux_sym_5420 (up aux_sym_175 20 940) (aux_sym_5420 (up aux_sym_3798 20 940)
    (up al 20 940)))) _ g le_rfl
  exact AuxNs1125.aux_lem_27367 aux_sym_10224 aux_sym_9119 aux_sym_8351 aux_decl_279 aux_sym_9982 _ S p.aux_sym_8744
    (fun R r => (aux_sym_4729.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620
end AuxNs5875.J
