import Proofs.General.AuxLemmas1558
import Proofs.General.AuxLemmas1573
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe16
import Proofs.MvPolynomial.MvpolyPolyIdeal43
import Proofs.MvPolynomial.MvpolySubmoduleComplexSubset
import Proofs.Finset.SubgroupFinsetIff2
import Proofs.MvPolynomial.MvpolyMatrixComplex103
import Proofs.Matrix.MatrixSubmoduleLinearMapMem11
import Proofs.Matrix.MatrixComplexFinset21

set_option autoImplicit false
namespace AuxNs5875.J
open aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_10509 AuxNs5875.Q
open aux_sym_4729.K.AuxNs366 AuxNs893.J
theorem aux_lem_29425 : aux_sym_2504 6 (1 + 2) auxDef_12373 := aux_sym_212 (X := auxDef_9501) (fun F g em n D μ₀ h R N b s aux_sym_3759 l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := AuxNs4028.aux_lem_3225 aux_lem_4410 aux_lem_6225 aux_sym_1298 aux_sym_8625.good F g n D μ₀ h γ r B 𝔲 e _ N s1 aux_sym_3759 (l.trans (aux_lt_lem_777 g R).le)
  have u : F (F R) ≤ aux_sym_4729.aux_sym_8270 F R := aux_le_lem_8743 (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', AuxNs1125.aux_sym_3644 s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) aux_sym_240
theorem aux_lem_32311 {S : aux_sym_10109} (x : AuxStruct269 S) : AuxNs1028 := by
  have hx := aux_sym_5035 (MvpolySubmoduleNs4.aux_decl_42 aux_lem_4410 aux_lem_10622 aux_sym_407 aux_sym_1298 aux_sym_4696 aux_sym_10224) (up (aux_sym_3843 x) 19 930) (aux_lem_3451 x).1
  have aux_sym_638 := aux_sym_212 (X := (aux_sym_703 · S)) (Y := (auxDef_4220 · S)) (fun F g p => aux_sym_9152.aux_sym_138 aux_lem_4410 aux_lem_6225 (aux_lem_14139 ⟨⟩) aux_sym_2804 (AuxNs813.aux_lem_21660 ⟨⟩) aux_decl_90
    (AuxNs399.aux_decl_139 aux_sym_4729.B.AuxNs3076.aux_sym_378) F S g p.nm) (aux_sym_3843 x)
  have sz : aux_sym_2504 6 1 auxDef_5043 := fun _ g _ => AuxNs4861.aux_sym_7318 aux_lem_4410 (aux_lem_7589 ⟨⟩) (aux_lem_25454 ⟨⟩) aux_sym_1298 aux_sym_4729.B.AuxNs3076.aux_sym_378 aux_sym_6671.aux_sym_2902.aux_sym_5562.aux_sym_4836 g
  have g := aux_sym_4729.J.aux_lem_28081 (m := 19) (by decide)
  obtain ⟨p, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := aux_sym_5420 (up (aux_sym_3843 x) 19 940) (aux_sym_5420 (up aux_lem_29425 19 940) (aux_sym_5420 (up aux_sym_175 19 940) (aux_sym_5420 (up (aux_lem_3451 x).2 19 940)
    (aux_sym_5420 (up hx 19 940) (aux_sym_5420 (up aux_sym_638 19 940) (up sz 19 940)))))) _ g le_rfl
  exact aux_lem_26718 aux_sym_3620.aux_decl_371 (aux_lem_7151 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_25454 ⟨⟩) MvpolyPolyNs86.aux_sym_7755 (SubgroupFinsetNs.opt aux_lem_4410 (aux_lem_24665 ⟨⟩) aux_lem_6225.base
    (aux_lem_7589 ⟨⟩) (aux_lem_11215 ⟨⟩) (aux_lem_25454 ⟨⟩) (aux_lem_18296 ⟨⟩) (aux_lem_14139 ⟨⟩) (aux_lem_7151 ⟨⟩) (aux_lem_1332 ⟨⟩) (aux_lem_1081 ⟨⟩) (aux_lem_28071 ⟨⟩) (aux_lem_19035 ⟨⟩) (aux_lem_6815 ⟨⟩) (aux_lem_13943 ⟨⟩) (aux_lem_6032 ⟨⟩)) aux_sym_10224 aux_sym_8351 p.aux_sym_8744.toAuxStruct114
    (fun R r => (aux_sym_4729.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 aux_sym_3922
theorem aux_sym_6661 (h : AuxNs3007.AuxNs4553) : AuxNs1028 := (aux_sym_4729.aux_exists_lem_475 (ComplexNs.aux_lem_1852 ⟨h⟩)).elim fun S n => aux_lem_32311 (aux_lem_15768 ⟨h⟩ S n)
end AuxNs5875.J
