import Proofs.General.AuxLemmas1609
import Proofs.NumberField.NumberFieldFinrankFinset8
import Proofs.General.AuxLemmas1613
import Proofs.Matrix.MatrixComplex24
import Proofs.General.AuxLemmas1530
import Proofs.Matrix.MatrixSubmoduleLinearMapEq28
import Proofs.Matrix.MatrixSubmoduleComplexEqZero2
import Proofs.General.AuxLemmas1587
import Proofs.General.AuxLemmas1491
import Proofs.MvPolynomial.MvpolyMatrixSubmodule65
import Proofs.MvPolynomial.MvpolyMatrixComplex70
import Proofs.Matrix.MatrixDetLinearMapEq18
import Proofs.Polynomial.PolyMatrixSubmoduleEq21
import Proofs.General.AuxLemmas1487
import Proofs.Matrix.MatrixLinearMapComplexLe6
import Proofs.Matrix.MatrixSubmoduleRingHomExists

set_option autoImplicit false
namespace AuxNs5875.J
open aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_10509
open aux_sym_4729 (AuxStruct114 aux_sym_8270)
open aux_sym_4729.K.AuxNs366 AuxNs893.J
theorem aux_sym_7690 : aux_sym_2504 6 1 auxDef_9637 := fun _ g _ => AuxNs3427.aux_sym_7690 g aux_sym_6483.pd (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_28979 ⟨⟩) AuxNs4002.aux_sym_8060 AuxNs4002.aux_sym_1139
theorem aux_sym_240 : aux_sym_2504 6 2 auxDef_9501 := aux_sym_212 (i := 1) (fun _ g (p : _ ∧ _) => E.aux_lem_8611 aux_lem_4410 g p.1 p.2) (aux_sym_5420 (fun _ g _ => aux_sym_4729.aux_sym_3388.AuxNs3427.aux_sym_3129 g) aux_sym_7690)
theorem aux_sym_10224 : complexDef_563 := aux_sym_10759.aux_sym_10224 aux_lem_4410 (AuxNs5269.aux_sym_10509.aux_decl_371 (by decide))
theorem aux_sym_7649 : aux_sym_2281.auxDef_12162 := aux_sym_2281.AuxNs3645.aux_sym_7649 AuxNs4002.aux_sym_8060 AuxNs4002.aux_sym_1139
theorem aux_sym_2804 : AuxNs399.AuxNs6120 := AuxNs399.aux_sym_2804 aux_lem_4410 aux_lem_6225 (aux_lem_14139 ⟨⟩)
theorem aux_decl_90 : AuxNs399.auxDef_1705 := AuxNs399.aux_decl_90 aux_lem_4410 aux_lem_23196 aux_sym_6671.aux_sym_10278.T.aux_lem_19164
theorem aux_sym_5037 : AuxNs399.AuxNs5946 := AuxNs399.aux_sym_5037 aux_lem_4410 aux_lem_6225 (aux_lem_14139 ⟨⟩) (aux_lem_11940 ⟨⟩) (aux_lem_32099 ⟨⟩) aux_sym_2804
theorem aux_lem_8373 (sep : AuxNs399.auxDef_13919) : subgroupComplexDef_6 := by
  have li := aux_sym_4729.B.AuxNs3076.aux_sym_378
  have aux_sym_3836 := aux_sym_4729.B.aux_sym_680 li
  have sp := aux_sym_4729.B.AuxNs3076.aux_sym_5615 li
  have aux_sym_641 := aux_sym_6671.aux_sym_10278.R.aux_sym_7605 aux_sym_4729.B.J.aux_lem_27885 aux_sym_6671.aux_sym_10278.aux_lem_7671
  have aux_sym_3644 := aux_sym_4729.B.AuxNs4604.aux_lem_10039 (AuxNs4663.aux_lem_31696 ⟨⟩) (AuxNs4663.aux_lem_4039 ⟨⟩) (AuxNs4663.aux_lem_5569 ⟨⟩) (AuxNs4663.aux_lem_28979 ⟨⟩) (AuxNs4663.aux_lem_28737 ⟨⟩) (AuxNs4663.aux_lem_9904 ⟨⟩) (AuxNs4663.aux_lem_12675 ⟨⟩) AuxNs4002.aux_sym_8060 AuxNs4002.aux_sym_1139 li
    (aux_sym_4729.B.AuxNs4604.den (AuxNs4663.aux_lem_31696 ⟨⟩) (AuxNs4663.aux_lem_28979 ⟨⟩) (AuxNs4663.aux_lem_9904 ⟨⟩) (aux_sym_9078.aux_sym_7320.aux_lem_1362 (AuxNs4663.aux_lem_28737 ⟨⟩) aux_sym_9078.aux_lem_31111)) aux_sym_9078.aux_lem_31111
  have aux_sym_5928 : aux_sym_2504 6 1 auxDef_10081 := fun _ g _ => E.aux_sym_5928 aux_lem_4410 g
  have aux_sym_3589 : aux_sym_2504 6 1 auxDef_11598 := fun F g _ => aux_sym_8984.aux_lem_19042 aux_lem_4410 aux_lem_6225 AuxNs4002.aux_sym_8060 aux_sym_7739 aux_lem_23196 aux_sym_8625.good aux_sym_1298 aux_sym_3836 (aux_sym_4729.B.AuxNs1202.aux_sym_407 aux_sym_9078.aux_lem_20946 aux_sym_9078.aux_lem_13601)
    aux_sym_6671.aux_sym_10278.T.aux_lem_19164 aux_sym_3644 F g
  have g := aux_sym_4729.J.aux_lem_28081 (m := 6) le_rfl
  have g2 := aux_sym_4729.J.aux_lem_27188 g 2
  obtain ⟨a, b, c⟩ := aux_sym_5420 aux_sym_240 (aux_sym_5420 (up aux_sym_5928 6 2) (up aux_sym_3589 6 2)) _ g le_rfl
  exact aux_lem_1381 aux_decl_279 _ g2 (fun R r => (aux_sym_4729.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) a b c
    (AuxNs399.aux_sym_2263 aux_lem_4410 aux_lem_6225 (aux_lem_14139 ⟨⟩) aux_sym_2804 aux_lem_23196 li aux_sym_3836 sp aux_sym_641 aux_sym_6671.aux_sym_10278.T.aux_lem_19164 _ g2)
    (AuxNs399.MvpolyMatrixNs25.aux_lem_11739 aux_lem_4410 aux_lem_6225 aux_sym_3620.aux_decl_371 (aux_lem_15462 ⟨⟩) (aux_lem_7589 ⟨⟩) aux_sym_10224 (aux_sym_2832.aux_sym_604.AuxNs1402.aux_decl_389 aux_lem_4410.G aux_lem_4410.l aux_lem_4410.k aux_lem_4410.b aux_lem_23196 aux_sym_2362.alg aux_sym_6272.pair) (aux_lem_5606 aux_sym_4293) aux_sym_7649
      aux_decl_90 (AuxNs399.aux_decl_349 aux_lem_6225.lv aux_lem_23196 aux_sym_3836 sp aux_sym_641 aux_sym_6671.aux_sym_10278.T.aux_lem_19164) (AuxNs399.aux_decl_139 li) aux_sym_5037 sep
      (AuxNs399.aux_sym_4628.aux_lem_10995 (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_28979 ⟨⟩) aux_lem_4410.l.aux_sym_8447 AuxNs4002.aux_sym_8060 aux_sym_1298) _ g2)
end AuxNs5875.J
