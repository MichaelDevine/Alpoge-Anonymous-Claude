import Proofs.General.AuxLemmas1156
import Proofs.General.AuxLemmas1137
import Proofs.General.AuxLemmas1202
import Proofs.WittVector.WittMvpolyPolyEq14
import Proofs.NumberField.NumberFieldMvpolyNormLe
import Proofs.General.AuxLeLemmas44
import Proofs.Finset.FinsetSumLe
import Proofs.General.AuxLeLemmas45
import Proofs.MvPolynomial.MvpolyFinsetSumEq
import Proofs.NumberField.NumberFieldMvpolyMatrixLe9
import Proofs.NumberField.NumberFieldMvpolyRingHomEq8
import Proofs.WittVector.WittNumberFieldMvpoly40
import Proofs.WittVector.WittNumberFieldMvpolyEq4

namespace aux_sym_5167.AuxNs477

theorem aux_sym_229 : AuxNs1830 :=
  aux_lem_28072 aux_lem_24046 aux_lem_8415 aux_lem_3891 aux_decl_865 aux_lem_16993 aux_lem_27835 aux_lem_4784 aux_lem_14714

theorem aux_lem_31073 {B aux_sym_10515 aux_sym_2417 kf : ℕ → ℕ} {s q : ℕ} (hB : cardDef_25 B) (hO : cardDef_132 aux_sym_10515)
    (hc : auxDef_4770 q s aux_sym_2417 kf) (hq : 3 ≤ q) (d t : ℕ) :
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (auxDef_7021 auxDef_4765 B aux_sym_10515 s aux_sym_2417 kf d q t) :=
  aux_lem_1374 aux_sym_229 aux_lem_26390 aux_sym_9507.aux_lem_28115 aux_lem_3259 aux_lem_3891 hB hO hc hq d t

end aux_sym_5167.AuxNs477
