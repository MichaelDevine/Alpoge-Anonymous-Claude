import Proofs.Weierstrass.WeierstrassPolyMatrix3
import Proofs.Weierstrass.WeierstrassNumberFieldValuationNe

open aux_sym_5167.AuxNs404.AuxNs248

theorem aux_sym_5167.AuxNs404.AuxNs248.aux_lem_26095 {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    SerreUniformityRatAboveInternal (2 ^ 2 ^ l) ∧ weierstrassPolyAlgHomDef_2 (2 ^ 2 ^ l) :=
  weierstrass_prime_ne_zero_lem_2 hk hl

theorem serreUniformityRatAbove : SerreUniformityRatAboveInternal (2 ^ 2 ^ 161) :=
  (aux_lem_26095 (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem aux_lem_9333 : weierstrassPolyAlgHomDef_2 (2 ^ 2 ^ 161) :=
  (aux_lem_26095 (k := 150) (l := 161) (by norm_num) (by norm_num)).2
