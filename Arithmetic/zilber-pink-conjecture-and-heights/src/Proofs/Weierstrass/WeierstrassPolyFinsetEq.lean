import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassPolyRingHomInjective
import Proofs.Weierstrass.WeierstrassNumberFieldValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.C.AuxNs975

open Polynomial WeierstrassCurve.Affine aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

theorem aux_eq_lem_12113 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    V.aux_sym_9676 l C = l * ∏ T ∈ (aux_lem_24202 l C).toFinset, (l / aux_sym_10735 T ^ 2) := by
  rw [V.aux_sym_9676, finprod_mem_eq_finite_toFinset_prod _ (aux_lem_24202 l C)]

theorem aux_eq_lem_9345 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    aux_sym_10647 l C = ∏ T ∈ (aux_lem_24202 l C).toFinset, (X - Polynomial.C (aux_sym_10735 T)) := by
  rw [aux_sym_10647, finprod_mem_eq_finite_toFinset_prod _ (aux_lem_24202 l C)]

theorem coeff_prod_eq_lem_8 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (aux_sym_10647 l C).coeff 0 = ∏ T ∈ (aux_lem_24202 l C).toFinset, (-aux_sym_10735 T) := by
  rw [coeff_zero_eq_eval_zero, aux_eq_lem_9345, eval_prod]
  simp

theorem card_coeff_eq_lem (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    V.aux_sym_9676 l C = l * (l ^ (aux_lem_24202 l C).toFinset.card / ((aux_sym_10647 l C).coeff 0) ^ 2) := by
  rw [aux_eq_lem_12113, coeff_prod_eq_lem_8, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq aux_sym_1797] in
theorem sum_prod_eq_of_finset_lem_3 {ι : Type} (w : AddValuation aux_sym_1797 (WithTop ℤ)) (s : Finset ι) (g : ι → aux_sym_1797) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end aux_sym_8266.C.AuxNs975

namespace aux_sym_8266.C

open Polynomial aux_sym_8266.V.WeierstrassPolyNs4 aux_sym_8266.C.AuxNs975

theorem aux_lem_3853 : subfieldCoeffDef_2 := by
  intro aux_sym_1797 _ _ _ l _ _ C _ _ K0 hl aux_sym_8282
  rw [card_coeff_eq_lem]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (aux_sym_8282 0) _))

theorem aux_lem_22664 : auxDef_7211 := by
  intro aux_sym_1797 _ _ _ w l _ _ C _ hx
  rw [aux_eq_lem_12113, aux_lem_198, AddValuation.map_mul, sum_prod_eq_of_finset_lem_3]
  have key : ∀ T ∈ (aux_lem_24202 l C).toFinset, w (l / aux_sym_10735 T ^ 2) = w l := by
    intro T hT
    have h0 : w (aux_sym_10735 T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end aux_sym_8266.C
