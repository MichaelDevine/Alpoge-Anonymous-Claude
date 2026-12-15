import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.VAbs186
import Proofs.AbelianHeights.AbelianHeightsLogDerivNsLogDerivInjNeZero
import Proofs.AbelianHeights.CInjExistsPred34

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.C.AbelianHeightsNs78

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]

theorem prod_mem_lem_284 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    V.artinGaloisDef_1432 l C = l * ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (l / wittSubspaceDef_1026 T ^ 2) := by
  rw [V.artinGaloisDef_1432, finprod_mem_eq_finite_toFinset_prod _ (abelian_heights_finite_lem_8 l C)]

theorem poly_prod_mem_lem_4 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    CoreArithmeticNs3878 l C = ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (X - Polynomial.C (wittSubspaceDef_1026 T)) := by
  rw [CoreArithmeticNs3878, finprod_mem_eq_finite_toFinset_prod _ (abelian_heights_finite_lem_8 l C)]

theorem coeff_prod_mem_lem_8 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (CoreArithmeticNs3878 l C).coeff 0 = ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (-wittSubspaceDef_1026 T) := by
  rw [coeff_zero_eq_eval_zero, poly_prod_mem_lem_4, eval_prod]
  simp

theorem card_coeff_eq_lem_6 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    V.artinGaloisDef_1432 l C = l * (l ^ (abelian_heights_finite_lem_8 l C).toFinset.card / ((CoreArithmeticNs3878 l C).coeff 0) ^ 2) := by
  rw [prod_mem_lem_284, coeff_prod_mem_lem_8, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq towerBound] in
theorem sum_prod_mem_lem_8 {ι : Type} (w : AddValuation towerBound (WithTop ℤ)) (s : Finset ι) (g : ι → towerBound) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end AbelianHeightsNs446.C.AbelianHeightsNs78

namespace AbelianHeightsNs446.C

open Polynomial AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2 AbelianHeightsNs446.C.AbelianHeightsNs78

theorem abelian_heights_eq_lem_350 : IsCoeffNeZeroPred8 := by
  intro towerBound _ _ _ l _ _ C _ _ K0 hl matrix_linear_eq_lem_10524
  rw [card_coeff_eq_lem_6]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (matrix_linear_eq_lem_10524 0) _))

theorem abelian_heights_mem_lem_98 : IsAbelianHeightsNeZeroPred48 := by
  intro towerBound _ _ _ w l _ _ C _ hx
  rw [prod_mem_lem_284, card_eq_lem_2, AddValuation.map_mul, sum_prod_mem_lem_8]
  have key : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, w (l / wittSubspaceDef_1026 T ^ 2) = w l := by
    intro T hT
    have h0 : w (wittSubspaceDef_1026 T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end AbelianHeightsNs446.C
