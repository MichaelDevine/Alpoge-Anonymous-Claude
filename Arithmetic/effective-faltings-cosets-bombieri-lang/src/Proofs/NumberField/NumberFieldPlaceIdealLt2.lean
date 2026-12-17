module
public import Proofs.NumberField.NumberFieldPlaceMatrixDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380.AuxNs5888
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem lt_of_place_lem_26 (v : FinitePlace K) : 0 < placeIdealDef_2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold placeIdealDef_2
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem exp_prod_mem_of_place_lem {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
    (aux_sym_5389 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeIdealDef_2 v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (lt_of_place_lem_26 v), zpow_neg, zpow_natCast]

end aux_sym_5167.AuxNs191.AuxNs380.AuxNs5888
