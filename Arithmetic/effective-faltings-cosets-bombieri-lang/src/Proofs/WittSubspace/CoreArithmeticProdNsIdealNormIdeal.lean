module
public import Proofs.WittSubspace.Subspace2WittSubspaceNs1120

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2.CoreArithmeticProdNs
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem ideal_norm_ideal_ne_zero_of_fin_place_lem_6 (v : FinitePlace K) : 0 < finPlaceIdealNormIdealDef v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold finPlaceIdealNormIdealDef
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem exp_prod_mem_of_inf_place_fin_place_lem {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
    (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finPlaceIdealNormIdealDef v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (ideal_norm_ideal_ne_zero_of_fin_place_lem_6 v), zpow_neg, zpow_natCast]

end Arithmetic2.Roth.Subspace2.CoreArithmeticProdNs
