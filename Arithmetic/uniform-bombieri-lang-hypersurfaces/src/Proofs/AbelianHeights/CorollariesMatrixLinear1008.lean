module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart34

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type} [Field K] {W : WeierstrassCurve K}

def matrixLinearDef_1008 : W.toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

def matrixLinearDef_378 : W.toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

noncomputable def abelianHeightsDef_468 (W : WeierstrassCurve K) (x₀ y₀ : K) : K[X] :=
  2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) +
    C (y₀ ^ 2 + (y₀ + W.a₁ * x₀ + W.a₃) ^ 2) + C W.a₁ * (X - C x₀) * C (W.a₁ * x₀ + W.a₃) -
    2 * (C W.a₂ + X + C x₀) * (X - C x₀) ^ 2

noncomputable def prodDef_124 (S : Finset W.toAffine.Point) : K[X] :=
  ∏ T ∈ S, (X - C (matrixLinearDef_1008 T)) ^ 2

open Classical in
noncomputable def sumProdDef_10 (S : Finset W.toAffine.Point) : K[X] :=
  ∑ T ∈ S, abelianHeightsDef_468 W (matrixLinearDef_1008 T) (matrixLinearDef_378 T) * ∏ T' ∈ S.erase T, (X - C (matrixLinearDef_1008 T')) ^ 2

open Classical in
private theorem abelian_heights_eq_lem_760 {u v x₀ y₀ : K} (h : W.toAffine.Nonsingular u v)
    (hT : W.toAffine.Nonsingular x₀ y₀) (hx : u ≠ x₀) :
    (matrixLinearDef_1008 (.some u v h + .some x₀ y₀ hT) + matrixLinearDef_1008 (.some u v h + -.some x₀ y₀ hT)) *
      (u - x₀) ^ 2 = (abelianHeightsDef_468 W x₀ y₀).eval u := by
  have coeff_ne_zero_of_val_lem : u - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (W.toAffine.equation_iff u v).mp h.1
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [matrixLinearDef_1008, addX, slope_of_X_ne hx, negY, abelianHeightsDef_468, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * heq

theorem abelian_heights_ne_zero_lem_348 (S : Finset W.toAffine.Point) {u : K} (hu : ∀ T ∈ S, u ≠ matrixLinearDef_1008 T) :
    (prodDef_124 S).eval u ≠ 0 := by
  simp only [prodDef_124, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun T hT ↦ pow_ne_zero _ (sub_ne_zero.mpr (hu T hT))

open Classical in
theorem sum_mem_lem_810 (S : Finset W.toAffine.Point)
    (h0 : (0 : W.toAffine.Point) ∉ S) (hneg : ∀ T ∈ S, -T ∈ S) {u v : K}
    (h : W.toAffine.Nonsingular u v) (hu : ∀ T ∈ S, u ≠ matrixLinearDef_1008 T) :
    2 * (∑ T ∈ S, matrixLinearDef_1008 (.some u v h + T)) * (prodDef_124 S).eval u = (sumProdDef_10 S).eval u := by
  have hsym : ∑ T ∈ S, matrixLinearDef_1008 (.some u v h + -T) = ∑ T ∈ S, matrixLinearDef_1008 (.some u v h + T) :=
    Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hneg hneg (fun T _ ↦ neg_neg T)
      (fun T _ ↦ neg_neg T) (fun _ _ ↦ rfl)
  have h_step_hyp_18170 : ∀ T ∈ S, (matrixLinearDef_1008 (.some u v h + -T) + matrixLinearDef_1008 (.some u v h + T)) *
      (u - matrixLinearDef_1008 T) ^ 2 = (abelianHeightsDef_468 W (matrixLinearDef_1008 T) (matrixLinearDef_378 T)).eval u := by
    intro T hT
    rcases T with _ | ⟨x₀, y₀, hT'⟩
    · exact absurd hT h0
    · rw [add_comm]
      exact abelian_heights_eq_lem_760 h hT' (hu _ hT)
  rw [two_mul, ← congrArg (· + _) hsym, ← Finset.sum_add_distrib]
  simp only [prodDef_124, sumProdDef_10, eval_prod, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.mul_prod_erase S (fun T' ↦ (u - matrixLinearDef_1008 T') ^ 2) hT, ← mul_assoc, h_step_hyp_18170 T hT]

variable {K' : Type} [Field K'] (f : K →+* K') {W' : WeierstrassCurve K'}

open Classical in
theorem abelian_heights_eq_of_inj_lem_16 (m : W.toAffine.Point → W'.toAffine.Point) (hm : Function.Injective m)
    (hx : ∀ T, matrixLinearDef_1008 (m T) = f (matrixLinearDef_1008 T)) (S : Finset W.toAffine.Point) :
    prodDef_124 (S.image m) = (prodDef_124 S).map f := by
  simp only [prodDef_124, Finset.prod_image hm.injOn, hx, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

open Classical in
theorem abelian_heights_eq_of_inj_lem_6 (hW : W.map f = W') (m : W.toAffine.Point → W'.toAffine.Point)
    (hm : Function.Injective m) (hx : ∀ T, matrixLinearDef_1008 (m T) = f (matrixLinearDef_1008 T))
    (hy : ∀ T, matrixLinearDef_378 (m T) = f (matrixLinearDef_378 T)) (S : Finset W.toAffine.Point) :
    sumProdDef_10 (S.image m) = (sumProdDef_10 S).map f := by
  subst hW
  simp only [sumProdDef_10, Finset.sum_image hm.injOn, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.image_erase hm, Finset.prod_image fun _ _ _ _ hab ↦ hm hab]
  simp only [hx, hy, abelianHeightsDef_468, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_ofNat,
    map_add, map_mul, map_pow]

end Corollaries
