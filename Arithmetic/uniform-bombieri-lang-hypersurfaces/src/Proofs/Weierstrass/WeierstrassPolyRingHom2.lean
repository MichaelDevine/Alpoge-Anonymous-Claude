module
public import Proofs.Weierstrass.WeierstrassRingHomEq

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type} [Field K] {W : WeierstrassCurve K}

def aux_sym_6969 : W.toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

def auxDef_3203 : W.toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

noncomputable def weierstrassPolyDef (W : WeierstrassCurve K) (x₀ y₀ : K) : K[X] :=
  2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) +
    C (y₀ ^ 2 + (y₀ + W.a₁ * x₀ + W.a₃) ^ 2) + C W.a₁ * (X - C x₀) * C (W.a₁ * x₀ + W.a₃) -
    2 * (C W.a₂ + X + C x₀) * (X - C x₀) ^ 2

noncomputable def polyFinsetProdDef_15 (S : Finset W.toAffine.Point) : K[X] :=
  ∏ T ∈ S, (X - C (aux_sym_6969 T)) ^ 2

open Classical in
noncomputable def polyFinsetSumDef_9 (S : Finset W.toAffine.Point) : K[X] :=
  ∑ T ∈ S, weierstrassPolyDef W (aux_sym_6969 T) (auxDef_3203 T) * ∏ T' ∈ S.erase T, (X - C (aux_sym_6969 T')) ^ 2

open Classical in
private theorem eval_eq_lem_28 {u v x₀ y₀ : K} (h : W.toAffine.Nonsingular u v)
    (hT : W.toAffine.Nonsingular x₀ y₀) (hx : u ≠ x₀) :
    (aux_sym_6969 (.some u v h + .some x₀ y₀ hT) + aux_sym_6969 (.some u v h + -.some x₀ y₀ hT)) *
      (u - x₀) ^ 2 = (weierstrassPolyDef W x₀ y₀).eval u := by
  have aux_sym_8036 : u - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (W.toAffine.equation_iff u v).mp h.1
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [aux_sym_6969, addX, slope_of_X_ne hx, negY, weierstrassPolyDef, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * heq

theorem eval_ne_zero_of_finset_lem_3 (S : Finset W.toAffine.Point) {u : K} (hu : ∀ T ∈ S, u ≠ aux_sym_6969 T) :
    (polyFinsetProdDef_15 S).eval u ≠ 0 := by
  simp only [polyFinsetProdDef_15, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun T hT ↦ pow_ne_zero _ (sub_ne_zero.mpr (hu T hT))

open Classical in
theorem eval_sum_eq_of_finset_lem (S : Finset W.toAffine.Point)
    (h0 : (0 : W.toAffine.Point) ∉ S) (hneg : ∀ T ∈ S, -T ∈ S) {u v : K}
    (h : W.toAffine.Nonsingular u v) (hu : ∀ T ∈ S, u ≠ aux_sym_6969 T) :
    2 * (∑ T ∈ S, aux_sym_6969 (.some u v h + T)) * (polyFinsetProdDef_15 S).eval u = (polyFinsetSumDef_9 S).eval u := by
  have hsym : ∑ T ∈ S, aux_sym_6969 (.some u v h + -T) = ∑ T ∈ S, aux_sym_6969 (.some u v h + T) :=
    Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hneg hneg (fun T _ ↦ neg_neg T)
      (fun T _ ↦ neg_neg T) (fun _ _ ↦ rfl)
  have h_step_16059 : ∀ T ∈ S, (aux_sym_6969 (.some u v h + -T) + aux_sym_6969 (.some u v h + T)) *
      (u - aux_sym_6969 T) ^ 2 = (weierstrassPolyDef W (aux_sym_6969 T) (auxDef_3203 T)).eval u := by
    intro T hT
    rcases T with _ | ⟨x₀, y₀, hT'⟩
    · exact absurd hT h0
    · rw [add_comm]
      exact eval_eq_lem_28 h hT' (hu _ hT)
  rw [two_mul, ← congrArg (· + _) hsym, ← Finset.sum_add_distrib]
  simp only [polyFinsetProdDef_15, polyFinsetSumDef_9, eval_prod, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.mul_prod_erase S (fun T' ↦ (u - aux_sym_6969 T') ^ 2) hT, ← mul_assoc, h_step_16059 T hT]

variable {K' : Type} [Field K'] (f : K →+* K') {W' : WeierstrassCurve K'}

open Classical in
theorem eq_of_finset_lem_327 (m : W.toAffine.Point → W'.toAffine.Point) (hm : Function.Injective m)
    (hx : ∀ T, aux_sym_6969 (m T) = f (aux_sym_6969 T)) (S : Finset W.toAffine.Point) :
    polyFinsetProdDef_15 (S.image m) = (polyFinsetProdDef_15 S).map f := by
  simp only [polyFinsetProdDef_15, Finset.prod_image hm.injOn, hx, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

open Classical in
theorem eq_of_finset_lem_54 (hW : W.map f = W') (m : W.toAffine.Point → W'.toAffine.Point)
    (hm : Function.Injective m) (hx : ∀ T, aux_sym_6969 (m T) = f (aux_sym_6969 T))
    (hy : ∀ T, auxDef_3203 (m T) = f (auxDef_3203 T)) (S : Finset W.toAffine.Point) :
    polyFinsetSumDef_9 (S.image m) = (polyFinsetSumDef_9 S).map f := by
  subst hW
  simp only [polyFinsetSumDef_9, Finset.sum_image hm.injOn, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.image_erase hm, Finset.prod_image fun _ _ _ _ hab ↦ hm hab]
  simp only [hx, hy, weierstrassPolyDef, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_ofNat,
    map_add, map_mul, map_pow]

end AuxNs3019
