import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.PolynomialRingsNs1214
open Matrix MvPolynomial PureShimura.AbelianHeightsNs16
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

theorem norm_integral_eq_of_measurable_lem : IsMatrixLinearEqPred548 := fun lv ho nu D M κ _ θ 𝒯 _ _ bs Λ w ⟨le, artin_galois_mem_lem_526⟩ => by
  classical
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := bs.full
  have K := (nu D).2 (D.core_arithmetic_eq_of_matrix_lem_476 M) fun _ v => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv v)
  have := Fintype.ofFinite (D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M))
  refine ⟨w * Fintype.card (D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)), fun ι _ u h => ?_⟩
  let sl := fun i (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) => CoreArithmeticNs192.MatrixLinearNs1270.mvpoly_poly_eq_lem_1152 (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => arithmeticAction γ.1) (fun γ => D.detDef_26 (IsAbsPropPred2 D γ.1)) w (u i) γ
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl i γ (arithmeticAction δ.1 y) = D.detDef_26 (IsAbsPropPred2 D δ.1) y ^ w * sl i (γ * δ) y := fun i γ δ y v => by
    simp only [sl, CoreArithmeticNs192.MatrixLinearNs1270.mvpoly_poly_eq_lem_1152]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.detDef_26 _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.mvpoly_poly_matrix_exists_lem_12 δ v))]
  have s0 : ∀ i (s : D.core_arithmetic_eq_of_matrix_lem_476 M), s.1 ∈ Λ → ∀ y ∈ D.X, sl i s y = u i y := fun i s t y v =>
    (div_eq_iff (pow_ne_zero _ (K.mvpoly_poly_matrix_exists_lem_12 s v))).2 (((h i).2 s.1 t y v).trans (mul_comm _ _))
  have s2 : ∀ i (γ : D.core_arithmetic_eq_of_matrix_lem_476 M), ∀ y ∈ D.X, sl i (γ : _ ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)).out⁻¹ y = sl i γ⁻¹ y := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)) γ
    refine mul_left_cancel₀ (pow_ne_zero w (K.mvpoly_poly_matrix_exists_lem_12 γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have witt_subspace_eq_lem_2272 : ∀ i γ, sl i γ ∈ finrankDef_12 D := fun i γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (matrix_linear_mem_lem_348 ho (polynomial_rings_eq_lem_90 lv γ.2) (h i).1) (pow_mem (matrix_linear_mem_lem_2300 (k := 1) nu (prod_mem_lem_170 ((ho D).1 _) fun y v => K.mvpoly_poly_matrix_exists_lem_12 γ v)
      (val_abs_le_lem_4.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.threeSiteGhzOrWittVar γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.mvpoly_poly_matrix_exists_lem_12 γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) w)
    rwa [inv_pow] at this
  let R : MvPolynomial ι (finrankDef_12 D) := ∏ q : _ ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M), (∑ i, X i * C ⟨_, witt_subspace_eq_lem_2272 i q.out⁻¹⟩) ^ k
  let ev := fun y => (Pi.evalRingHom (fun _ => ℂ) y).comp (finrankDef_12 D).subtype
  have r : ∀ y, map (ev y) R = ∏ q : _ ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M), (∑ i, X i * C (sl i q.out⁻¹ y)) ^ k := fun y => by
    simp only [R, map_prod, map_pow, map_sum, map_mul, map_X, map_C]; rfl
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun m => (matrixLinearDef_580 (w * Fintype.card (D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M))) (R.coeff m).1).1 ⟨(R.coeff m).2, fun δ t y v => by
    refine (coeff_map (ev _) R m).symm.trans (Eq.trans (congrArg (fun p : MvPolynomial ι ℂ => p.coeff m) ?_) ((coeff_C_mul ..).trans (congrArg _ (coeff_map (ev y) R m))))
    rw [r, r, mul_left_comm, pow_mul, pow_mul, map_pow, map_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 M)) _ _ fun q => ?_
    rw [← mul_pow, Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine congrArg (· ^ k) (Finset.sum_congr rfl fun i _ => ?_)
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, map_mul, mul_left_comm]
    rfl⟩
  have c : ∀ m, (∑ m ∈ R.support, monomial m (Q m)).coeff m = if m ∈ R.support then Q m else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨∑ m ∈ R.support, monomial m (Q m), fun m => ?_, fun a y v => ?_⟩
  · rw [c]; split_ifs; exacts [witt_subspace_eq_lem_336 m, isHomogeneous_zero ..]
  rw [show map (eval (θ y)) _ = map (ev y) R from MvPolynomial.ext _ _ fun m => by
    rw [coeff_map, coeff_map, c]
    split_ifs with o
    exacts [(core_arithmetic_exists_lem_182 m y v).symm, by rw [notMem_support_iff.1 o, map_zero, map_zero]], r]
  simp only [map_prod, map_pow, map_sum, map_mul, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff linear_recurrence_eq_lem_476.ne']
  have z : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, ∑ i, a i * sl i γ y = 0 ↔ ∑ i, a i * u i (arithmeticAction γ.1 y) = 0 := fun γ => by
    simp only [sl, CoreArithmeticNs192.MatrixLinearNs1270.mvpoly_poly_eq_lem_1152, ← mul_div_assoc, ← Finset.sum_div, div_eq_zero_iff, pow_ne_zero w (K.mvpoly_poly_matrix_exists_lem_12 γ v), or_false]
  exact ⟨fun ⟨q, e⟩ => ⟨_, q.out⁻¹.2, (z _).1 e⟩, fun ⟨γ, t, e⟩ => ⟨(⟨γ, t⟩⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 M), by
    simp only [s2 _ _ y v, inv_inv]; exact (z ⟨γ, t⟩).2 e⟩⟩

end PureShimura.MatrixLinearNs44.PolynomialRingsNs1214
