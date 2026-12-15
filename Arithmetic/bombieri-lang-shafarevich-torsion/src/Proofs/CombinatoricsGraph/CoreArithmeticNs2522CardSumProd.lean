import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart3
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix PolynomialRingsNs410

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem card_sum_prod_eq_lem_2 (hW : MatrixLinearNs1282 W) (r₀ : r ≠ 0) : ∃ c : MatrixLinearNs1568 (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, mvpoly_poly_eq_lem_4 1 (β j) (CoreArithmeticNs1748 W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (IsConvexMeasureExistsPred2 b) δ) * ∏ j, mvpoly_poly_eq_lem_4 1 (β j - δ + IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (polynomial_rings_eq_lem_4538 hW r₀).norm_sum_exists_of_card_lem
  have dense : DenseRange (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.artin_galois_prop_lem_1672.cont_eq_lem_16
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, CoreArithmeticNs1748 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (IsConvexMeasureExistsPred2 b) (∑ j, a j)) * ∏ i, CoreArithmeticNs1748 W (a i + IsConvexMeasureExistsPred2 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin h) → V (Fin h)) matrix_linear_eq_zero_lem_906
    have sum : linear_recurrence_eq_of_computable_lem (∑ j, a j) = ∑ j, linear_recurrence_eq_of_computable_lem (a j) := map_sum ρ _ _
    have sub (u v) : linear_recurrence_eq_of_computable_lem (u - v) = linear_recurrence_eq_of_computable_lem u - linear_recurrence_eq_of_computable_lem v := map_sub ρ u v
    have form (u v : PolynomialRingsStruct384 (Fin h)) : ((IsMatrixSumEqPred2 u v : ℚ) : ℂ) = sym (linear_recurrence_eq_of_computable_lem u) (linear_recurrence_eq_of_computable_lem v) := by rw [core_arithmetic_eq_lem_15624, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, core_arithmetic_lt_lem_550, sum, matrix_linear_eq_zero_lem_906, core_arithmetic_lt_lem_436, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ matrix_eq_zero_lem_168 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq matrix_eq_zero_lem_168).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => CoreArithmeticNs1748 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => CoreArithmeticNs1748 W (A j - B + (β j - δ) + IsConvexMeasureExistsPred2 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [mvpoly_poly_eq_lem_4, Finset.prod_mul_distrib, ← sum_prod_mem_lem_24, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) matrix_linear_eq_lem_10454 (fun t a b => matrix_linear_eq_lem_5380 a b t) matrix_linear_eq_lem_9632
    fun t a b => matrix_linear_eq_lem_7888 a b t
  have : ∑ j, σ (β j) (A j) + σ (IsConvexMeasureExistsPred2 b) ((r : ℝ) • -(B + δ)) = -r * σ (IsConvexMeasureExistsPred2 b) δ + ∑ j, σ (β j - δ + IsConvexMeasureExistsPred2 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def combinatoricsGraphDef_254 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (core_arithmetic_eq_lem_118 k) fun a b => by rw [core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]

theorem combinatorics_graph_eq_lem_2594 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : core_arithmetic_eq_lem_118 (r * k) (k • l) = core_arithmetic_eq_lem_118 r l := by
  rw [core_arithmetic_eq_lem_118, ← natCast_zsmul, matrix_linear_eq_zero_lem_1018, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), core_arithmetic_eq_lem_118]

theorem combinatorics_graph_exists_lem_234 (l) : coreArithmeticDef_1590 W κ k (-z) l = coreArithmeticDef_1590 W κ k z (-l) := by
  rw [coreArithmeticDef_1590, coreArithmeticDef_1590, show core_arithmetic_eq_lem_118 k (-l) = -core_arithmetic_eq_lem_118 k l from map_neg (combinatoricsGraphDef_254 h k) l, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4,
    ← complex_analytic_eq_lem_968, neg_add, neg_neg, matrix_linear_eq_zero_lem_214, matrix_linear_eq_lem_13944, matrix_linear_eq_lem_13944, neg_neg, matrix_linear_eq_zero_lem_214]

namespace CoreArithmeticNs76

theorem combinatorics_graph_exists_lem (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * coreArithmeticDef_1590 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.artin_galois_ne_zero_lem (x := core_arithmetic_eq_lem_118 (r * k) l) (matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [coreArithmeticDef_1590, show core_arithmetic_eq_lem_118 _ (l + k • p) = core_arithmetic_eq_lem_118 _ l + core_arithmetic_eq_lem_118 _ (k • p) from map_add (combinatoricsGraphDef_254 h _) _ _,
    combinatorics_graph_eq_lem_2594 k₀, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add]
  simpa [torus_fourier_ne_zero_lem] using e

theorem sum_prod_mem_lem_18 (b : CoreArithmeticNs76 r W κ R) (hW : MatrixLinearNs1282 W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : MatrixLinearNs1568 (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, coreArithmeticDef_1590 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, coreArithmeticDef_1590 W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := card_sum_prod_eq_lem_2 hW r₀
  let t := combinatoricsGraphDef_254 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : MatrixLinearNs1568 (Fin h) r) (i) : core_arithmetic_eq_lem_118 (r * k) (l i - d + k • up c) = t (l i) - t d + IsConvexMeasureExistsPred2 c := by
    rw [witt_eq_of_prime_lem_20, ← map_sub, ← core_arithmetic_eq_lem_118, ← show t (k • up c) = _ from combinatorics_graph_eq_lem_2594 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.core_arithmetic_mem_lem_192 (matrix_linear_exists_lem_354 a)
    (matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [coreArithmeticDef_1590, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end CoreArithmeticNs76

end CoreArithmeticNs2522
