import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

theorem core_arithmetic_prop_of_sum_lem_98 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem core_arithmetic_prop_of_card_sum_lem (h : MatrixLinearNs1282 Ω) : ∃ c : MatrixLinearNs1568 ν 2 → ℂ,
    (∀ x, Fintype.card (MatrixLinearNs1568 ν 2) * CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * core_arithmetic_nonempty_lem 2 Ω x b) ∧
      ∀ b, c b * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = ∑ d : MatrixLinearNs1568 ν 2,
        ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 d) ^ 4) := by
  have artin_galois_prop_lem_1672 : ComplexAnalyticNs154 Ω 1 fun x => CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using complex_analytic_eq_lem_610 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using matrix_linear_eq_lem_6592 (m := 2) h even_two artin_galois_prop_lem_1672 fun l => funext fun x => by
    rw [mvpoly_poly_eq_lem_4, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, complex_analytic_eq_lem_492 h, ← artin_galois_ne_zero_lem_124,
      ← artin_galois_eq_lem_10166, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← matrix_exists_lem_124, ← artin_galois_eq_lem_10166,
      complex_analytic_exists_lem_2 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), torus_fourier_ne_zero_lem, one_mul]
    rw [matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (card_eq_zero_of_sum_lem (m := 2) (F := fun x => CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => witt_subspace_ne_zero_lem_248 h x b ▸ congrFun (hc b) x))
  · simpa [P, S, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, torus_fourier_ne_zero_lem, witt_eq_of_prime_lem_20] using (congrFun (hc b) 0).symm

theorem core_arithmetic_prop_lem_1910 (h : MatrixLinearNs1282 Ω) {κ : ℂ} (inf_place_fld_8 : κ ≠ 0) (alg : ∀ d : MatrixLinearNs1568 ν 2, IsAlgebraic ℚ (CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 d) / κ))
    (odd : ∀ b : MatrixLinearNs1568 ν 2, CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = 0 → ∀ x, core_arithmetic_nonempty_lem 2 Ω (-x) b = -core_arithmetic_nonempty_lem 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : MatrixLinearNs1568 ν M) : IsAlgebraic ℚ (matrixMatrixDef_44 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := core_arithmetic_prop_of_card_sum_lem h
  have card : (Fintype.card (MatrixLinearNs1568 ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) / κ ^ 4 / (CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) / κ) / ((2 * Fintype.card (MatrixLinearNs1568 ν 2) : ℕ) : ℂ)
  have matrix_linear_eq_lem_9748 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using matrix_linear_prop_lem_2254 (matrix_linear_exists_lem_354 b) (matrix_linear_eq_lem_1662 (up d)) (-2))
        (IsAlgebraic.mul (by simpa using matrix_linear_eq_lem_9814 ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← matrix_exists_lem_124]
      simpa using matrix_linear_eq_lem_9814 (n * (1 / M ^ (2 : ℕ)))
  refine core_arithmetic_prop_of_sum_lem_98 (α := MatrixLinearNs1568 ν 2 ⊕ MatrixLinearNs1568 ν 2) (y := fun r => matrixMatrixDef_44 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using abelian_heights_exists_of_matrix_lem h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using abelian_heights_exists_of_matrix_lem h M₀ hM ((-2 : ℤ) • up r)
  rw [core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, smul_comm, ← witt_eq_of_prime_lem_20] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • IsConvexMeasureExistsPred2 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • IsConvexMeasureExistsPred2 r))
  rw [smul_neg, complex_analytic_eq_lem_968] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => matrix_linear_eq_lem_9748 b _) fun b => matrix_linear_eq_lem_9748 b _, ?_⟩
  have e : (matrixMatrixDef_44 M Ω r / κ) ^ 4 = (Fintype.card (MatrixLinearNs1568 ν 2) * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 r) ^ 4 + Fintype.card (MatrixLinearNs1568 ν 2) * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (MatrixLinearNs1568 ν 2))) := by
    rw [matrixMatrixDef_44]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem polynomial_rings_eq_lem_6646 [Finite ν] {τ : ℂ} (h : 0 < τ.im) : MatrixLinearNs1282 (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem prod_eq_lem_236 {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, CoreArithmeticNs1748 (diagonal fun _ => τ) a =
    c * ∏ i, CoreArithmeticNs1748 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  have h₂ := polynomial_rings_eq_lem_6646 (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.convex_measure_mem_lem_14 (ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.artin_galois_prop_lem_1672) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, convex_measure_exists_lem_240, artinGaloisDef_132, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [mvpoly_poly_eq_lem_4, map_add, e, complex_analytic_eq_lem_492 h₁, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, Finset.prod_mul_distrib, ← sum_prod_mem_lem_24,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (polynomial_rings_ne_zero_of_matrix_abs_lem l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.complex_analytic_ne_zero_lem_26
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end CoreArithmeticNs2522
