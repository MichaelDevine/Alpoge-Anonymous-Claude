import Proofs.MatrixLinear.CoreArithmeticNs2522ExpNormLe
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureNe

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem convex_measure_eq_lem_5580 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_362 M Ω (convex_measure_exists_lem_240 Ω a) b = ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * coreArithmeticDef_2526 b * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) a := by
  have e := congrFun (matrix_linear_eq_lem_2634 (P := (Ω, convex_measure_exists_lem_240 Ω a)) h b) (.inl (.inl true))
  simp only [derivAbsDef_20, derivAbsDef_14, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixDef_430,
    matrixAbsDef_4, one_mul] at e
  rw [e, sum_eq_lem_754 h.1, mul_mul_mul_comm, ← matrix_linear_eq_lem_4958, neg_add_cancel, matrix_linear_ne_zero_lem_322, one_mul]

theorem convex_measure_eq_lem_4886 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : MatrixLinearNs1568 (Fin g) M, matrixDef_362 M Ω (convex_measure_exists_lem_240 Ω a) b = d * coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem M Ω a b := by
  exact ⟨_, matrix_linear_ne_zero_lem_362 _, fun b => by rw [convex_measure_eq_lem_5580 h, witt_subspace_ne_zero_lem_248 h]⟩

theorem diff_eq_lem_16 (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) :
    Differentiable ℂ fun z => matrixDef_362 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (IsConvexMeasureExistsPred2 b)
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have e : (fun z => matrixDef_362 M Ω z b) = fun z => coreArithmeticDef_2526 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, convex_measure_eq_lem_5580 h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← matrix_linear_eq_lem_4958, neg_add_cancel,
      matrix_linear_ne_zero_lem_322, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem convex_measure_ne_zero_lem_208 (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) : (fun z => matrixDef_362 M Ω z b) ≠ 0 := by
  refine fun e => h.complex_analytic_ne_zero_lem_26 (funext fun a => ?_)
  have e₁ := congrFun e (convex_measure_exists_lem_240 Ω (a - IsConvexMeasureExistsPred2 b))
  rw [convex_measure_eq_lem_5580 h, mvpoly_poly_eq_lem_4, sub_add_cancel] at e₁
  simpa [coreArithmeticDef_2526, matrix_linear_ne_zero_lem_362] using e₁

private theorem convex_measure_eq_lem_6480 (h : MatrixLinearNs1282 Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : core_arithmetic_nonempty_lem M Ω a = c • core_arithmetic_nonempty_lem M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 M u) (CoreArithmeticNs1748 Ω) a = c * mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 M u) (CoreArithmeticNs1748 Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := zmodZmodDef (m := M) u
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hr 0
  have e₀ : up (0 : MatrixLinearNs1568 (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at core_arithmetic_eq_lem_15176
  have e₁ : core_arithmetic_eq_lem_118 M u = IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem v := by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_15176, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, witt_eq_of_prime_lem_20, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := core_arithmetic_eq_of_matrix_lem_796 1 (IsConvexMeasureExistsPred2 r) (polynomial_rings_ne_zero_of_matrix_abs_lem v) (CoreArithmeticNs1748 Ω)
  rw [h.complex_analytic_eq_lem_544, sum_mem_lem_46] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, witt_subspace_ne_zero_lem_248 h, witt_subspace_ne_zero_lem_248 h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 ((1 : ℝ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem v) (IsConvexMeasureExistsPred2 r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem convex_measure_exists_lem_356 (h : MatrixLinearNs1282 Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : core_arithmetic_nonempty_lem M Ω a = c • core_arithmetic_nonempty_lem M Ω a') : ∃ l, a - a' = (M : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have det_eq_lem_278 (u) (t : MatrixLinearNs1568 (Fin g) 2) : core_arithmetic_eq_lem_118 M (u + (j : ℤ) • up t) = core_arithmetic_eq_lem_118 M u + IsConvexMeasureExistsPred2 t := by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, witt_eq_of_prime_lem_20, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : core_arithmetic_eq_lem_118 M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_854, smul_zero]
  obtain ⟨m, hm⟩ := h.complex_analytic_exists_lem (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := convex_measure_eq_lem_6480 h hM e (0 + (j : ℤ) • up t)
    rw [det_eq_lem_278, zero, zero_add] at e₁
    simpa only [CoreArithmeticNs1168.K.suppCoeffDef, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, matrix_linear_eq_zero_lem_1018, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) a' : ℝ)) *
      ex ((2 * sym (core_arithmetic_eq_lem_118 M u) (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h even_two two_ne_zero (a' + core_arithmetic_eq_lem_118 M u))
    have e₁ := convex_measure_eq_lem_6480 h hM e (u + (j : ℤ) • up t)
    rw [det_eq_lem_278, ha, complex_analytic_eq_lem_326 h] at e₁
    have n₁ : mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 M u + IsConvexMeasureExistsPred2 t) (CoreArithmeticNs1748 Ω) a' ≠ 0 := by
      rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, add_assoc] at ht
      exact mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (right_ne_zero_of_mul ht)
    have e₂ : sym (IsConvexMeasureExistsPred2 t) (polynomial_rings_ne_zero_of_matrix_abs_lem l) = sym (polynomial_rings_ne_zero_of_matrix_abs_lem (up t)) (polynomial_rings_ne_zero_of_matrix_abs_lem m) := by
      rw [hl, matrix_linear_eq_zero_lem_1018, witt_eq_of_prime_lem_20, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, matrix_linear_eq_lem_10454, e₂, matrix_linear_eq_lem_4696]
    congr 1
    refine (complex_analytic_exists_lem_2 ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (polynomial_rings_ne_zero_of_matrix_abs_lem u) (polynomial_rings_ne_zero_of_matrix_abs_lem l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, matrix_linear_eq_zero_lem_1178 (polynomial_rings_ne_zero_of_matrix_abs_lem l) 0, complex_analytic_eq_zero_lem_28, neg_zero, mul_zero, ofReal_zero, torus_fourier_ne_zero_lem,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (torus_fourier_ne_zero_lem_4 _))] at e₁
    obtain ⟨k, hk⟩ := complex_analytic_eq_lem_458 e₁
    rw [core_arithmetic_eq_lem_118, matrix_linear_eq_lem_5380, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [complex_analytic_eq_zero_lem_50] at this
    simp [sym, polynomial_rings_ne_zero_of_matrix_abs_lem] at this ⊢
    linarith
  · have := hk₂ i
    rw [complex_analytic_eq_lem_60] at this
    simpa [sym, polynomial_rings_ne_zero_of_matrix_abs_lem] using this

theorem convex_measure_exists_lem_62 (h : Siegel Ω) (hM : M ≠ 0) (h₂ : Even M) (b : CoreArithmeticNs3768 g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, matrixDef_362 M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, matrixDef_362 M Ω z c / matrixDef_362 M Ω z b ≠
            matrixDef_362 M Ω z' c / matrixDef_362 M Ω z' b := by
  refine ⟨_, abs_eq_zero_of_diff_lem_4 (diff_eq_lem_16 (M := M) h b) (convex_measure_ne_zero_lem_208 h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' complexAnalyticDef_58 h_eq_hyp_2044 ne => ?_⟩
  by_contra hc
  push Not at hc
  have h_step_hyp_7788 : z = convex_measure_exists_lem_240 Ω (q, p) := complexAnalyticDef_58.trans (add_comm _ _)
  have h_step_hyp_572 : z' = convex_measure_exists_lem_240 Ω (q', p') := h_eq_hyp_2044.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := convex_measure_eq_lem_4886 (M := M) h (q', p')
  rw [← h_step_hyp_7788] at hd
  rw [← h_step_hyp_572] at hd'
  obtain ⟨l, hl⟩ := convex_measure_exists_lem_356 h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * matrixDef_362 M Ω z b / (d * matrixDef_362 M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : matrixDef_362 M Ω z b ≠ 0 := hz
      have n₂ : matrixDef_362 M Ω z' b ≠ 0 := hz'
      have n₃ : coreArithmeticDef_2526 c ≠ 0 := matrix_linear_ne_zero_lem_362 _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [complexAnalyticDef_58, h_eq_hyp_2044, e₁, e₂])

end CoreArithmeticNs2522
