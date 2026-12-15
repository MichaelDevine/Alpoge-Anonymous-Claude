import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs

set_option autoImplicit false
namespace CoreArithmeticNs1418
open MatrixLinearNs2372
namespace CoreArithmeticNs580
variable {j R b : ℕ} {x y : ℝ}
theorem core_arithmetic_eq_lem_4396 (h : x ≤ R) (h0 : 0 ≤ x) : CoreArithmeticNs580 j R x := coreArithmeticDef_56 h0 h
theorem core_arithmetic_eq_lem_300 (hx : CoreArithmeticNs580 j R x) (hy : CoreArithmeticNs580 j R y⁻¹) : CoreArithmeticNs580 (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem core_arithmetic_prop_lem_12 (hx : CoreArithmeticNs580 j R x) (hy : CoreArithmeticNs580 j R y) : CoreArithmeticNs580 (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.core_arithmetic_le_lem_78 (abs_neg y).le)
theorem core_arithmetic_eq_lem_44 (hx : CoreArithmeticNs580 j R x⁻¹) (hy : CoreArithmeticNs580 j R y⁻¹) : CoreArithmeticNs580 (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem core_arithmetic_eq_lem_16 (hx : CoreArithmeticNs580 j R x⁻¹) (hb : Le j R b) : CoreArithmeticNs580 (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem sqrt_le_lem (hy : CoreArithmeticNs580 j R y) (hx : CoreArithmeticNs580 j R x⁻¹) : CoreArithmeticNs580 (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.core_arithmetic_eq_lem_300 hx
theorem log_sqrt_eq_lem (h : x ≤ R) : CoreArithmeticNs580 j R (Real.sqrt x) := coreArithmeticDef_56 (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem log_eq_lem_2 (hx : CoreArithmeticNs580 j R x) (hy : CoreArithmeticNs580 j R x⁻¹) : CoreArithmeticNs580 (j + 1) R (Real.log x) := by
  refine (hx.exp_abs_eq_lem.add hy.exp_abs_eq_lem).core_arithmetic_le_lem_78 (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end CoreArithmeticNs580
variable {g M R n : ℕ} {x y : ℝ}
theorem core_arithmetic_eq_zero_lem_878 (hR : ContainsSpecialLinear R) (h : CoreArithmeticNs580 99 R x) : x ≤ E 1 R := core_arithmetic_le_lem_968 (k := 0) hR h
theorem core_arithmetic_le_lem_5758 {k : ℕ} (hR : ContainsSpecialLinear R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : CoreArithmeticNs580 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (core_arithmetic_le_lem_968 hR ((CoreArithmeticNs580.matrix_det_eq_lem_2 (Le.coreArithmeticDef_56 le_rfl)).mul h))
theorem abs_le_lem_1526 (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem ContainsSpecialLinear.core_arithmetic_le_lem_116 (hR : ContainsSpecialLinear R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem card_le_lem_830 (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem card_abs_le_lem_130 {ι : Type} [Fintype ι] (hR : ContainsSpecialLinear R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  matrix_linear_prop_of_surj_lem_4 hR (by rw [Fintype.card_prod]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
theorem card_abs_le_lem_14 (hR : ContainsSpecialLinear R) (h : g ≤ R) : Fintype.card (artinGaloisDef_1040 g) ≤ E 1 R :=
  matrix_linear_prop_of_surj_lem_4 hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
theorem card_abs_le_lem_42 (hR : ContainsSpecialLinear R) (h : g ≤ R) : Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ≤ E 1 R :=
  matrix_linear_prop_of_surj_lem_4 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
theorem card_abs_le_lem_10 (hR : ContainsSpecialLinear R) (h : g ≤ R) : Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g × artinGaloisDef_1040 g) ≤ E 1 R :=
  matrix_linear_prop_of_surj_lem_4 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
theorem core_arithmetic_le_lem_3878 {r a : ℕ} (hR : ContainsSpecialLinear R) (h : Le 99 (absDef_436 (99 * r) R) a) : a ≤ absDef_436 (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← abs_le_lem_1250]; exact h (hR.absDef_436 _)
theorem core_arithmetic_le_lem_2260 (h : n ≤ E 1 R) : absDef_436 n R ≤ E 2 R := (core_arithmetic_le_lem_1846 h R).trans (abs_le_lem_1406 _ (core_arithmetic_le_lem_4468 1 R))
theorem core_arithmetic_le_lem_2772 (G : CoreArithmeticNs3170 g M R) : ContainsSpecialLinear R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((core_arithmetic_le_lem_1846 (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((core_arithmetic_le_lem_5336 _ _).trans h)⟩
  exact (show 65536 = absDef_436 2 4 by norm_num [absDef_436]).trans_le (abs_le_lem_1406 2 (by omega))
theorem exp_norm_sum_exists_lem (G : CoreArithmeticNs3170 g M R) : ∃ c C δ : ℝ, c = 1 / N.zmodZmodDef g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (IsCoreArithmeticIffPred24 g M) ∧
    (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ → (∃ i, δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) ∧ (∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ C) ∧
      ∀ T ∈ IsCoreArithmeticIffPred24 g M, ‖∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (core_arithmetic_le_lem_2772 G).1.core_arithmetic_le_lem_116
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.abelian_heights_lt_lem_88 g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end CoreArithmeticNs1418
