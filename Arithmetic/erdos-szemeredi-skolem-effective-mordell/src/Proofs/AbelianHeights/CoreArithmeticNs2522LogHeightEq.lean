import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix Height

theorem log_height_eq_lem_36 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem matrix_exists_lem_124 (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem abelian_heights_exists_of_matrix_lem {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : MatrixLinearNs1282 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : MatrixLinearNs1568 ν N) :
    ∃ (n : ℤ) (r : MatrixLinearNs1568 ν M), core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) b = ex (1 / M ^ 2) ^ n * matrixMatrixDef_44 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, IsConvexMeasureExistsPred2 b = (M : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem u := ⟨(j : ℤ) • up b, by
    rw [witt_eq_of_prime_lem_20, matrix_linear_eq_zero_lem_1018, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := zmodZmodDef (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : MatrixLinearNs1568 ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : core_arithmetic_eq_lem_118 M l + IsConvexMeasureExistsPred2 b = IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem q := by
    rw [core_arithmetic_eq_lem_118, hu, ← smul_add, ← matrix_linear_lt_lem_124, hq, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← witt_eq_of_prime_lem_20]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, e, complex_analytic_eq_lem_492 h, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, ← mul_assoc, ← artin_galois_eq_lem_10166, ← matrix_exists_lem_124, matrixMatrixDef_44]
  congr 2
  rw [hu, witt_eq_of_prime_lem_20 r, core_arithmetic_eq_lem_118, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, matrix_linear_eq_lem_7888, matrix_linear_eq_lem_4696, matrix_linear_eq_lem_4696]
  push_cast
  field_simp
  ring

theorem abelian_heights_eq_lem_2260 : IsLogHeightExistsPred := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  choose n r hr using abelian_heights_exists_of_matrix_lem z.absDef_314 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← matrix_exists_lem_124, complex_analytic_exists_lem_2 (t := 0) 1 (by push_cast; field_simp; ring),
      torus_fourier_ne_zero_lem])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, inf_place_fld_8, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (log_height_eq_lem_36 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end CoreArithmeticNs2522
