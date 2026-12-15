module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_eq_lem_24726 {x : ℤ} (hx : x ≠ 0) (p : ℕ) : IsArtinGaloisExistsPred114 p (x ^ p).natAbs := by
  rw [Int.natAbs_pow]
  exact ⟨pow_pos (Int.natAbs_pos.mpr hx) p,
    fun l hl hdvd => pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hdvd) p⟩

private theorem core_arithmetic_eq_lem_6428 {x y z : ℤ} (p q r : ℕ) (h : Int.gcd (Int.gcd x y) z = 1) :
    Int.gcd (Int.gcd (x ^ p) (y ^ q)) (z ^ r) = 1 := by
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at h ⊢
  rw [Nat.eq_one_iff_not_exists_prime_dvd] at h ⊢
  intro l hl hdvd
  have hxy := hdvd.trans (Nat.gcd_dvd_left _ _)
  exact h l hl (Nat.dvd_gcd
    (Nat.dvd_gcd (hl.dvd_of_dvd_pow (hxy.trans (Nat.gcd_dvd_left _ _)))
      (hl.dvd_of_dvd_pow (hxy.trans (Nat.gcd_dvd_right _ _))))
    (hl.dvd_of_dvd_pow (hdvd.trans (Nat.gcd_dvd_right _ _))))

private theorem core_arithmetic_mem_of_abs_lem_8 {A u : ℤ} {b : ℝ} (hA : A ≠ 0) (h : |(A : ℝ) * u| ≤ b) :
    u ∈ Set.Icc (-(⌈b⌉₊ : ℤ)) ⌈b⌉₊ := by
  rw [Set.mem_Icc, ← abs_le]
  have hu : |(u : ℝ)| ≤ |(A : ℝ) * u| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hA)
  exact_mod_cast (hu.trans h).trans (Nat.le_ceil b)

private theorem abs_le_lem_542 (val_fld_2332 : IsPolynomialRingsLePred110) {K : ℝ} (hK : IsAbsNeZeroPred2 (1 / 83) K)
    {A B C x y z : ℤ} {p q r : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hs : (1 : ℚ) / p + 1 / q + 1 / r < 1) (hxyz : x * y * z ≠ 0)
    (hg : Int.gcd (Int.gcd x y) z = 1) (he : A * x ^ p + B * y ^ q = C * z ^ r) :
    max |(A : ℝ) * ((x ^ p : ℤ) : ℝ)| (max |(B : ℝ) * ((y ^ q : ℤ) : ℝ)|
      |(C : ℝ) * ((z ^ r : ℤ) : ℝ)|) ≤ (K * |(A : ℝ) * B * C| ^ (2 + 1 / 83 : ℝ)) ^ 83 := by
  have hx := left_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have hz := right_ne_zero_of_mul hxyz
  have hbound := hK A B C (x ^ p) (y ^ q) (z ^ r) p q r hp hq hr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hC)
      (pow_ne_zero _ hx)) (pow_ne_zero _ hy)) (pow_ne_zero _ hz))
    (core_arithmetic_eq_lem_6428 p q r hg) (core_arithmetic_eq_lem_24726 hx p) (core_arithmetic_eq_lem_24726 hy q)
    (core_arithmetic_eq_lem_24726 hz r) he
  set M := max |(A : ℝ) * ((x ^ p : ℤ) : ℝ)| (max |(B : ℝ) * ((y ^ q : ℤ) : ℝ)|
    |(C : ℝ) * ((z ^ r : ℤ) : ℝ)|)
  have hM : 1 ≤ M := by
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_mul]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Int.one_le_abs hA)
      (by exact_mod_cast Int.one_le_abs (pow_ne_zero p hx))
  have hsum : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (val_fld_2332 p q r hp hq hr hs)
    push_cast at h
    exact h
  have matrix_linear_eq_lem_5150 : (1 : ℝ) / 83 ≤ 1 - (1 + 1 / 83) * ((1 : ℝ) / p + 1 / q + 1 / r) := by linarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : M ^ ((1 : ℝ) / 83) ≤ K * |(A : ℝ) * B * C| ^ (2 + 1 / 83 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hM matrix_linear_eq_lem_5150).trans hbound
  calc M = (M ^ ((1 : ℝ) / 83)) ^ 83 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) witt_subspace_prop_of_mvpoly_poly_lem_138 83

theorem core_arithmetic_eq_lem_2816 : IsPolynomialRingsExistsPred62 := by
  rintro val_fld_2332 ⟨K, hK⟩ A B C hA hB hC
  set b := (K * |(A : ℝ) * B * C| ^ (2 + 1 / 83 : ℝ)) ^ 83
  have prod_prop_lem := Set.finite_Icc (-(⌈b⌉₊ : ℤ)) ⌈b⌉₊
  refine (prod_prop_lem.prod (prod_prop_lem.prod prod_prop_lem)).subset ?_
  rintro _ ⟨x, y, z, p, q, r, hp, hq, hr, hs, hxyz, hg, he, rfl⟩
  have hmax := abs_le_lem_542 val_fld_2332 hK hA hB hC hp hq hr hs hxyz hg he
  exact ⟨core_arithmetic_mem_of_abs_lem_8 hA ((le_max_left _ _).trans hmax),
    core_arithmetic_mem_of_abs_lem_8 hB (((le_max_left _ _).trans (le_max_right _ _)).trans hmax),
    core_arithmetic_mem_of_abs_lem_8 hC (((le_max_right _ _).trans (le_max_right _ _)).trans hmax)⟩

end Corollaries
