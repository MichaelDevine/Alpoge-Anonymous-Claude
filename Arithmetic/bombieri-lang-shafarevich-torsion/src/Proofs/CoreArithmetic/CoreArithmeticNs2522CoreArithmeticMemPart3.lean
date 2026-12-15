import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart14
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMemPart4

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

theorem CoreArithmeticNs596.core_arithmetic_mem_lem_34 [IsLocalRing R] (hF : CoreArithmeticNs596 W R r t B F) (hW : MatrixLinearNs1282 W) (b : CoreArithmeticNs76 r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * sym a c)
    (hz : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : V (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) := ⟨_, rfl⟩
  have artin_galois_prop_lem_1672 : ComplexAnalyticNs154 W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.core_arithmetic_eq_lem_12678 hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, S (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G := fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) = r ^ 2 • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
      rw [matrix_linear_eq_zero_lem_1018, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul, inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • polynomial_rings_ne_zero_of_matrix_abs_lem l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = sym (polynomial_rings_ne_zero_of_matrix_abs_lem (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, matrix_linear_eq_zero_lem_1018, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [S, hG, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_4, smul_add, Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← artin_galois_ne_zero_lem_124, matrix_linear_ne_zero_lem_140, ← mul_assoc, ← artin_galois_eq_lem_10166, complex_analytic_exists_lem_2 (t := 0) (k * (l.1 ⬝ᵥ l.2)), torus_fourier_ne_zero_lem,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (card_eq_zero_of_sum_lem (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := matrix_linear_eq_lem_8396 hW artin_galois_prop_lem_1672 period c
  obtain ⟨l, y, hy, one⟩ := b.artin_galois_ne_zero_lem (matrix_linear_exists_lem_354 c)
  have u : IsRat (core_arithmetic_eq_lem_118 r l) := matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 l) r₀
  have h₁ : P c G (core_arithmetic_eq_lem_118 r l) ∈ R := by
    rw [P, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by simpa using b.core_arithmetic_mem_lem_192 (matrix_linear_exists_lem_354 c) (matrix_linear_eq_lem_1662 _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((up d).1 ⬝ᵥ (up d).2 : ℤ))
        (R.mul_mem (by simpa using b.core_arithmetic_mem_lem_192 (matrix_linear_eq_lem_1662 _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • up d) using 2
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, Int.cast_natCast, pow_succ r j, Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem (R.mul_mem (R.mul_mem hy (b.core_arithmetic_mem_lem_192 (matrix_linear_exists_lem_354 c) u (-1))) h₁)
    (b.core_arithmetic_mem_lem_890 hW hr hz j (up c)) using 1
  have h₂ : ex ((-1 : ℤ) * sym (IsConvexMeasureExistsPred2 c) (core_arithmetic_eq_lem_118 r l)) * ex ((1 : ℝ) * sym (IsConvexMeasureExistsPred2 c) (core_arithmetic_eq_lem_118 r l)) = 1 := by
    simp [← artin_galois_eq_lem_10166, torus_fourier_ne_zero_lem]
  rw [ha, coreArithmeticDef_1590, show core_arithmetic_eq_lem_118 (r ^ 2 * r ^ j) (up c) = IsConvexMeasureExistsPred2 c from (witt_eq_of_prime_lem_20 c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 c) (CoreArithmeticNs1748 W) (r ^ j • z) = T
  rw [mvpoly_poly_eq_lem_4, add_comm _ (IsConvexMeasureExistsPred2 c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * CoreArithmeticNs1748 W (IsConvexMeasureExistsPred2 c + core_arithmetic_eq_lem_118 r l) * h₂)

end CoreArithmeticNs2522
