import Proofs.CoreArithmetic.IntegralPointsNatDegLt

noncomputable section
namespace Arithmetic2.IntegralPoints
open Arithmetic2.D hiding CoreArithmeticNs448 CoreArithmeticNs3798 linear_recurrence_eq_lem_486 PolynomialRingsNs1498 DerivPrimeStruct DerivPrimeStruct2 TensorLiouvilleNs20 PrimeStruct2 PrimeStruct8 PrimeStruct28
open Polynomial

section
variable {K : Type} [Field K]

private theorem mvpoly_poly_deriv_eq_lem_120 (u : K[X][X]) (n : ℕ) : (matrix_det_sum_eq_lem u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [matrix_det_sum_eq_lem, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem poly_deriv_coeff_eq_lem_12 (u v : K[X][X]) : matrix_det_sum_eq_lem (u + v) = matrix_det_sum_eq_lem u + matrix_det_sum_eq_lem v :=
  Polynomial.ext fun n => by simp only [mvpoly_poly_deriv_eq_lem_120, coeff_add, derivative_add]

private theorem poly_deriv_coeff_eq_lem_10 (u v : K[X][X]) : matrix_det_sum_eq_lem (u - v) = matrix_det_sum_eq_lem u - matrix_det_sum_eq_lem v :=
  Polynomial.ext fun n => by simp only [mvpoly_poly_deriv_eq_lem_120, coeff_sub, derivative_sub]

private theorem poly_deriv_coeff_eq_lem_6 (u v : K[X][X]) : matrix_det_sum_eq_lem (u * v) = matrix_det_sum_eq_lem u * v + u * matrix_det_sum_eq_lem v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, mvpoly_poly_deriv_eq_lem_120, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem deriv_eq_lem_368 (G u v : K[X][X]) : convex_measure_eq_zero_lem_18 G (u + v) = convex_measure_eq_zero_lem_18 G u + convex_measure_eq_zero_lem_18 G v := by
  simp only [convex_measure_eq_zero_lem_18, poly_deriv_coeff_eq_lem_12, derivative_add]; ring

private theorem deriv_eq_lem_450 (G u v : K[X][X]) : convex_measure_eq_zero_lem_18 G (u - v) = convex_measure_eq_zero_lem_18 G u - convex_measure_eq_zero_lem_18 G v := by
  simp only [convex_measure_eq_zero_lem_18, poly_deriv_coeff_eq_lem_10, derivative_sub]; ring

private theorem deriv_eq_zero_lem_48 (G u v : K[X][X]) : convex_measure_eq_zero_lem_18 G (u * v) = convex_measure_eq_zero_lem_18 G u * v + u * convex_measure_eq_zero_lem_18 G v := by
  simp only [convex_measure_eq_zero_lem_18, poly_deriv_coeff_eq_lem_6, derivative_mul]; ring

private theorem core_arithmetic_eq_zero_lem_708 (G : K[X][X]) : convex_measure_eq_zero_lem_18 G G = 0 := by
  simp only [convex_measure_eq_zero_lem_18]; ring

private theorem core_arithmetic_eq_lem_5932 (G u : K[X][X]) (n : ℕ) :
    convex_measure_eq_zero_lem_18 G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * convex_measure_eq_zero_lem_18 G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, deriv_eq_zero_lem_48, ih]; push_cast; ring

private theorem core_arithmetic_exists_of_prime_lem_6 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : convex_measure_eq_zero_lem_18 G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, core_arithmetic_eq_lem_5932, hp, zero_mul, zero_mul]

private theorem core_arithmetic_dvd_lem_186 {G x : K[X][X]} (h : G ∣ x) : G ∣ convex_measure_eq_zero_lem_18 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [deriv_eq_zero_lem_48, core_arithmetic_eq_zero_lem_708, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem core_arithmetic_eq_zero_lem_382 : DerivPrimeStruct := by
  intro K _ p _ _ a N G b c Δ h
  have h_mvpoly_poly_ne_zero_hyp_6 : convex_measure_eq_zero_lem_18 G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact core_arithmetic_exists_of_prime_lem_6 p G _
  have abelian_heights_eq_lem_1782 : convex_measure_eq_zero_lem_18 G (b ^ p) = 0 := core_arithmetic_exists_of_prime_lem_6 p G b
  have hgp : convex_measure_eq_zero_lem_18 G (matrix_det_sum_eq_lem G ^ p) = 0 := core_arithmetic_exists_of_prime_lem_6 p G (matrix_det_sum_eq_lem G)
  have hc : convex_measure_eq_zero_lem_18 G c = derivative G * matrix_det_sum_eq_lem G ^ p * submoduleDef_184 p - matrix_det_sum_eq_lem G * derivative G ^ p * X ^ (p - 1) := by
    simp only [convex_measure_eq_zero_lem_18, h.cs, h.matrix_linear_le_lem_368]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs core_arithmetic_eq_lem_856 R R' ⟨hA, hB⟩
    constructor
    · have h1 := core_arithmetic_dvd_lem_186 hA
      have e1 : convex_measure_eq_zero_lem_18 G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * convex_measure_eq_zero_lem_18 G q - b ^ p * (convex_measure_eq_zero_lem_18 G c * qs + c * convex_measure_eq_zero_lem_18 G qs) - convex_measure_eq_zero_lem_18 G R := by
        simp only [deriv_eq_lem_450, deriv_eq_zero_lem_48, h_mvpoly_poly_ne_zero_hyp_6, abelian_heights_eq_lem_1782]; ring
      have key : C (Δ ^ p) * (convex_measure_eq_zero_lem_18 G q - derivative G * submoduleDef_184 p * core_arithmetic_eq_lem_856 + matrix_det_sum_eq_lem G * X ^ (p - 1) * qs) -
          b ^ p * c * convex_measure_eq_zero_lem_18 G qs - (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') =
          convex_measure_eq_zero_lem_18 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * submoduleDef_184 p * (C (Δ ^ p) * core_arithmetic_eq_lem_856 - b ^ p * matrix_det_sum_eq_lem G ^ p * qs - R') +
            matrix_det_sum_eq_lem G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := core_arithmetic_dvd_lem_186 hB
      have e2 : convex_measure_eq_zero_lem_18 G (C (Δ ^ p) * core_arithmetic_eq_lem_856 - b ^ p * matrix_det_sum_eq_lem G ^ p * qs - R') =
          C (Δ ^ p) * convex_measure_eq_zero_lem_18 G core_arithmetic_eq_lem_856 - b ^ p * matrix_det_sum_eq_lem G ^ p * convex_measure_eq_zero_lem_18 G qs - convex_measure_eq_zero_lem_18 G R' := by
        simp only [deriv_eq_lem_450, deriv_eq_zero_lem_48, h_mvpoly_poly_ne_zero_hyp_6, abelian_heights_eq_lem_1782, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs core_arithmetic_eq_lem_856 R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs core_arithmetic_eq_lem_856 R R' q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end Arithmetic2.IntegralPoints
