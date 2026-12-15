import Proofs.PolynomialRings.CurvesCombinatoricsGraphNs552

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

section
variable {K : Type} [Field K]

private theorem deriv_coeff_eq_lem_18 (u : K[X][X]) (n : ℕ) :
    (derivDef_132 u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [derivDef_132, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem poly_deriv_coeff_eq_lem_14 (u v : K[X][X]) : derivDef_132 (u - v) = derivDef_132 u - derivDef_132 v :=
  Polynomial.ext fun n => by simp only [deriv_coeff_eq_lem_18, coeff_sub, derivative_sub]

private theorem deriv_coeff_eq_lem_14 (u v : K[X][X]) : derivDef_132 (u * v) = derivDef_132 u * v + u * derivDef_132 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, deriv_coeff_eq_lem_18, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem core_arithmetic_eq_lem_7010 (G u v : K[X][X]) :
    derivDef_106 G (u - v) = derivDef_106 G u - derivDef_106 G v := by
  simp only [derivDef_106, poly_deriv_coeff_eq_lem_14, derivative_sub]; ring

private theorem polynomial_rings_eq_lem_7128 (G u v : K[X][X]) :
    derivDef_106 G (u * v) = derivDef_106 G u * v + u * derivDef_106 G v := by
  simp only [derivDef_106, deriv_coeff_eq_lem_14, derivative_mul]; ring

private theorem deriv_eq_zero_lem_80 (G : K[X][X]) : derivDef_106 G G = 0 := by
  simp only [derivDef_106]; ring

private theorem core_arithmetic_eq_lem_13894 (G u : K[X][X]) (n : ℕ) :
    derivDef_106 G (u ^ n) = n * u ^ (n - 1) * derivDef_106 G u := by
  induction n with
  | zero =>
    have h : derivDef_132 (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [deriv_coeff_eq_lem_18, coeff_one]; split_ifs <;> simp
    simp [derivDef_106, h]
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_7128, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem polynomial_rings_eq_zero_of_prime_lem_2 (p : ℕ) [CharP K p] (G u : K[X][X]) :
    derivDef_106 G (u ^ p) = 0 := by
  rw [core_arithmetic_eq_lem_13894, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem core_arithmetic_dvd_lem_178 {G x : K[X][X]} (h : G ∣ x) : G ∣ derivDef_106 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [polynomial_rings_eq_lem_7128, deriv_eq_zero_lem_80, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem CoreArithmeticNs2784.derivDef_106 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : DerivDerivIrredStruct p a N G b c Δ) {q qs core_arithmetic_eq_lem_856 R R' : K[X][X]}
    (h : CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 R R') :
    CoreArithmeticNs2784 p G b c Δ
      (derivDef_106 G q - derivative G * polynomialRingsDef_736 p * core_arithmetic_eq_lem_856 + derivDef_132 G * X ^ (p - 1) * qs)
      (derivDef_106 G qs) (derivDef_106 G core_arithmetic_eq_lem_856)
      (derivDef_106 G R - derivative G * polynomialRingsDef_736 p * R') (derivDef_106 G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : Curves.derivDef_106 G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact polynomial_rings_eq_zero_of_prime_lem_2 p G _
  have hb := polynomial_rings_eq_zero_of_prime_lem_2 p G b
  have h_le_hyp_1668 := polynomial_rings_eq_zero_of_prime_lem_2 p G (derivDef_132 G)
  have hc : Curves.derivDef_106 G c =
      derivative G * derivDef_132 G ^ p * polynomialRingsDef_736 p - derivDef_132 G * derivative G ^ p * X ^ (p - 1) := by
    simp only [Curves.derivDef_106, hA.deriv_eq_fld, hA.prop_fld_758]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.deriv_dvd_fld (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (Curves.derivDef_106 G q - derivative G * polynomialRingsDef_736 p * core_arithmetic_eq_lem_856 +
          derivDef_132 G * X ^ (p - 1) * qs) - b ^ p * c * Curves.derivDef_106 G qs -
          (Curves.derivDef_106 G R - derivative G * polynomialRingsDef_736 p * R') =
        Curves.derivDef_106 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * polynomialRingsDef_736 p * (C (Δ ^ p) * core_arithmetic_eq_lem_856 - b ^ p * derivDef_132 G ^ p * qs - R') +
          derivDef_132 G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [core_arithmetic_eq_lem_7010, polynomial_rings_eq_lem_7128, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (core_arithmetic_dvd_lem_178 h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert core_arithmetic_dvd_lem_178 h₂ using 1
    simp only [core_arithmetic_eq_lem_7010, polynomial_rings_eq_lem_7128, hΔ, hb, h_le_hyp_1668]; ring

theorem CoreArithmeticNs2784.polynomial_rings_eq_lem_82 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs core_arithmetic_eq_lem_856 R R' : K[X][X]} (w : K[X][X]) (h : CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 R R') :
    CoreArithmeticNs2784 p G b c Δ (w * q) (w * qs) (w * core_arithmetic_eq_lem_856) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem CoreArithmeticNs2784.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs core_arithmetic_eq_lem_856 R R' q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂' : K[X][X]} (h : CoreArithmeticNs2784 p G b c Δ q qs core_arithmetic_eq_lem_856 R R')
    (h₂ : CoreArithmeticNs2784 p G b c Δ q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂') :
    CoreArithmeticNs2784 p G b c Δ (q + q₂) (qs + h_step_hyp_47532) (core_arithmetic_eq_lem_856 + h_step_hyp_35366) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem core_arithmetic_prop_lem_3328 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    CoreArithmeticNs2784 p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end ExplicitBounds.Curves
