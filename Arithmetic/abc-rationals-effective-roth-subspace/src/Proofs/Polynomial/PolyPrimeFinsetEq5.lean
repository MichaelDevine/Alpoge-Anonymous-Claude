import Proofs.Polynomial.PolyFinrankLinearMap3

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_eq_of_poly_lem_17 (u : K[X][X]) (n : ℕ) :
    (polySumDef_37 u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [polySumDef_37, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem eq_of_poly_lem_258 (u v : K[X][X]) : polySumDef_37 (u - v) = polySumDef_37 u - polySumDef_37 v :=
  Polynomial.ext fun n => by simp only [coeff_eq_of_poly_lem_17, coeff_sub, derivative_sub]

private theorem eq_of_poly_lem_62 (u v : K[X][X]) : polySumDef_37 (u * v) = polySumDef_37 u * v + u * polySumDef_37 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_eq_of_poly_lem_17, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem eq_of_poly_lem_70 (G u v : K[X][X]) :
    poly_aux_2 G (u - v) = poly_aux_2 G u - poly_aux_2 G v := by
  simp only [poly_aux_2, eq_of_poly_lem_258, derivative_sub]; ring

private theorem eq_of_poly_lem_298 (G u v : K[X][X]) :
    poly_aux_2 G (u * v) = poly_aux_2 G u * v + u * poly_aux_2 G v := by
  simp only [poly_aux_2, eq_of_poly_lem_62, derivative_mul]; ring

private theorem eq_zero_of_poly_lem_27 (G : K[X][X]) : poly_aux_2 G G = 0 := by
  simp only [poly_aux_2]; ring

private theorem eq_of_poly_lem_159 (G u : K[X][X]) (n : ℕ) :
    poly_aux_2 G (u ^ n) = n * u ^ (n - 1) * poly_aux_2 G u := by
  induction n with
  | zero =>
    have h : polySumDef_37 (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [coeff_eq_of_poly_lem_17, coeff_one]; split_ifs <;> simp
    simp [poly_aux_2, h]
  | succ n ih =>
    rw [pow_succ, eq_of_poly_lem_298, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem eq_zero_of_poly_lem_13 (p : ℕ) [CharP K p] (G u : K[X][X]) :
    poly_aux_2 G (u ^ p) = 0 := by
  rw [eq_of_poly_lem_159, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem of_poly_lem_285 {G x : K[X][X]} (h : G ∣ x) : G ∣ poly_aux_2 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [eq_of_poly_lem_298, eq_zero_of_poly_lem_27, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem AuxNs4748.poly_aux_2 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : PolyNormStruct p a N G b c Δ) {q qs aux_sym_626 R R' : K[X][X]}
    (h : AuxNs4748 p G b c Δ q qs aux_sym_626 R R') :
    AuxNs4748 p G b c Δ
      (poly_aux_2 G q - derivative G * polyDef_127 p * aux_sym_626 + polySumDef_37 G * X ^ (p - 1) * qs)
      (poly_aux_2 G qs) (poly_aux_2 G aux_sym_626)
      (poly_aux_2 G R - derivative G * polyDef_127 p * R') (poly_aux_2 G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : AuxNs6255.poly_aux_2 G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact eq_zero_of_poly_lem_13 p G _
  have hb := eq_zero_of_poly_lem_13 p G b
  have h_step_6257 := eq_zero_of_poly_lem_13 p G (polySumDef_37 G)
  have hc : AuxNs6255.poly_aux_2 G c =
      derivative G * polySumDef_37 G ^ p * polyDef_127 p - polySumDef_37 G * derivative G ^ p * X ^ (p - 1) := by
    simp only [AuxNs6255.poly_aux_2, hA.fld_67, hA.fld_1024]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.fld_1742 (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (AuxNs6255.poly_aux_2 G q - derivative G * polyDef_127 p * aux_sym_626 +
          polySumDef_37 G * X ^ (p - 1) * qs) - b ^ p * c * AuxNs6255.poly_aux_2 G qs -
          (AuxNs6255.poly_aux_2 G R - derivative G * polyDef_127 p * R') =
        AuxNs6255.poly_aux_2 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * polyDef_127 p * (C (Δ ^ p) * aux_sym_626 - b ^ p * polySumDef_37 G ^ p * qs - R') +
          polySumDef_37 G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [eq_of_poly_lem_70, eq_of_poly_lem_298, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (of_poly_lem_285 h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert of_poly_lem_285 h₂ using 1
    simp only [eq_of_poly_lem_70, eq_of_poly_lem_298, hΔ, hb, h_step_6257]; ring

theorem AuxNs4748.aux_lem_454 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs aux_sym_626 R R' : K[X][X]} (w : K[X][X]) (h : AuxNs4748 p G b c Δ q qs aux_sym_626 R R') :
    AuxNs4748 p G b c Δ (w * q) (w * qs) (w * aux_sym_626) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem AuxNs4748.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs aux_sym_626 R R' q₂ h_step_42025 h_step_31175 R₂ R₂' : K[X][X]} (h : AuxNs4748 p G b c Δ q qs aux_sym_626 R R')
    (h₂ : AuxNs4748 p G b c Δ q₂ h_step_42025 h_step_31175 R₂ R₂') :
    AuxNs4748 p G b c Δ (q + q₂) (qs + h_step_42025) (aux_sym_626 + h_step_31175) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem of_poly_lem_247 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    AuxNs4748 p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end aux_sym_4781.AuxNs6255
