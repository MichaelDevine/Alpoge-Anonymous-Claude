import Proofs.PolynomialRings.PolynomialRingsNs2266MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

theorem abs_le_of_poly_irred_lem_2 {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y ≠ 0 :=
      PolynomialRingsNs2266.polynomial_rings_ne_zero_of_poly_irred_lem hfd hd hirr x y hy.ne'
  have val_fld_5668 : 1 ≤ coefficientNorm f := by
    rw [← PolynomialRingsNs2266.supp_mem_of_poly_lem_2 d f]
    apply PolynomialRingsNs2266.supp_le_of_mvpoly_poly_lem_18
    intro h
    apply hF0
    rw [h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  have h_eq_zero_hyp_98 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_step_hyp_9590 : |α| ≤ coefficientNorm f := PolynomialRingsNs2266.abs_le_of_poly_nat_deg_lem_2 hfd (by omega) core_arithmetic_eq_zero_lem_46 val_fld_5668 h_eq_zero_hyp_98
  have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := PolynomialRingsNs2266.abs_le_of_poly_nat_deg_lem hfd
      (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR (by linarith : |α| ≤ coefficientNorm f
      + 1)
  rw [h_eq_zero_hyp_98, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have core_arithmetic_eq_lem_15176 := PolynomialRingsNs2266.polynomial_rings_eq_of_poly_nat_deg_lem_2 (K := ℝ) hfd.le x y hY.ne'
  rw [core_arithmetic_eq_lem_15176, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem abs_le_of_poly_irred_lem {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y ≠ 0 :=
      PolynomialRingsNs2266.polynomial_rings_ne_zero_of_poly_irred_lem hfd hd hirr x y hy.ne'
  have val_fld_5668 : 1 ≤ coefficientNorm f := by
    rw [← PolynomialRingsNs2266.supp_mem_of_poly_lem_2 d f]
    apply PolynomialRingsNs2266.supp_le_of_mvpoly_poly_lem_18
    intro h
    apply hF0
    rw [h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    positivity
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ h_ideal_norm_ideal_lt_hyp_12]
  calc (1 : ℝ) ≤ |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| := matrix_linear_le_lem_796
    _ ≤ (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) :=
        abs_le_of_poly_irred_lem_2 hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d) := by ring

end ExplicitBounds.RothTheorem
