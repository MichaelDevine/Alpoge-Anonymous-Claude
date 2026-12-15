import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs424CoreArithmeticLt
import Proofs.MatrixLinear.MatrixLinearNs778SchemesCurvesNs4
import Proofs.CoreArithmetic.CoreArithmeticNs2040DiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs424

open Metric

noncomputable section

def polynomial_rings_prop_of_mvpoly_poly_lem_412 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def IsMatrixDetAbsExistsPred4 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ PolynomialRingsNs360.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    PolynomialRingsNs360.IsDetMatrixLtPred g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → IsMatrixMatrixExistsPred10 g)}

theorem matrix_linear_le_lem_1538 (c x1 d core_arithmetic_le_lem_1694 y2 N : ℝ) (hy1 : 0 < core_arithmetic_le_lem_1694) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * core_arithmetic_le_lem_1694) ^ 2) = N * core_arithmetic_le_lem_1694) : c ^ 2 * core_arithmetic_le_lem_1694 * y2 ≤ N := by
  have : y2 * (c * core_arithmetic_le_lem_1694) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * core_arithmetic_le_lem_1694) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : core_arithmetic_le_lem_1694 * (c ^ 2 * core_arithmetic_le_lem_1694 * y2) ≤ core_arithmetic_le_lem_1694 * N := by
    calc core_arithmetic_le_lem_1694 * (c ^ 2 * core_arithmetic_le_lem_1694 * y2) = y2 * (c * core_arithmetic_le_lem_1694) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * core_arithmetic_le_lem_1694) ^ 2) := this
      _ = core_arithmetic_le_lem_1694 * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem abs_ne_zero_of_matrix_det_lem {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (val_fld_5610 : 1 ≤ P.sumDef_200 * C0) (val_fld_1540 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ PolynomialRingsNs360.R) (hIm : C0 * X < u.im)
    (hrel : PolynomialRingsNs360.IsDetMatrixLtPred g (P.β u i) (P.β u k)) (diff_det_eq_of_matrix_lem_6 : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → IsMatrixMatrixExistsPred10 g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := matrix_linear_eq_of_matrix_lem_604 hrel
  obtain ⟨hx1, hy1⟩ := abs_sum_le_lem_68 P hu i
  obtain ⟨hx2, hy2⟩ := abs_sum_le_lem_68 P hu k
  have hy0 := P.val_fld_6608
  have h_le_hyp_7386 : 1 ≤ u.im := hu.2.2
  have h_lt_hyp_156 : 0 < u.im := by linarith
  have h_le_hyp_3674 : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_156.le
  have h_le_hyp_8386 : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_156.le
  have h_lt_hyp_1022 : 0 < (P.β u i).im := by linarith
  have h_lt_hyp_1490 : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := matrix_linear_eq_lem_1392 _ _ _ _ _ _ _ _ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  rw [← hdet'] at key
  have h_step_hyp_61424 : 0 < X := by linarith
  have hCX : X ≤ P.sumDef_200 * C0 * X := le_mul_of_one_le_left h_step_hyp_61424.le val_fld_5610
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (abs_eq_zero_lem_258 _).resolve_left (by exact_mod_cast hc)
    have norm_le_lem_26 : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have h_eq_hyp_7272 := matrix_linear_le_lem_1538 _ _ _ _ _ _ h_lt_hyp_1022 h_lt_hyp_1490.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) norm_le_lem_26
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.sumDef_200 ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_1022.le
        have core_arithmetic_eq_lem_23628 : C0 * X * P.sumDef_200 < (P.β u i).im * P.sumDef_200 :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.sumDef_200 * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1490.le
        have core_arithmetic_eq_lem_23628 : P.sumDef_200 * (C0 * X) < P.sumDef_200 * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hdet'
  have matrix_det_le_of_cont_lem : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at matrix_det_le_of_cont_lem; simp at matrix_det_le_of_cont_lem
  have core_arithmetic_exists_lem_828 : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at matrix_det_le_of_cont_lem; simp at matrix_det_le_of_cont_lem
  have polynomial_rings_lt_lem_106 : 1 ≤ |(g 0 0 : ℝ)| := (abs_eq_zero_lem_258 _).resolve_left (by exact_mod_cast ha0)
  have core_arithmetic_eq_lem_3242 : 1 ≤ |(g 1 1 : ℝ)| := (abs_eq_zero_lem_258 _).resolve_left (by exact_mod_cast core_arithmetic_exists_lem_828)
  have h_abs_hyp_120 : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos matrix_det_le_of_cont_lem, ← hdet']; exact diff_det_eq_of_matrix_lem_6
  have h_lt_hyp_2120 : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) core_arithmetic_eq_lem_3242).trans h_abs_hyp_120
  have h_step_hyp_19662 : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) polynomial_rings_lt_lem_106).trans h_abs_hyp_120
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (abs_eq_zero_lem_258 (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [core_arithmetic_le_lem_3652, core_arithmetic_le_lem_3652] at core_arithmetic_eq_of_has_deriv_lem
    have hsi : |(P.φ i (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (norm_abs_le_lem_40 P h_lt_hyp_156 i)
    have hsk : |(P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (norm_abs_le_lem_40 P h_lt_hyp_156 k)
    have matrixLinearDef_1242 : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).im - g 0 0 * (P.φ i (PolynomialRingsNs360.complexAnalyticDef_42 u)).im := by
      linear_combination core_arithmetic_eq_of_has_deriv_lem
    have hB : |(g 1 1 : ℝ) * (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).im - g 0 0 * (P.φ i (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| + |(g 0 0 : ℝ) * (P.φ i (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (PolynomialRingsNs360.complexAnalyticDef_42 u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul h_step_hyp_19662 hsk (abs_nonneg _) h_step_hyp_61424.le
            · exact mul_le_mul h_lt_hyp_2120 hsi (abs_nonneg _) h_step_hyp_61424.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos h_lt_hyp_156]
      exact le_mul_of_one_le_left h_lt_hyp_156.le hm1
    rw [matrixLinearDef_1242] at h7
    have h_dvd_hyp_98 : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right val_fld_1540 h_step_hyp_61424.le
    linarith
  have h_le_hyp_12408 : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have coreArithmeticDef_1336 : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact core_arithmetic_exists_lem_828 h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have h_step_hyp_25312 : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast coreArithmeticDef_1336.ne'
      exact mul_right_cancel₀ hpe hm
    have h_eq_hyp_6704 : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast h_step_hyp_25312
    have hb : (g 0 1 : ℝ) = 0 := by rw [h_eq_hyp_6704] at core_arithmetic_eq_of_has_deriv_lem_2; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', h_step_hyp_25312]
  refine ⟨coreArithmeticDef_1336, h_le_hyp_12408, hik, core_arithmetic_exists_lem_828, h_step_hyp_19662, ?_⟩
  have h2 := hrel.2
  have h_eq_zero_hyp_128 : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [h_eq_zero_hyp_128, zero_mul, zero_add] at h2
  simp only [PolynomialRingsNs360.ArtinGaloisNs1844.β] at h2
  have h_lt_hyp_1426 : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have h_ne_zero_hyp_1176 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast coreArithmeticDef_1336.ne'
  have h_mvpoly_poly_hyp_58 : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff h_ne_zero_hyp_1176]
    linear_combination (-1 : ℂ) * h_lt_hyp_1426
  unfold polynomial_rings_prop_of_mvpoly_poly_lem_412
  push_cast
  rw [eq_div_iff h_mvpoly_poly_hyp_58]
  linear_combination (-1 : ℂ) * h2 + u * h_lt_hyp_1426 - P.φ i (PolynomialRingsNs360.complexAnalyticDef_42 u) * hr


theorem matrix_linear_eq_lem_11162 {u u' : ℂ} (hu : u ∈ PolynomialRingsNs360.R) (hu' : u' ∈ PolynomialRingsNs360.R) (h : PolynomialRingsNs360.complexAnalyticDef_42 u = PolynomialRingsNs360.complexAnalyticDef_42 u')
    (core_arithmetic_eq_of_has_deriv_lem_2 : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold PolynomialRingsNs360.complexAnalyticDef_42 at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h_ne_zero_hyp_818 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ h_ne_zero_hyp_818
    rw [hm]; ring
  have h_cont_hyp_12 : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases core_arithmetic_eq_of_has_deriv_lem_2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have h_eq_hyp_8490 : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne mvpoly_poly_eq_lem_1986 h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have h_lt_hyp_1384 : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem ncard_le_lem_70 (Z : Set ℂ) : (PolynomialRingsNs360.R ∩ PolynomialRingsNs360.complexAnalyticDef_42 ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := PolynomialRingsNs360.R ∩ PolynomialRingsNs360.complexAnalyticDef_42 ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn PolynomialRingsNs360.complexAnalyticDef_42 (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact matrix_linear_eq_lem_11162 hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn PolynomialRingsNs360.complexAnalyticDef_42 (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact matrix_linear_eq_lem_11162 hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem matrix_linear_eq_lem_7162 (b d matrix_linear_eq_lem_4104 d0 : ℤ) (hd : d ≠ 0) (core_arithmetic_exists_lem_828 : d0 ≠ 0) (X : ℝ) (h_step_hyp_19662 : |(d : ℝ)| ≤ X)
    (h_abs_hyp_28 : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - matrix_linear_eq_lem_4104 / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = matrix_linear_eq_lem_4104 / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h_ne_zero_hyp_1378 : (d0 : ℝ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
  by_contra coeff_ne_zero_of_val_lem
  have heq : (b : ℝ) / d - matrix_linear_eq_lem_4104 / d0 = ((b * d0 - matrix_linear_eq_lem_4104 * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - matrix_linear_eq_lem_4104 * d ≠ 0 := by
    intro hm
    apply coeff_ne_zero_of_val_lem
    rw [div_eq_div_iff hdR h_ne_zero_hyp_1378]
    have : ((b * d0 - matrix_linear_eq_lem_4104 * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (abs_eq_zero_lem_258 (b * d0 - matrix_linear_eq_lem_4104 * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 h_ne_zero_hyp_1378)
  have h_step_hyp_61424 : 0 ≤ X := (abs_nonneg _).trans h_step_hyp_19662
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_hyp_19662 h_abs_hyp_28 (abs_nonneg _) h_step_hyp_61424
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - matrix_linear_eq_lem_4104 * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem exp_le_lem_362 (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have h_le_hyp_14244 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h_le_hyp_14244
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem diff_on_diff_prop_lem_4 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i k : Fin n) :
    DifferentiableOn ℂ (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem norm_abs_le_lem_134 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold polynomial_rings_prop_of_mvpoly_poly_lem_412
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem norm_abs_le_lem_54 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k q - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k) (ball 0 1)
      (closedBall (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k z) (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0) ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k z‖ + ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [norm_abs_le_lem_134 P i k z hz, norm_abs_le_lem_134 P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (diff_on_diff_prop_lem_4 P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem matrix_linear_exists_lem_624 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : PolynomialRingsNs360.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (coreArithmeticDef_1336 : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have h_ne_zero_hyp_1176 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast coreArithmeticDef_1336.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (PolynomialRingsNs360.complexAnalyticDef_42 u) (core_arithmetic_lt_lem_606 hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, PolynomialRingsNs360.ArtinGaloisNs1844.β]
    unfold polynomial_rings_prop_of_mvpoly_poly_lem_412 at hq
    linear_combination hq - u * hr
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at matrix_linear_eq_of_mvpoly_poly_lem_12

end


open PolynomialRingsNs360.A in
theorem ncard_le_lem_18 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : PolynomialRingsNs360.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (IsMatrixDetAbsExistsPred4 P i k C X).Finite ∧ ((IsMatrixDetAbsExistsPred4 P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.val_fld_6608
  have hB0 := abs_nonneg P.B
  have h_lt_hyp_560 : 0 < 1 / P.sumDef_200 := one_div_pos.2 hy0
  by_cases h_eq_hyp_1326 : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.sumDef_200 + 2 * |P.B|, fun X hX => ?_⟩
    have val_fld_5610 : 1 ≤ P.sumDef_200 * (1 / P.sumDef_200 + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : IsMatrixDetAbsExistsPred4 P i k (1 / P.sumDef_200 + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, diff_det_eq_of_matrix_lem_6, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        abs_ne_zero_of_matrix_det_lem P i k u g X _ val_fld_5610 (by linarith) hX hu hIm hrel diff_det_eq_of_matrix_lem_6 hpos hns
      exact h_eq_hyp_1326 ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨coreArithmeticDef_1336, h_le_hyp_12408, hik⟩ := h_eq_hyp_1326
  have hiS : i ∈ S₀ := hi.resolve_right coreArithmeticDef_1336.ne'
  have h_step_hyp_19120 : k ∈ S₀ := hk.resolve_right h_le_hyp_12408.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have prop_fld_1538 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := matrix_linear_subset_lem_72 2 ![fun _ => (1 : ℂ), polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact diff_on_diff_prop_lem_4 P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k] : Fin 2 → ℂ → ℂ) j q =
        polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have val_fld_256 : ∀ v0 : ℂ, IsDiffOnDiffNormExistsPred μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_624 P S₀ i k hind hiS h_step_hyp_19120 hik coreArithmeticDef_1336 v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 coeff_ne_zero_of_val_lem⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (val_fld_256 0).1
  have hθ : 0 < matrixLinearDef_20 μ κ := by
    unfold matrixLinearDef_20
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.sumDef_200 + 2 * |P.B| + (2 * M + 1) + 4 / matrixLinearDef_20 μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have h_lt_hyp_1088 : 0 < 4 / matrixLinearDef_20 μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have h_le_hyp_4596 : 1 ≤ C := by rw [hC]; linarith
  have val_fld_5610 : 1 ≤ P.sumDef_200 * C := by
    have : P.sumDef_200 * C = 1 + P.sumDef_200 * (2 * |P.B| + (2 * M + 1) + 4 / matrixLinearDef_20 μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / matrixLinearDef_20 μ κ + 2 * (μ : ℝ))
    linarith
  have val_fld_1540 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have val_fld_1626 : 2 * M ≤ C := by rw [hC]; linarith
  have val_fld_4990 : 4 / matrixLinearDef_20 μ κ ≤ C := by rw [hC]; linarith
  have val_fld_3622 : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have h_step_hyp_61424 : 0 < X := by linarith
  have matrix_linear_exists_lem_288 : ∀ u ∈ IsMatrixDetAbsExistsPred4 P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖PolynomialRingsNs360.complexAnalyticDef_42 u‖ < matrixLinearDef_20 μ κ * (1 / 4) ∧
          ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, diff_det_eq_of_matrix_lem_6, hns⟩
    obtain ⟨-, -, -, core_arithmetic_exists_lem_828, h_step_hyp_19662, hχ⟩ := abs_ne_zero_of_matrix_det_lem P i k u g X C val_fld_5610 val_fld_1540 hX hu hIm hrel diff_det_eq_of_matrix_lem_6 hpos hns
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := exp_le_lem_362 C X u.im h_le_hyp_4596 hX hIm
    have hnorm : ‖PolynomialRingsNs360.complexAnalyticDef_42 u‖ = Real.exp (-2 * Real.pi * u.im) := PolynomialRingsNs360.exp_norm_eq_lem_42 u
    refine ⟨g 0 1, g 1 1, core_arithmetic_exists_lem_828, h_step_hyp_19662, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ matrixLinearDef_20 μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (matrixLinearDef_20 μ κ * (1 / 4)) = 4 / matrixLinearDef_20 μ κ := by field_simp
          _ ≤ C := val_fld_4990
      linarith
    · have polynomial_rings_eq_lem_148 := norm_abs_le_lem_54 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) (core_arithmetic_lt_lem_606 (by linarith [hu.2.2]))
      rw [← hM, hnorm] at polynomial_rings_eq_lem_148
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have core_arithmetic_eq_lem_23628 : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have h_dvd_hyp_98 : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact core_arithmetic_eq_lem_23628
      linarith
  by_cases coeff_ne_zero_of_val_lem : (IsMatrixDetAbsExistsPred4 P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨matrix_linear_eq_lem_4104, d0, h_step_hyp_5590, h_abs_hyp_28, h_le_hyp_8654, -, h_lt_hyp_850⟩ := matrix_linear_exists_lem_288 u0 hu0
    have IsConvexMeasureExistsPred82 := matrix_linear_eq_lem_1338 μ κ (1 / 4) _ 0 (by norm_num) (val_fld_256 (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u0)))
    have hsub : IsMatrixDetAbsExistsPred4 P i k C X ⊆ PolynomialRingsNs360.R ∩ PolynomialRingsNs360.complexAnalyticDef_42 ⁻¹'
        {z | z ∈ ball (0 : ℂ) (matrixLinearDef_20 μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, core_arithmetic_exists_lem_828, h_step_hyp_19662, hχ, h_step_hyp_47216, polynomial_rings_eq_lem_148⟩ := matrix_linear_exists_lem_288 u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 h_step_hyp_47216, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have h_eq_hyp_3334 : |(b : ℝ) / d - matrix_linear_eq_lem_4104 / d0| < 1 / X ^ 2 := by
        have h_eq_hyp_32 : ((((b : ℝ) / d - matrix_linear_eq_lem_4104 / d0 : ℝ)) : ℂ) =
            polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u0) := by
          rw [hχ, h_le_hyp_8654]; push_cast; ring
        have h_step_hyp_48100 : ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u0)‖ ≤
            ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0‖ + ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u0) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0‖ := by
          have := norm_sub_le (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0)
            (polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k (PolynomialRingsNs360.complexAnalyticDef_42 u0) - polynomial_rings_prop_of_mvpoly_poly_lem_412 P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have h_step_hyp_13094 : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, h_eq_hyp_32]
        linarith
      have h_eq_hyp_6764 := matrix_linear_eq_lem_7162 b d matrix_linear_eq_lem_4104 d0 core_arithmetic_exists_lem_828 h_step_hyp_5590 X h_step_hyp_19662 h_abs_hyp_28 h_eq_hyp_3334
      rw [hχ, h_le_hyp_8654, h_eq_hyp_6764]
    have h_step_hyp_16682 : (IsMatrixDetAbsExistsPred4 P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((ncard_le_lem_70 _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe h_step_hyp_16682, ?_⟩
    have hnc : (IsMatrixDetAbsExistsPred4 P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast h_step_hyp_16682
    have : ((IsMatrixDetAbsExistsPred4 P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end PolynomialRingsNs360.H.MatrixLinearNs424

namespace PolynomialRingsNs360.H

theorem matrix_linear_eq_lem_6838 : IsMatrixDetAbsExistsPred14 := by
  intro n P S₀ i k hind hi hk hpos
  exact PolynomialRingsNs360.H.MatrixLinearNs424.ncard_le_lem_18 P S₀ i k hind hi hk hpos

end PolynomialRingsNs360.H
