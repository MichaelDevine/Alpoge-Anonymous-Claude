import Proofs.PolynomialRings.RothPolynomialRings1134Part2
import Proofs.PolynomialRings.RothTheoremAbsLePoly

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

theorem log_le_lem_334 {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast hd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_lt_hyp_998 : 0 < L := by linarith
  have h_lt_hyp_346 : 0 < L + 1 := by linarith
  have h_log_abs_hyp_6 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h_log_le_hyp_836 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_lt_hyp_842
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_step_hyp_37910 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log h_lt_hyp_346 h2
    rw [Real.log_mul two_ne_zero h_lt_hyp_998.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos h_lt_hyp_842 h_lt_hyp_998).ne' (pow_ne_zero _ h_lt_hyp_346.ne'),
    Real.log_mul h_lt_hyp_842.ne' h_lt_hyp_998.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_37910 h_lt_hyp_842.le, mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_3242 h_log_abs_hyp_6]

theorem coprime_le_lem (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, matrix_linear_eq_lem_10524, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have h_ne_zero_hyp_1612 : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', h_ne_zero_hyp_1612, ?_, Int.isCoprime_iff_gcd_eq_one.mpr matrix_linear_eq_lem_10524, ?_⟩
  · nlinarith
  · have h_eq_hyp_9244 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast h_ne_zero_hyp_1612.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem polynomial_rings_le_of_log_lem_2 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem polynomial_rings_lt_of_log_lem {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem polynomial_rings_prop_of_poly_log_lem_2 {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h_step_hyp_26672 : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) < |α - x /
            y|) :
    IsPolyLogIrredEqZeroPred d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy diff_on_diff_exists_lem_8
  have prop_fld_1074 : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y ≠ 0 :=
      PolynomialRingsNs2266.polynomial_rings_ne_zero_of_poly_irred_lem hfd hd hirr x y hy.ne'
  have val_fld_5668 : 1 ≤ coefficientNorm f := by
    rw [← PolynomialRingsNs2266.supp_mem_of_poly_lem_2 d f]
    apply PolynomialRingsNs2266.supp_le_of_mvpoly_poly_lem_18
    intro h
    apply hF0
    rw [h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  have h_log_abs_hyp_6 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg val_fld_5668
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set MatrixLinearNs2444 := 1 + Real.log (coefficientNorm f) with h_le_hyp_5712
  have h_le_hyp_7010 : 1 ≤ MatrixLinearNs2444 := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have val_fld_5822 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have h_ideal_eq_hyp_18 : e * T = 1 := by
    rw [he]
    field_simp
  have val_fld_4704 : 0 ≤ C * MatrixLinearNs2444 := mul_nonneg hC (by linarith)
  have h_eq_hyp_6070 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * MatrixLinearNs2444 ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) val_fld_4704]
  have h_step_hyp_43492 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * MatrixLinearNs2444 ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left h_eq_hyp_6070 he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * MatrixLinearNs2444
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * MatrixLinearNs2444) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * MatrixLinearNs2444) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * MatrixLinearNs2444 * (e * T) by ring, h_ideal_eq_hyp_18, mul_one]
      _ ≤ e * Real.log y := this
  have h_log_height_hyp_32 : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have h_log_hyp_524 : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ 2 * d * MatrixLinearNs2444 :=
    log_le_lem_334 (by omega) val_fld_5668
  obtain ⟨x', y', h_ne_zero_hyp_1612, h_step_hyp_54270, matrix_linear_eq_lem_10524, heq⟩ := coprime_le_lem x hy
  have h_lt_hyp_304 : (0 : ℝ) < y' := by exact_mod_cast h_ne_zero_hyp_1612
  have h_le_hyp_4104 : (1 : ℝ) ≤ y' := by exact_mod_cast h_ne_zero_hyp_1612
  have h_log_le_hyp_1166 : Real.log y' ≤ Real.log y := Real.log_le_log h_lt_hyp_304 (by exact_mod_cast h_step_hyp_54270)
  have h_log_le_hyp_110 : 0 ≤ Real.log y' := Real.log_nonneg h_le_hyp_4104
  rw [heq] at h1 ⊢
  by_cases h_mem_hyp_3830 : 3 ≤ d ∧ C * MatrixLinearNs2444 ≤ Real.log y'
  · have hR := h_step_hyp_26672 h_mem_hyp_3830.1 f hfd hirr α hα x' y' h_ne_zero_hyp_1612 matrix_linear_eq_lem_10524 h1 h_mem_hyp_3830.2
    refine lt_of_le_of_lt ?_ hR
    have h_lt_hyp_1470 : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) := by
      positivity
    apply polynomial_rings_le_of_log_lem_2 prop_fld_1074 h_lt_hyp_1470
    rw [Real.log_div (Real.rpow_pos_of_pos h_lt_hyp_304 _).ne' h_ideal_norm_ideal_lt_hyp_12.ne', Real.log_rpow h_lt_hyp_304]
    have h_step_hyp_13094 : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h_step_hyp_13094]
    have hK' : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ MatrixLinearNs2444)]
    linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_1166 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := abs_le_of_poly_irred_lem hfd hd hirr hα h_ne_zero_hyp_1612 h1
    refine lt_of_lt_of_le ?_ hL
    have h_lt_hyp_1470 : 0 < 1 / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply polynomial_rings_lt_of_log_lem prop_fld_1074 h_lt_hyp_1470
    rw [one_div, Real.log_inv, Real.log_mul h_ideal_norm_ideal_lt_hyp_12.ne' (pow_pos h_lt_hyp_304 d).ne', Real.log_pow]
    by_cases h_poly_hyp_102 : 3 ≤ d
    · have hlt : Real.log y' < C * MatrixLinearNs2444 := by
        by_contra hc
        exact h_mem_hyp_3830 ⟨h_poly_hyp_102, not_lt.mp hc⟩
      have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * MatrixLinearNs2444) := mul_lt_mul_of_pos_left hlt core_arithmetic_exists_lem_828
      have hB : (d : ℝ) * (C * MatrixLinearNs2444) + 2 * d * MatrixLinearNs2444 ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have h_norm_lt_hyp_22 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left val_fld_5822 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) val_fld_4704,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ MatrixLinearNs2444)]
      have h_log_le_hyp_696 : 0 ≤ e * Real.log y := mul_nonneg he0.le h_log_height_hyp_32
      linarith
    · have has_deriv_eq_lem_62 : d = 2 := by omega
      subst has_deriv_eq_lem_62
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at h_step_hyp_43492 h_log_hyp_524 hA ⊢
      linarith

theorem polynomial_rings_prop_of_poly_log_lem {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : IsMvpolyPolyLePred12 adm C)
    {d t : ℕ} (hK : adm (polynomialRingsDef_792 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) : ℝ) * (1 + Real.log (coefficientNorm f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) < |α - x / y|
        := by
  have prop_fld_1074 : (0 : ℝ) < y := by exact_mod_cast hy
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h_poly_hyp_102 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_hyp_10732 : 1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((polynomialRingsDef_224 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold polynomialRingsDef_224; push_cast; ring]
  have h_step_hyp_16768 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_hyp_40874 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have abs_eq_lem_1206 : 1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [h_step_hyp_10732]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [h_step_hyp_10732]
    field_simp
    ring
  have hn : 2 ≤ polynomialRingsDef_792 d t := by
    unfold polynomialRingsDef_792
    omega
  have hF0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y ≠ 0 :=
      PolynomialRingsNs2266.polynomial_rings_ne_zero_of_poly_irred_lem hfd (by omega) hirr x y
      hy.ne'
  have val_fld_5668 : 1 ≤ coefficientNorm f := by
    rw [← PolynomialRingsNs2266.supp_mem_of_poly_lem_2 d f]
    apply PolynomialRingsNs2266.supp_le_of_mvpoly_poly_lem_18
    intro h
    apply hF0
    rw [h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  have hM : (y : ℝ) ≤ mvpolyPolyAbsDef_56 x y := by
    unfold mvpolyPolyAbsDef_56
    rw [abs_of_pos prop_fld_1074]
    exact le_max_right _ _
  have hMp : 0 < mvpolyPolyAbsDef_56 x y := lt_of_lt_of_le prop_fld_1074 hM
  have h_diff_on_diff_eventually_hyp : (C (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) : ℝ) * (1 + Real.log (PolynomialRingsNs2010 (PolynomialRingsNs2266.mvpolyPolySuppDef_96
      d f))) ≤
      Real.log (mvpolyPolyAbsDef_56 x y) := by
    rw [PolynomialRingsNs2266.supp_mem_of_poly_lem_2]
    exact hY.trans (Real.log_le_log prop_fld_1074 hM)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hC (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) hn hd _ hK abs_eq_lem_1206 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f)
    ⟨PolynomialRingsNs2266.polynomial_rings_prop_of_poly_nat_deg_lem hfd.le,
        PolynomialRingsNs2266.mvpoly_poly_prop_of_irred_lem hfd hirr⟩ x y hxy hF0 h_diff_on_diff_eventually_hyp
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1) with h_step_hyp_46612
  have h_step_hyp_4904 : 0 ≤ E := by
    rw [h_step_hyp_46612]
    linarith
  have h_step_hyp_38824 : (0 : ℝ) < |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have val_fld_1900 : mvpolyPolyAbsDef_56 x y ^ E < |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log h_step_hyp_38824]
    apply Real.exp_lt_exp.mpr
    linarith [polynomial_rings_le_of_mvpoly_poly_lem_152]
  have polynomial_rings_eq_lem_5492 : (y : ℝ) ^ E < |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (PolynomialRingsNs2266.mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow prop_fld_1074.le hM h_step_hyp_4904) val_fld_1900
  have mvpoly_poly_ideal_exists_lem_42 := abs_le_of_poly_irred_lem_2 hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add prop_fld_1074, ← hsum, h_step_hyp_46612]
    congr 1
    ring
  have h_lt_hyp_842 : (0 : ℝ) < d := by linarith
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    positivity
  rw [div_lt_iff₀ h_ideal_norm_ideal_lt_hyp_12]
  have h_eq_hyp_1326 : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le polynomial_rings_eq_lem_5492 mvpoly_poly_ideal_exists_lem_42
  have := lt_of_mul_lt_mul_left h_eq_hyp_1326 (pow_nonneg prop_fld_1074.le d)
  linarith


theorem polynomial_rings_prop_lem_58 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : IsPolynomialRingsLePred90 (polynomialRingsDef_792 d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold IsPolynomialRingsLePred90
  have val_fld_5822 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have val_fld_2864 : (t : ℝ) + 1 ≠ 0 := by linarith
  have prop_fld_1244 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_step_hyp_5388 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at prop_fld_1244 h_step_hyp_5388 ⊢
  have h_le_hyp_5262 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have polynomial_rings_eq_lem_1442 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_step_hyp_62116 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h_le_hyp_6742 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h_le_hyp_6742, le_div_iff₀ (by positivity)]
    nlinarith
  have matrix_linear_eq_lem_5150 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have matrix_linear_eq_lem_6442 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_abs_hyp_162 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have matrix_linear_eq_lem_7668 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ polynomial_rings_eq_lem_1442 matrix_linear_eq_lem_5150 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_abs_hyp_162]; linarith)
      _ ≤ 1 / 2 := matrix_linear_eq_lem_6442
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : polynomialRingsDef_792 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold polynomialRingsDef_792
    ring
  have hpn : (1 - x) ^ polynomialRingsDef_792 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ polynomialRingsDef_792 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one polynomial_rings_eq_lem_1442 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg polynomial_rings_eq_lem_1442 _) matrix_linear_eq_lem_7668 _
  have core_arithmetic_eq_lem_3242 : (d : ℝ) * (1 - x) ^ polynomialRingsDef_792 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ polynomialRingsDef_792 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t * (1 - x) ^ polynomialRingsDef_792 d t)
      = ((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t * ((d : ℝ) * (1 - x) ^ polynomialRingsDef_792 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t * 1 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 (by positivity)
    _ = ((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t := mul_one _

theorem polynomial_rings_eq_lem_5524 : IsPolynomialRingsEqPred1420 := by
  intro C hC d t hd
  have h := polynomial_rings_prop_of_poly_log_lem_2 (t := t) hd (C := (C (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun h_poly_hyp_102 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      polynomial_rings_prop_of_poly_log_lem (adm := IsPolynomialRingsLePred90) hC (polynomial_rings_prop_lem_58 (by omega) t) h_poly_hyp_102 hfd hirr hα hy hxy h1 hY)
  unfold mvpolyPolyPrimeDef_14
  push_cast
  exact h

end ExplicitBounds.RothTheorem
