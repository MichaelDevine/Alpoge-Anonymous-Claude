module

public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402

@[expose] public section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs594

theorem core_arithmetic_prop_lem_3284 {h N M n r r' ρ h_exists_hyp_18 C₁ C₃ E D h_step_hyp_33362 SchemesCurvesNs410 ArtinGaloisNs1126 MatrixLinearNs258 S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (h_le_hyp_10222 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (h_lt_hyp_1420 : 0 ≤ h_exists_hyp_18) (hC₁ : 0 ≤ C₁) (h_lt_hyp_1176 : 0 ≤ C₃)
    (hE : 0 ≤ E) (h_le_hyp_4022 : 0 ≤ L) (val_fld_5668 : L ≤ 1)
    (hD : D ≤ h * h_step_hyp_33362 * (eq * L) + h_exists_hyp_18 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (h_mem_hyp_1024 : S * h_step_hyp_33362 = SchemesCurvesNs410) (h_mem_hyp_1310 : ArtinGaloisNs1126 + MatrixLinearNs258 = SchemesCurvesNs410)
    (h_le_hyp_2730 : 0 ≤ ArtinGaloisNs1126) (h_step_hyp_59764 : ArtinGaloisNs1126 ≤ M * (r' + 1) * r) (h_le_hyp_9130 : 0 ≤ MatrixLinearNs258) (hWp : MatrixLinearNs258 ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (matrix_linear_eq_zero_lem_1192 : eq - e' ≤ 3 * r' + 2 * n) (h_le_hyp_5910 : eA ≤ eq) (h_step_hyp_44916 : eq - eA ≤ (h_exists_hyp_18 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (h_exists_hyp_18 * r + 1) + h - h * ArtinGaloisNs1126 * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * MatrixLinearNs258) * (eA * L) +
        ((6 * A + 11 + 2 * h_exists_hyp_18) + C₁ * (A + 2) * (h_exists_hyp_18 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have prop_fld_1538 : 0 ≤ M := by linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have h_ne_zero_hyp_980 : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg prop_fld_1538 hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh prop_fld_1538) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB val_fld_4070
  have h1 : S * D ≤ h * (ArtinGaloisNs1126 + MatrixLinearNs258) * (eq * L) + h_exists_hyp_18 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ h_exists_hyp_18 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg h_lt_hyp_1420 hh) prop_fld_1538) hF
    calc S * D ≤ S * (h * h_step_hyp_33362 * (eq * L) + h_exists_hyp_18 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * h_step_hyp_33362) * (eq * L) + S * (h_exists_hyp_18 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * h_step_hyp_33362) * (eq * L) + (r' + 1) * (h_exists_hyp_18 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (ArtinGaloisNs1126 + MatrixLinearNs258) * (eq * L) + h_exists_hyp_18 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [h_mem_hyp_1024, ← h_mem_hyp_1310]; ring
  have h2 : h * ArtinGaloisNs1126 * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) val_fld_5668
      linarith
    have a2 : ArtinGaloisNs1126 ≤ M * (r' + 1) * n := h_step_hyp_59764.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * ArtinGaloisNs1126 * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) h_le_hyp_4022)
            (mul_nonneg hh (mul_nonneg hMr core_arithmetic_le_lem_1142))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * MatrixLinearNs258 * ((eq - eA) * L) ≤ (h_exists_hyp_18 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (h_exists_hyp_18 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) val_fld_5668
      linarith
    have a2 : MatrixLinearNs258 ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * MatrixLinearNs258 * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((h_exists_hyp_18 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) h_le_hyp_4022)
            (mul_nonneg hh (mul_nonneg hMr core_arithmetic_le_lem_1142))
      _ = (h_exists_hyp_18 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (h_exists_hyp_18 * r + 1) ≤
      C₁ * (A + 2) * (h_exists_hyp_18 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : h_exists_hyp_18 * r + 1 ≤ (h_exists_hyp_18 + 1) * n := by
      have : h_exists_hyp_18 * r ≤ h_exists_hyp_18 * n := mul_le_mul_of_nonneg_left hrn h_lt_hyp_1420
      linarith
    have a0 : 0 ≤ h_exists_hyp_18 * r + 1 := by have := mul_nonneg h_lt_hyp_1420 hr; linarith
    have a3 : ρ * (h_exists_hyp_18 * r + 1) ≤ (A + 2) * n * ((h_exists_hyp_18 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) core_arithmetic_le_lem_1142)
    calc C₁ * h * (M * (r' + 1)) * ρ * (h_exists_hyp_18 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (h_exists_hyp_18 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((h_exists_hyp_18 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (h_exists_hyp_18 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have core_arithmetic_eq_lem_23628 : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg h_lt_hyp_1176 hh) hMr) val_fld_4070)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + h_exists_hyp_18) + C₁ * (A + 2) * (h_exists_hyp_18 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ h_exists_hyp_18 + 1)
    have := mul_nonneg h_lt_hyp_1176 (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_ne_zero_hyp_980 hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 val_fld_4070
  have e2 := mul_le_mul_of_nonneg_left h2 val_fld_4070
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h3 val_fld_4070
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left h4 val_fld_4070
  have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_left h5 val_fld_4070
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs594
