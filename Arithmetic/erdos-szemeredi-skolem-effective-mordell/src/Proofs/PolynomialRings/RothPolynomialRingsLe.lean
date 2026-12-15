module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

theorem polynomial_rings_le_lem_1682 (h_step_hyp_60552 : IsMatrixLinearLePred156) {n d k r K h e t₀ : ℕ} {κ β coreArithmeticDef_2504 la lm IsSubmoduleAbsExistsPred58 G J lam s : ℝ}
    (hG : IsPolynomialRingsLePred118 n d k r K h e t₀ (κ + β) β) (hlH : 0 < coreArithmeticDef_2504) (matrix_eq_zero_lem_168 : J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504)
    (val_fld_4140 : lam = coreArithmeticDef_2504 / J) (hs : s = 1 / ((K : ℝ) + e)) (h_ne_zero_hyp_586 : 0 ≤ la) (hla : 2 * k * la ≤ coreArithmeticDef_2504) (h_le_hyp_6712 : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * coreArithmeticDef_2504) (hlu : coreArithmeticDef_2504 - la ≤ IsSubmoduleAbsExistsPred58) (h_has_deriv_hyp_10 : lm - la - (d - κ) * coreArithmeticDef_2504 + 3 / 2 * β * coreArithmeticDef_2504 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504)) + 1 / k ≤
        (K * IsSubmoduleAbsExistsPred58 + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, witt_subspace_eq_lem_1574, hn, -, -, h_le_hyp_4358, hdk, hrk, -, hdt, -, -, hnr, -, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_le_hyp_332 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast witt_subspace_eq_lem_1574
  have h_le_hyp_820 : (K : ℝ) + e ≤ k := by exact_mod_cast h_le_hyp_4358
  have h_step_hyp_31932 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have h_step_hyp_27728 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_le_hyp_8510 : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have h_lt_hyp_600 : 0 < J := by rw [matrix_eq_zero_lem_168]; positivity
  have h_le_hyp_4 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [val_fld_4140, matrix_eq_zero_lem_168]; field_simp
  have h_le_hyp_11608 : 0 ≤ lam := by rw [h_le_hyp_4]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) h_le_hyp_820
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_5284 : (r : ℝ) ≤ k := by nlinarith
  have h_le_hyp_14286 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have h_ne_zero_hyp_1696 : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ core_arithmetic_exists_lem_758]
    nlinarith
  have h_lt_hyp_1032 : 0 ≤ la / coreArithmeticDef_2504 := div_nonneg h_ne_zero_hyp_586 hlH.le
  have hη : la / coreArithmeticDef_2504 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have h_le_hyp_5230 : la / coreArithmeticDef_2504 ≤ β / 2 := by
    calc la / coreArithmeticDef_2504 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have h_step_hyp_56530 : la / coreArithmeticDef_2504 ≤ s / 2 := by
    calc la / coreArithmeticDef_2504 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have prop_fld_1538 : 0 ≤ lm / coreArithmeticDef_2504 := div_nonneg h_le_hyp_6712 hlH.le
  have hM : lm / coreArithmeticDef_2504 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have h_le_hyp_15216 : (1 - la / coreArithmeticDef_2504) * coreArithmeticDef_2504 ≤ IsSubmoduleAbsExistsPred58 := by
    have : (1 - la / coreArithmeticDef_2504) * coreArithmeticDef_2504 = coreArithmeticDef_2504 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / coreArithmeticDef_2504 - la / coreArithmeticDef_2504 - (d - (κ + β)) + β / 2) * coreArithmeticDef_2504 ≤ G := by
    have : (lm / coreArithmeticDef_2504 - la / coreArithmeticDef_2504 - (d - (κ + β)) + β / 2) * coreArithmeticDef_2504 = lm - la - (d - κ) * coreArithmeticDef_2504 + 3 / 2 * β * coreArithmeticDef_2504 := by
      field_simp; ring
    rw [this]; exact h_has_deriv_hyp_10
  have h_eq_hyp_1326 := h_step_hyp_60552 d K e t₀ k (κ + β) β (la / coreArithmeticDef_2504) s coreArithmeticDef_2504 (lm / coreArithmeticDef_2504) IsSubmoduleAbsExistsPred58 G (by omega) hs h_lt_hyp_1032 h_le_hyp_5230 h_step_hyp_56530 hlH.le prop_fld_1538
    hM ht₀ (by exact_mod_cast core_arithmetic_exists_lem_758) h_le_hyp_15216 hG' polynomial_rings_le_of_mvpoly_poly_lem_152
  have artin_galois_eq_lem_3870 : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg h_le_hyp_11608 ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ h_lt_hyp_600]
    have h_le_hyp_1962 : lam * J = coreArithmeticDef_2504 := by rw [val_fld_4140]; field_simp
    have h_le_hyp_7752 : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504 / k := by rw [matrix_eq_zero_lem_168]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504)) + 1 / k) * J =
        (1 + s) * (K + e) * coreArithmeticDef_2504 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504) * coreArithmeticDef_2504 + 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504 / k := by
      rw [add_mul, h_le_hyp_7752]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504)) := by ring
      rw [this, h_le_hyp_1962]; ring
    rw [this]
    exact h_eq_hyp_1326

theorem polynomial_rings_le_lem_638 {n d k r K h e t₀ : ℕ} {κ β coreArithmeticDef_2504 lx ly J lam s : ℝ} (hG : IsPolynomialRingsLePred118 n d k r K h e t₀ κ β)
    (hlH : 0 < coreArithmeticDef_2504) (h_step_hyp_15620 : coreArithmeticDef_2504 ≤ lx) (h_step_hyp_21018 : coreArithmeticDef_2504 ≤ ly) (matrix_eq_zero_lem_168 : J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504) (val_fld_4140 : lam = coreArithmeticDef_2504 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, witt_subspace_eq_lem_1574, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_le_hyp_332 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast witt_subspace_eq_lem_1574
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h_step_hyp_31932 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h_lt_hyp_600 : 0 < J := by rw [matrix_eq_zero_lem_168]; positivity
  have h_le_hyp_4 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [val_fld_4140, matrix_eq_zero_lem_168]; field_simp
  have h_le_hyp_11608 : 0 ≤ lam := by rw [h_le_hyp_4]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_le_hyp_1842 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_332
  refine ⟨mul_nonneg h_le_hyp_11608 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [val_fld_4140]; exact div_le_div_of_nonneg_right h_step_hyp_15620 h_lt_hyp_600.le
  have hy : lam ≤ ly / J := by rw [val_fld_4140]; exact div_le_div_of_nonneg_right h_step_hyp_21018 h_lt_hyp_600.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have h_eq_hyp_7082 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have polynomial_rings_eq_lem_5442 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_le_hyp_1842 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) h_step_hyp_31932
      _ = 1 * lam := by rw [h_le_hyp_4, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' h_le_hyp_11608
  push_cast at hx3 h_eq_hyp_7082 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end Arithmetic2.Roth
