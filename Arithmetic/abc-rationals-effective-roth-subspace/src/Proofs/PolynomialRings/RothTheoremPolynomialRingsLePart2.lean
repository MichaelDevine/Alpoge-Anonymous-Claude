import Proofs.PolynomialRings.RothPolynomialRings1134Part2

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

theorem polynomial_rings_le_lem_1892 {n d k K h e t₀ : ℕ} {κ coreArithmeticDef_2504 ly J lam s : ℝ} (hG : IsPolynomialRingsLePred16 n d k K
    h e t₀ κ) (hlH : 0 < coreArithmeticDef_2504)
    (h_step_hyp_21018 : coreArithmeticDef_2504 ≤ ly) (matrix_eq_zero_lem_168 : J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504) (val_fld_4140 : lam = coreArithmeticDef_2504 / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, witt_subspace_eq_lem_1574, -, -, -, -, -, -, mvpoly_poly_ideal_exists_lem_42, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_le_hyp_332 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast witt_subspace_eq_lem_1574
  have h_lt_hyp_600 : 0 < J := by rw [matrix_eq_zero_lem_168]; positivity
  have h_le_hyp_4 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [val_fld_4140, matrix_eq_zero_lem_168]; field_simp
  have h_le_hyp_11608 : 0 ≤ lam := by rw [h_le_hyp_4]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg h_le_hyp_11608 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [val_fld_4140]; exact div_le_div_of_nonneg_right h_step_hyp_21018 h_lt_hyp_600.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [h_le_hyp_4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem polynomial_rings_le_lem_1010 {n d k K h e t₀ : ℕ} {κ coreArithmeticDef_2504 lx ly J lam s : ℝ} (hG : IsPolynomialRingsLePred16 n d k
    K h e t₀ κ) (hlH : 0 < coreArithmeticDef_2504)
    (h_step_hyp_15620 : coreArithmeticDef_2504 ≤ lx) (h_step_hyp_21018 : coreArithmeticDef_2504 ≤ ly) (matrix_eq_zero_lem_168 : J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504) (val_fld_4140 : lam = coreArithmeticDef_2504 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, witt_subspace_eq_lem_1574, -, -, -, -, hdk, -, -, -⟩ := hG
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
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have h_eq_hyp_7082 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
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

end ExplicitBounds.RothTheorem
