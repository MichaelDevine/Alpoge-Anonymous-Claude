module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma core_arithmetic_lt_lem_902 {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma abelian_heights_lt_lem_86 (W : WeierstrassCurve ℤ) : 0 < (abelianHeightsDef_422 W : ℝ) := by
  unfold abelianHeightsDef_422 prodDef_90
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma log_lt_lem_32 : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma abelian_heights_eq_lem_1570 (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_dvd_hyp_98 : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have core_arithmetic_eq_lem_23628 : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem abelian_heights_le_lem_438 : IsCoreArithmeticEqPred2818 := by
  intro h_le_hyp_8720 K hK m W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((abelianHeightsDef_130 m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [abelianHeightsDef_130]
    push_cast
    ring
  set K' : ℝ := max ((K (abelianHeightsDef_130 m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have log_height_abs_le_lem : NaturalInequalityAt (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact core_arithmetic_lt_lem_902 (hK (abelianHeightsDef_130 m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have h_le_hyp_15370 : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := h_le_hyp_8720 _ K' hε0 h_le_hyp_15370 hK1 log_height_abs_le_lem W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hN := abelian_heights_lt_lem_86 W
  rw [Real.log_mul (by norm_num) hN.ne', abelian_heights_eq_lem_1570] at h
  have hC : ((abelianHeightsDef_330 K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [abelianHeightsDef_330, hK']
    push_cast
    ring
  rw [hC]
  have h_eq_hyp_1320 := log_lt_lem_32
  have h_eq_hyp_8478 : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h_lt_hyp_334 : 0 < log 6 := Real.log_pos (by norm_num)
  have core_arithmetic_exists_lem_758 : 0 ≤ log K' := Real.log_nonneg hK1
  have h_le_hyp_14978 : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have prop_fld_1244 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha core_arithmetic_exists_lem_758
  have h_le_hyp_13886 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_eq_hyp_8478]; linarith)
  nlinarith
