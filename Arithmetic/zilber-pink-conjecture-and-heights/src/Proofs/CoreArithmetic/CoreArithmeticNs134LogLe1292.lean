module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphLe
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure14
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart3
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleLogCardLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe1010

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem log_le_lem_1292 {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + coreArithmeticDef_2634 (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) +
        3 * coreArithmeticDef_2634 ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have h_le_hyp_8176 : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast h_le_hyp_8176
  have h_le_hyp_13222 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have h_le_hyp_10136 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have h_step_hyp_61424 : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := log_le_lem_332 (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := CoreArithmeticNs1568.log_le_lem_942 (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have log_sum_prod_exists_lem := CoreArithmeticNs1568.log_le_lem_942 (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have abelian_heights_eq_lem_2914 := CoreArithmeticNs1568.log_le_lem_942 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have h_lt_hyp_998 : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans polynomial_rings_mem_of_mvpoly_poly_lem_170 hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have witt_subspace_eq_lem_336 : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_lt_hyp_998
    linarith
  have core_arithmetic_exists_lem_182 : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_lt_hyp_998
    linarith
  have matrix_linear_ne_zero_lem_334 : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have ideal_iff_lem_88 : 160 * (R₀ : ℝ) ^ 2 * X + 3 * coreArithmeticDef_2634 (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at log_sum_prod_exists_lem; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX h_step_hyp_61424 (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left ideal_iff_lem_88 (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have core_arithmetic_exists_lem_1208 : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this h_lt_hyp_998
    linarith
  push_cast at m1 abelian_heights_eq_lem_2914
  nlinarith

theorem convex_measure_prop_of_log_abs_lem_6 {C : ℝ} (hC : 777 ≤ C) : d.IsCoprimeLePred6 C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : CoreArithmeticNs1568.WittSubspaceNs66 a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have h_eq_hyp_1778 := h.PolynomialRingsNs1248
  have h_eq_hyp_2696 := h.core_arithmetic_le_lem_5328
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have h_step_hyp_21172 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have h_step_hyp_31662 := CoreArithmeticNs2276.log_abs_le_lem_44 d (hfin 0) h_step_hyp_21172 hca
  have diff_on_diff_exists_lem_8 : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [diff_on_diff_exists_lem_8] at h_step_hyp_31662
  have hb := h.IsPolynomialRingsLePred d h_step_hyp_31662
  have hab' := h.InjSurjStruct d (log_le_lem_1248 d (le_refl 200))
  have hg := CoreArithmeticFieldNs48.log_sum_le_lem_156 h.primeCardDef d ν (show 2 * h.primeCardDef.PolynomialRingsNs1248 ≤ 2 * E.PolynomialRingsNs1248 by rw [h_eq_hyp_2696, h_eq_hyp_1778]; omega)
  have hH : h.primeCardDef.H = 1 := rfl
  have h3 : ∑ v, -d.logSumDef_14 ν (h.primeCardDef.z v) = -(d.logSumDef_14 ν (E.z 0) + d.logSumDef_14 ν (E.z 1) + d.logSumDef_14 ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := log_le_lem_1292 hR₀ hR₁ h_eq_hyp_1778
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have h_step_hyp_4762 : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 3 * Real.log (2 * E.PolynomialRingsNs1248) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.PolynomialRingsNs1248 : ℝ)) = ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have val_fld_4704 := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
