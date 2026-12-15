module
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureNs466

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1386

variable {e : ℝ → ℝ} {η h : ℝ}

theorem core_arithmetic_eq_zero_of_abs_lem_6 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (coreArithmeticDef_400 η h : ℤ) < |r|) : expDef_44 e h r = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hs := he.supp _ coeff_ne_zero_of_val_lem
  have hρ : η / h ≤ (coreArithmeticDef_400 η h : ℝ) := Nat.le_ceil _
  have hr' : (coreArithmeticDef_400 η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have h_mvpoly_poly_hyp_12 : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h_mvpoly_poly_hyp_12
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h_mvpoly_poly_hyp_12
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem core_arithmetic_le_lem_1530 (he : ConvexMeasureNs466 η e) (hη : 0 < η) : 1 / 8 ≤ sumDef_574 e η h := by
  unfold sumDef_574
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(coreArithmeticDef_400 η h : ℤ)) (coreArithmeticDef_400 η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => expDef_44 e h r) (fun r _ => he.nonneg _) h0
  have h1 : expDef_44 e h 0 = e 1 := by simp [expDef_44]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem core_arithmetic_lt_lem_852 (he : ConvexMeasureNs466 η e) (hη : 0 < η) : 0 < sumDef_574 e η h := by
  linarith [core_arithmetic_le_lem_1530 (h := h) he hη]

theorem core_arithmetic_eq_zero_lem_1038 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - coreArithmeticDef_400 η h) (t + coreArithmeticDef_400 η h)) : expDef_44 e h (t - j) = 0 := by
  apply core_arithmetic_eq_zero_of_abs_lem_6 he hη val_fld_128 hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem core_arithmetic_eq_zero_lem_770 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ sumDef_582 e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (core_arithmetic_lt_lem_852 he hη).le

theorem core_arithmetic_eq_zero_lem_734 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - coreArithmeticDef_400 η h ∨ j₂ + coreArithmeticDef_400 η h ≤ t) : sumDef_582 e η h j₁ j₂ t = 0 := by
  unfold sumDef_582
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply core_arithmetic_eq_zero_lem_1038 he hη val_fld_128 hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem core_arithmetic_eq_lem_20712 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    sumDef_582 e η h j₁ j₂ t + sumDef_582 e η h j₂ j₃ t = sumDef_582 e η h j₁ j₃ t := by
  unfold sumDef_582
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end ConvexMeasureNs1386
end AnalyticZeroFree
