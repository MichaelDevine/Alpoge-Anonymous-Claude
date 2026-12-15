import Proofs.CoreArithmetic.PositivityNormExistsPred10

namespace Arithmetic2.Roth.Positivity

open Complex

theorem norm_le_lem_58 {l b : ℂ} {a : ℝ} (hl : ‖l‖ = 1)
    (hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1) (h : ∀ m : ℕ, 0 ≤ a + 2 * (b * l ^ m).re) :
    2 * ‖b‖ ≤ a := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using h 0
  have core_arithmetic_prop_lem_3428 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  set w : ℂ := -(starRingEnd ℂ b) / (‖b‖ : ℂ) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos core_arithmetic_prop_lem_3428, div_self core_arithmetic_prop_lem_3428.ne']
  have h_norm_ne_zero_hyp_2 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_prop_lem_3428.ne'
  have h_ne_zero_hyp_1932 : b * starRingEnd ℂ b = (‖b‖ : ℂ) ^ 2 := Complex.mul_conj' b
  have h_step_hyp_59016 : b * w = -(‖b‖ : ℂ) := by
    rw [hw, mul_div_assoc', mul_neg, h_ne_zero_hyp_1932]
    field_simp
  have hbw : (b * w).re = -‖b‖ := by
    rw [h_step_hyp_59016]
    simp
  by_contra hlt
  push Not at hlt
  have hε : 0 < (2 * ‖b‖ - a) / (4 * ‖b‖) := by
    apply div_pos <;> linarith
  obtain ⟨m, hm⟩ := norm_lt_lem_16 hl hwn hlr hε
  have h1 : (b * l ^ m).re ≤ (b * w).re + ‖b‖ * ‖l ^ m - w‖ := by
    have : b * l ^ m = b * w + b * (l ^ m - w) := by ring
    rw [this, Complex.add_re]
    have := Complex.re_le_norm (b * (l ^ m - w))
    rw [norm_mul] at this
    linarith
  have h2 : ‖b‖ * ‖l ^ m - w‖ ≤ ‖b‖ * ((2 * ‖b‖ - a) / (4 * ‖b‖)) :=
    mul_le_mul_of_nonneg_left hm.le core_arithmetic_prop_lem_3428.le
  have h3 : ‖b‖ * ((2 * ‖b‖ - a) / (4 * ‖b‖)) = (2 * ‖b‖ - a) / 4 := by
    field_simp
  have := h m
  linarith

theorem core_arithmetic_le_of_norm_lem_16 {l b b₀ : ℂ} {a a₀ : ℝ} (hl : ‖l‖ = 1) (hab : 2 * ‖b‖ < a) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ,
      0 ≤ x * (a + 2 * (b * l ^ m).re) + (a₀ + 2 * (b₀ * l ^ m).re) := by
  refine ⟨(|a₀| + 2 * ‖b₀‖) / (a - 2 * ‖b‖), fun x hx m => ?_⟩
  have hlm : ‖l ^ m‖ = 1 := by rw [norm_pow, hl, one_pow]
  have h1 : -‖b‖ ≤ (b * l ^ m).re := by
    have := Complex.abs_re_le_norm (b * l ^ m)
    rw [norm_mul, hlm, mul_one] at this
    linarith [abs_le.mp this]
  have h2 : -‖b₀‖ ≤ (b₀ * l ^ m).re := by
    have := Complex.abs_re_le_norm (b₀ * l ^ m)
    rw [norm_mul, hlm, mul_one] at this
    linarith [abs_le.mp this]
  have hd : 0 < a - 2 * ‖b‖ := by linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hx' : |a₀| + 2 * ‖b₀‖ ≤ x * (a - 2 * ‖b‖) := by rwa [div_le_iff₀ hd] at hx
  have h3 : x * (a - 2 * ‖b‖) ≤ x * (a + 2 * (b * l ^ m).re) :=
    mul_le_mul_of_nonneg_left (by linarith) hx0
  linarith [neg_abs_le a₀]

theorem core_arithmetic_le_lem_2404 {A B C g₀ : ℝ} (hA : 0 < A) (hg : 0 < g₀ ∨ (g₀ = 0 ∧ B = 0)) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ θ : ℝ,
      0 ≤ (A * x + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀ := by
  rcases hg with hg | ⟨rfl, rfl⟩
  · refine ⟨(B ^ 2 / (2 * g₀) + |C|) / A, fun x hx θ => ?_⟩
    set P := A * x + C with hP
    have h_le_hyp_15198 : B ^ 2 ≤ 2 * P * g₀ := by
      have h1 : B ^ 2 / (2 * g₀) + |C| ≤ A * x := by
        rw [div_le_iff₀ hA] at hx
        linarith
      have h2 : B ^ 2 / (2 * g₀) ≤ P := by linarith [neg_abs_le C]
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    have hP0 : 0 ≤ P := by nlinarith [sq_nonneg B]
    set s := Real.sin (θ / 2)
    set c := Real.cos (θ / 2)
    have hcos : 1 - Real.cos θ = 2 * s ^ 2 := by
      have := Real.cos_sq_add_sin_sq (θ / 2)
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have h_mem_hyp_3698 : Real.sin θ = 2 * s * c := by
      have h := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have mvpoly_poly_supp_mem_lem_114 : B * (s * c) ≥ -(|B| * |s|) := by
      have : |B * (s * c)| ≤ |B| * |s| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg s)
          (Real.abs_cos_le_one _)) (abs_nonneg B)
      linarith [neg_abs_le (B * (s * c))]
    rw [hcos, h_mem_hyp_3698]
    have det_eq_lem_132 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    have key : 0 ≤ 2 * P * |s| ^ 2 - 2 * |B| * |s| + g₀ := by
      have h1 : 0 ≤ (|B| * |s| - g₀) ^ 2 := sq_nonneg _
      have h2 : B ^ 2 * |s| ^ 2 ≤ 2 * P * g₀ * |s| ^ 2 :=
        mul_le_mul_of_nonneg_right h_le_hyp_15198 (sq_nonneg _)
      have h3 : 0 ≤ g₀ * (2 * P * |s| ^ 2 - 2 * |B| * |s| + g₀) := by
        rw [← sq_abs B] at h2
        nlinarith [h1, h2]
      exact (mul_nonneg_iff_of_pos_left hg).mp h3
    rw [det_eq_lem_132]
    linarith
  · refine ⟨-C / A, fun x hx θ => ?_⟩
    have : 0 ≤ A * x + C := by
      rw [div_le_iff₀ hA] at hx
      linarith
    have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    simpa using mul_nonneg this h1

end Arithmetic2.Roth.Positivity
