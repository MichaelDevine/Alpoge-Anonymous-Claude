import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228
import Proofs.CoreArithmetic.ComplexAnalyticNs116LogAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2040DiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace PolynomialRingsNs360.A.CoreArithmeticNs2040

theorem combinatorics_graph_lt_lem_544 (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end PolynomialRingsNs360.A.CoreArithmeticNs2040

namespace PolynomialRingsNs360.A

open PolynomialRingsNs360.A.CoreArithmeticNs2040

theorem combinatorics_graph_eq_lem_3124 (h_step_hyp_32024 : IsNormSumExistsPred) (h2b : LogInjCardStruct) : MatrixLinearNs224 := by
  intro μ κ ρ f t s hρ val_fld_256 hs h_le_hyp_11650 hnz z hz
  have h_ne_zero_hyp_248 := val_fld_256
  obtain ⟨hκ, hdiff, convexMeasureDef_642, h_ne_zero_hyp_608, h_le_hyp_2918, -⟩ := h_ne_zero_hyp_248
  set θ := matrixLinearDef_20 μ κ with h_step_hyp_38700
  have hθ : 0 < θ := matrix_linear_lt_lem_164 μ κ hκ
  have h_step_hyp_13438 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := core_arithmetic_le_lem_2624 μ κ hκ
  have h_eq_hyp_3972 := core_arithmetic_le_lem_4334 μ κ hκ
  have h_step_hyp_34214 : θ ≤ 1 / 16 := by nlinarith
  have h_dvd_hyp_98 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have h_sum_hyp_86 : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have val_fld_1586 : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have val_fld_5668 : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, h_step_hyp_58940⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖artinGaloisDef_152 (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) val_fld_5668 (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have matrix_linear_eq_lem_5150 : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := h_step_hyp_58940 ()
  have h_step_hyp_14882 : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, matrix_linear_eq_lem_5150]
  have h_eq_hyp_4546 : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ val_fld_5668.le
  have h_lt_hyp_1830 : 0 < s' := by positivity
  have h_le_hyp_4026 : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have h_le_hyp_7196 : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ val_fld_5668.le (by omega)
    have h2 := combinatorics_graph_lt_lem_544 μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [h_step_hyp_14882] at hk
  set X := ‖artinGaloisDef_152 (k : ℕ) f t‖ * s' ^ (k : ℕ) with h_step_hyp_53260
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖artinGaloisDef_152 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have core_arithmetic_eq_lem_7230 : ∀ l : Fin (μ + 1), ‖artinGaloisDef_152 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖artinGaloisDef_152 (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have h_norm_lt_hyp_42 : 0 < X := by
    have h := core_arithmetic_eq_lem_7230 ⟨convexMeasureDef_642, by omega⟩
    have : 0 < ‖artinGaloisDef_152 convexMeasureDef_642 f t‖ * s' ^ convexMeasureDef_642 := mul_pos (norm_pos_iff.mpr h_le_hyp_2918) (pow_pos h_lt_hyp_1830 _)
    simp only at h
    linarith
  have h_eq_hyp_3334 : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - artinGaloisDef_152 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have h_lt_hyp_1766 : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := h_step_hyp_32024 μ κ ρ f t hρ val_fld_256 y h_lt_hyp_1766
    have hsplit : f y - artinGaloisDef_152 (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), artinGaloisDef_152 j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, artinGaloisDef_152 (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => artinGaloisDef_152 j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, artinGaloisDef_152 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have h_abs_hyp_36 : ∀ j ∈ Finset.univ.erase k, ‖artinGaloisDef_152 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have h_step_hyp_59288 : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖artinGaloisDef_152 (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖artinGaloisDef_152 (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left h_step_hyp_59288 (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have h_sum_hyp_316 : 2 * κ * (‖y - t‖ / ρ) * (‖artinGaloisDef_152 l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖artinGaloisDef_152 l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := core_arithmetic_eq_lem_7230 ⟨l, by omega⟩
        simp only at h
        have : ‖artinGaloisDef_152 l f t‖ * ‖y - t‖ ^ l ≤ ‖artinGaloisDef_152 l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : artinGaloisDef_152 0 f t = f t := by simp [artinGaloisDef_152]
  rcases Nat.eq_zero_or_pos (k : ℕ) with core_arithmetic_exists_lem_758 | core_arithmetic_exists_lem_758
  ·
    have hX : X = ‖f t‖ := by rw [h_step_hyp_53260, core_arithmetic_exists_lem_758, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := h_eq_hyp_3334 z hzt
    rw [core_arithmetic_exists_lem_758, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have h_ne_zero_hyp_1426 : f t ≠ 0 := hnz t (mem_ball_self hs)
    have h_le_hyp_568 : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at core_arithmetic_exists_lem_758
      simp at core_arithmetic_exists_lem_758
    have h_step_hyp_47216 := hlt ⟨0, by omega⟩ h_le_hyp_568
    simp only [pow_zero, mul_one, hft] at h_step_hyp_47216
    have h_le_hyp_6196 : ‖f t‖ ≤ X / 4 := by
      refine h_step_hyp_47216.trans ?_
      exact div_le_div_of_nonneg_left h_norm_lt_hyp_42.le (by norm_num) val_fld_1586
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have h_step_hyp_11768 : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (h_step_hyp_11768.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ h_lt_hyp_1830.ne']; exact mem_closedBall_self h_lt_hyp_1830.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr h_ne_zero_hyp_1426) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ h_lt_hyp_1830.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := h_eq_hyp_3334 y hy.le
      have hak : ‖artinGaloisDef_152 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (artinGaloisDef_152 (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem convex_measure_eq_zero_lem_822 : MatrixLinearNs224 := combinatorics_graph_eq_lem_3124 complex_analytic_eq_lem_776 core_arithmetic_eq_lem_16336

end PolynomialRingsNs360.A
