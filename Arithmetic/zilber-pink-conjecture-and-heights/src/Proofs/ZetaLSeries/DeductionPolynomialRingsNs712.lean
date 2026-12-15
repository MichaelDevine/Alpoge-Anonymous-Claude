import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionExpLe44
import Proofs.ZetaLSeries.DeductionExpNormLe
import Proofs.WittSubspace.DeductionNormLe1078
import Proofs.ZetaLSeries.DeductionNormLe584

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private def PolynomialRingsNs712 (g : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)

private lemma zeta_lseries_le_of_exp_norm_lem (g : ℂ → ℂ) (C : ℝ) (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)) :
    0 ≤ C := by
  have h0 := h 0
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

private lemma matrix_linear_mem_of_mvpoly_poly_lem_34 (g h : ℂ → ℂ) (hg : PolynomialRingsNs712 g) (hh : PolynomialRingsNs712 h) : PolynomialRingsNs712 (fun s => g s * h s) := by
  obtain ⟨C₁, h₁⟩ := hg
  obtain ⟨C₂, h₂⟩ := hh
  have c1 := zeta_lseries_le_of_exp_norm_lem g C₁ h₁
  have c2 := zeta_lseries_le_of_exp_norm_lem h C₂ h₂
  refine ⟨C₁ * C₂ + C₁ + C₂, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h_le_hyp_14082 : 0 ≤ C₁ * C₂ := mul_nonneg c1 c2
  calc ‖g s * h s‖ = ‖g s‖ * ‖h s‖ := norm_mul _ _
    _ ≤ (C₁ * Real.exp (C₁ * ‖s‖ ^ 2)) * (C₂ * Real.exp (C₂ * ‖s‖ ^ 2)) :=
        mul_le_mul (h₁ s) (h₂ s) (norm_nonneg _) (mul_nonneg c1 (Real.exp_pos _).le)
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * ‖s‖ ^ 2) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma zeta_lseries_eq_lem_18 : PolynomialRingsNs712 (fun _ => 1) :=
  ⟨1, fun s => by rw [norm_one, one_mul, one_mul]; exact Real.one_le_exp (by positivity)⟩

private lemma matrix_linear_mem_of_mvpoly_poly_lem_226 (g : ℂ → ℂ) (hg : PolynomialRingsNs712 g) (n : ℕ) : PolynomialRingsNs712 (fun s => g s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using zeta_lseries_eq_lem_18
  | succ n ih => simpa only [pow_succ] using matrix_linear_mem_of_mvpoly_poly_lem_34 _ _ ih hg

private lemma zeta_lseries_eq_lem_72 (g : ℂ → ℂ) (hg : PolynomialRingsNs712 g) : PolynomialRingsNs712 (fun s => g (s + 1)) := by
  obtain ⟨C, hC⟩ := hg
  have c0 := zeta_lseries_le_of_exp_norm_lem g C hC
  have e0 : 0 ≤ C * Real.exp (2 * C) := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp (2 * C) + 2 * C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s + 1‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 := by
    have h2 := norm_add_le s 1
    rw [norm_one] at h2
    calc ‖s + 1‖ ^ 2 ≤ (‖s‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ 2 * ‖s‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖s‖ - 1)]
  calc ‖g (s + 1)‖ ≤ C * Real.exp (C * ‖s + 1‖ ^ 2) := hC _
    _ ≤ C * Real.exp (C * (2 * ‖s‖ ^ 2 + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp (2 * C)) * Real.exp ((2 * C) * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp (2 * C) + 2 * C) * Real.exp ((C * Real.exp (2 * C) + 2 * C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma zeta_lseries_prop_of_exp_norm_lem (g : ℂ → ℂ) (C : ℝ)
    (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) : PolynomialRingsNs712 g := by
  have c0 : 0 ≤ C := by
    have h0 := h 0
    rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have e0 : 0 ≤ C * Real.exp C := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp C + C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + ‖s‖ ^ 2 := by
    rcases le_total ‖s‖ 1 with hs | hs
    · have := Real.rpow_le_one (norm_nonneg s) hs (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rw [Real.rpow_two] at this
      linarith
  calc ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := h s
    _ ≤ C * Real.exp (C * (1 + ‖s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp C) * Real.exp (C * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp C + C) * Real.exp ((C * Real.exp C + C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

theorem norm_le_of_diff_lem_14 (c : ZetaLSeriesNs6 K) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lseriesCoeffDef s) ∧
    ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B := by
  obtain ⟨ξ, h_diff_hyp_14, hξ, -, h_ne_zero_hyp_1368, ⟨C₁, hgr⟩, ⟨C₂, N, h_step_hyp_45128⟩⟩ := diff_exp_norm_exists_lem c
  set r := nrRealPlaces K - c.inf_place_fld.card with hr
  set a := c.inf_place_fld.card with ha
  set q := nrComplexPlaces K with hq
  have hinv : ∀ s : ℂ, (c.cardDef_4 s)⁻¹ =
      (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q := by
    intro s
    rw [ZetaLSeriesNs6.cardDef_4, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
  have h_step_hyp_33862 : Differentiable ℂ fun s : ℂ => (Gammaℝ s)⁻¹ := differentiable_Gammaℝ_inv
  have h_diff_hyp_34 : Differentiable ℂ fun s : ℂ => (Gammaℝ (s + 1))⁻¹ :=
    h_step_hyp_33862.comp (differentiable_id.add_const 1)
  have h_step_hyp_50554 : ∀ s : ℂ, (Gammaℂ s)⁻¹ = (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹ := by
    intro s
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  have h_eq_hyp_7304 : Differentiable ℂ fun s : ℂ => (Gammaℂ s)⁻¹ := by
    simp only [h_step_hyp_50554]
    exact h_step_hyp_33862.mul h_diff_hyp_34
  have h_diff_hyp_10 : Differentiable ℂ fun s : ℂ => (c.cardDef_4 s)⁻¹ := by
    simp only [hinv]
    exact ((h_step_hyp_33862.pow r).mul (h_diff_hyp_34.pow a)).mul (h_eq_hyp_7304.pow q)
  have hgne : ∀ s : ℂ, 0 < s.re → c.cardDef_4 s ≠ 0 := by
    intro s hs
    have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
    have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have h3 : Gammaℂ s ≠ 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one]; exact mul_ne_zero h1 h2
    rw [ZetaLSeriesNs6.cardDef_4]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
  set G : ℂ → ℂ := fun s => ξ s * (c.cardDef_4 s)⁻¹ with hG
  have h_eq_hyp_7670 : Differentiable ℂ G := h_diff_hyp_14.mul h_diff_hyp_10
  have h_ne_zero_hyp_1506 : G 0 = 0 := by
    have h_step_hyp_14068 : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
    have val_fld_5594 : Gammaℂ 0 = 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one, h_step_hyp_14068, zero_mul]
    by_cases hrq : r = 0 ∧ q = 0
    · have hrank := card_add_two_mul_card_eq_rank (K := K)
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hle : nrRealPlaces K ≤ a := Nat.sub_eq_zero_iff_le.mp hrq.1
      have coeff_ne_zero_of_val_lem : c.inf_place_fld.Nonempty := by
        rw [← Finset.card_pos]
        rw [← hq, hrq.2] at hrank
        omega
      simp only [hG, h_ne_zero_hyp_1368 coeff_ne_zero_of_val_lem, zero_mul]
    · have hz : c.cardDef_4 0 = 0 := by
        rw [ZetaLSeriesNs6.cardDef_4, h_step_hyp_14068, val_fld_5594]
        rcases not_and_or.mp hrq with h | h
        · rw [← hr, zero_pow h, zero_mul, zero_mul]
        · rw [← hq, zero_pow h, mul_zero]
      simp only [hG, hz, inv_zero, mul_zero]
  obtain ⟨f, hfd, hf⟩ := witt_subspace_eq_of_diff_lem_2 h_eq_hyp_7670 h_ne_zero_hyp_1506
  have hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lseriesCoeffDef s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      linarith
    have hgs := hgne s (by linarith)
    have h1 := hf s
    simp only [hG, hξ s hs] at h1
    apply mul_left_cancel₀ hs0
    rw [h1]
    field_simp
  have h_le_hyp_8570 : PolynomialRingsNs712 G := by
    have h_supp_mem_hyp_46 : PolynomialRingsNs712 ξ := zeta_lseries_prop_of_exp_norm_lem ξ C₁ hgr
    have hR : PolynomialRingsNs712 fun s : ℂ => (Gammaℝ s)⁻¹ := exp_norm_le_lem_28
    have h_compact_hyp_6 : PolynomialRingsNs712 fun s : ℂ => (Gammaℂ s)⁻¹ := exp_norm_le_lem_82
    have hP : PolynomialRingsNs712 fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q :=
      matrix_linear_mem_of_mvpoly_poly_lem_34 (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a) (fun s : ℂ => (Gammaℂ s)⁻¹ ^ q)
        (matrix_linear_mem_of_mvpoly_poly_lem_34 (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r) (fun s : ℂ => (Gammaℝ (s + 1))⁻¹ ^ a)
          (matrix_linear_mem_of_mvpoly_poly_lem_226 _ hR r) (matrix_linear_mem_of_mvpoly_poly_lem_226 (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) (zeta_lseries_eq_lem_72 _ hR) a))
        (matrix_linear_mem_of_mvpoly_poly_lem_226 _ h_compact_hyp_6 q)
    have hP' : PolynomialRingsNs712 fun s : ℂ => (c.cardDef_4 s)⁻¹ := by simpa only [hinv] using hP
    exact matrix_linear_mem_of_mvpoly_poly_lem_34 ξ _ h_supp_mem_hyp_46 hP'
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := h_le_hyp_8570
  have cG := zeta_lseries_le_of_exp_norm_lem G IsLogSumLePred8 h_step_hyp_55322
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hfd.continuous.continuousOn
  set C₀ := max IsLogSumLePred8 M with hC₀
  have h_step_hyp_34158 : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) := by
    intro s _ _
    have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
    have c0 : 0 ≤ C₀ := le_trans cG (le_max_left _ _)
    rcases le_total ‖s‖ 1 with hs | hs
    · have h1 : ‖f s‖ ≤ M := hM s (by simpa using hs)
      calc ‖f s‖ ≤ M := h1
        _ ≤ C₀ := le_max_right _ _
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            le_mul_of_one_le_right c0 (Real.one_le_exp (mul_nonneg c0 hx))
    · have h1 : ‖s‖ * ‖f s‖ = ‖G s‖ := by rw [← norm_mul, hf s]
      calc ‖f s‖ ≤ ‖s‖ * ‖f s‖ := le_mul_of_one_le_left (norm_nonneg _) hs
        _ = ‖G s‖ := h1
        _ ≤ IsLogSumLePred8 * Real.exp (IsLogSumLePred8 * ‖s‖ ^ 2) := h_step_hyp_55322 s
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            mul_le_mul (le_max_left _ _)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
              (Real.exp_pos _).le c0
  obtain ⟨C₃, h_lt_hyp_1176⟩ := norm_le_lem_584 c
  set C₂' := max C₂ 0 with h_eq_hyp_5486
  set C₃' := max C₃ 0 with h_step_hyp_34586
  have c2 : 0 ≤ C₂' := le_max_right _ _
  have matrix_linear_eq_lem_12938 : 0 ≤ C₃' := le_max_right _ _
  set C := 2 * C₂' + C₃' with hC
  have deriv_coeff_nat_deg_le_lem_6 : ∀ s : ℂ, (1 + ‖s‖) ^ N ≤ (1 + ‖s‖) ^ (N + 1) := fun s =>
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) (Nat.le_succ N)
  have h_prod_le_hyp_2 : ∀ s : ℂ, 0 ≤ (1 + ‖s‖) ^ (N + 1) := fun s => by positivity
  have ha' : ∀ s : ℂ, s.re = -1 / 2 → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have det_eq_lem_132 : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs] at this
      norm_num at this
      linarith
    have h1 : ‖s‖ * ‖f s‖ = ‖ξ s‖ * ‖c.cardDef_4 s‖⁻¹ := by
      rw [← norm_mul, hf s, hG, norm_mul, norm_inv]
    have hxi : ‖ξ s‖ ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖ := by
      calc ‖ξ s‖ ≤ C₂ * (1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖ := h_step_hyp_45128 s hs
        _ = C₂ * ((1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖) := by ring
        _ ≤ C₂' * ((1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C₂' * (1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖ := by ring
    have matrix_linear_le_lem_796 : ‖c.cardDef_4 s‖ * ‖c.cardDef_4 s‖⁻¹ ≤ 1 := by
      rcases eq_or_ne ‖c.cardDef_4 s‖ 0 with h | h
      · rw [h, zero_mul]; exact zero_le_one
      · rw [mul_inv_cancel₀ h]
    have hQ : 0 ≤ C₂' * (1 + ‖s‖) ^ N := by positivity
    have h2 : ‖s‖ * ‖f s‖ ≤ C₂' * (1 + ‖s‖) ^ N := by
      rw [h1]
      calc ‖ξ s‖ * ‖c.cardDef_4 s‖⁻¹
          ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖ * ‖c.cardDef_4 s‖⁻¹ :=
            mul_le_mul_of_nonneg_right hxi (inv_nonneg.mpr (norm_nonneg _))
        _ = C₂' * (1 + ‖s‖) ^ N * (‖c.cardDef_4 s‖ * ‖c.cardDef_4 s‖⁻¹) := by ring
        _ ≤ C₂' * (1 + ‖s‖) ^ N * 1 := mul_le_mul_of_nonneg_left matrix_linear_le_lem_796 hQ
        _ = C₂' * (1 + ‖s‖) ^ N := mul_one _
    have h3 : ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := by nlinarith [norm_nonneg (f s)]
    calc ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := h3
      _ ≤ 2 * (C₂' * (1 + ‖s‖) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 s) c2) (by norm_num)
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [h_prod_le_hyp_2 s, mul_nonneg matrix_linear_eq_lem_12938 (h_prod_le_hyp_2 s)]
  have hb' : ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have hL : ‖c.lseriesCoeffDef s‖ ≤ C₃' := (h_lt_hyp_1176 s hs).trans (le_max_left _ _)
    have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    have ideal_mem_lem_130 : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ (N + 1) :=
      le_self_pow₀ (by linarith [norm_nonneg s]) (Nat.succ_ne_zero N)
    rw [hfeq s (by linarith), norm_mul]
    calc ‖s - 1‖ * ‖c.lseriesCoeffDef s‖ ≤ (1 + ‖s‖) * C₃' :=
          mul_le_mul hs1 hL (norm_nonneg _) (by linarith [norm_nonneg s])
      _ ≤ (1 + ‖s‖) ^ (N + 1) * C₃' := mul_le_mul_of_nonneg_right ideal_mem_lem_130 matrix_linear_eq_lem_12938
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [h_prod_le_hyp_2 s, mul_nonneg c2 (h_prod_le_hyp_2 s)]
  obtain ⟨C', hC'⟩ := norm_le_of_diff_exp_lem hfd (by norm_num : (-1 / 2 : ℝ) < 2) h_step_hyp_34158 ha' hb'
  refine ⟨f, hfd, hfeq, C', ((N + 1 : ℕ) : ℝ), fun s hs => ?_⟩
  rw [Real.rpow_natCast]
  exact hC' s hs

end ZetaLSeriesNs44

end Deduction
