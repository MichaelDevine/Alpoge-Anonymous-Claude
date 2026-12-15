module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.CoreArithmetic.CoreArithmeticNs730LogLe1246

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Real CoreArithmeticNs1374 CoreArithmeticNs730

def CoreArithmeticNs2830 (ε θ : ℝ) : Prop :=
  ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
    2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logDef_64 P + w) + δ

theorem CoreArithmeticNs2830.mono {ε θ θ' : ℝ} (h : CoreArithmeticNs2830 ε θ) (h_step_hyp_27092 : θ' ≤ θ) : CoreArithmeticNs2830 ε θ' := by
  intro P w δ hP hP1 hw h_step_hyp_10294 hδ
  obtain ⟨t, q, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774, hb⟩ := h P w δ hP hP1 hw (h_step_hyp_10294.trans h_step_hyp_27092) hδ
  refine ⟨t, q, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774, le_trans ?_ hb⟩
  have h1 : 0 ≤ -Real.log t := by have := Real.log_nonpos matrix_linear_exists_lem_1318.le core_arithmetic_eq_lem_1284.le; linarith
  have h2 : 0 ≤ -Real.log (1 - q) := by have := Real.log_nonpos (by linarith) (by linarith : 1 - q ≤ 1); linarith
  have h3 : 2 * θ' * P * -Real.log t ≤ 2 * θ * P * -Real.log t := by gcongr
  have h4 : (2 * θ' * P + w) * -Real.log (1 - q) ≤ (2 * θ * P + w) * -Real.log (1 - q) := by gcongr
  linarith

private lemma log_exp_le_lem_2 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have core_arithmetic_eq_lem_15176 : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith

private lemma log_sqrt_le_lem_60 {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxy : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hxy]
    rw [Real.log_pow]; push_cast; ring
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  have h2 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [hl]
  nlinarith

private lemma log_le_lem_972 {om s P : ℝ} (tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (h_le_hyp_11574 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * logDef_64 P + δ := by
  have h_log_le_hyp_12 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_64 P = P + P * -Real.log P := by unfold logDef_64; ring
  have h_eq_zero_hyp_102 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_ne_zero_hyp_1010 : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := log_exp_le_lem_2 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := log_exp_le_lem_2 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := log_sqrt_le_lem_60 (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have core_arithmetic_eq_lem_23628 : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_eq_zero_hyp_102
    have h_dvd_hyp_98 : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right h_dvd_hyp_98 hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith

private lemma log_le_lem_1138 {om s P : ℝ} (tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (h_le_hyp_11574 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (det_eq_lem_132 : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logDef_64 P + 2 * om * w := by
  have h_log_le_hyp_12 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_64 P = P + P * -Real.log P := by unfold logDef_64; ring
  have h_eq_zero_hyp_102 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_ne_zero_hyp_1010 : s ≤ 1 := by linarith
  refine ⟨om, tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2, by linarith, ?_⟩
  have h1 := log_exp_le_lem_2 tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (det_eq_lem_132.trans' h3.le) tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2.le
          rwa [← mul_assoc, mul_one_div_cancel tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have core_arithmetic_eq_lem_23628 : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have matrix_linear_eq_lem_9940 : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have matrix_linear_eq_lem_662 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have h_eq_hyp_32 : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, matrix_linear_eq_lem_662]
  linarith

private lemma log_le_lem_352 {om s P : ℝ} (tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (h_le_hyp_11574 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (h_step_hyp_10294 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logDef_64 P + 2 * om * w := by
  have h_log_le_hyp_12 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_64 P = P + P * -Real.log P := by unfold logDef_64; ring
  have h_eq_zero_hyp_102 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_ne_zero_hyp_1010 : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have h_ne_zero_hyp_416 : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have h_step_hyp_62314 : ξ ≤ 3 * s := by rw [hξ]; linarith
  have h_eq_hyp_4992 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div h_ne_zero_hyp_416.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have sqrtNormIntegralDef := log_sqrt_le_lem_60 h_ne_zero_hyp_416
  have core_arithmetic_le_lem_1308 : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have h_log_hyp_282 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log h_ne_zero_hyp_416 (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have linear_recurrence_eq_lem_486 : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) h_log_hyp_282 (by positivity)
  have linear_recurrence_eq_lem_500 : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left sqrtNormIntegralDef hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have linear_recurrence_eq_lem_320 : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have linear_recurrence_eq_lem_844 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_844 hP
  have core_arithmetic_le_of_matrix_zmod_lem : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have core_arithmetic_eq_lem_21820 : 0 ≤ om * w := by positivity
  have core_arithmetic_eq_lem_17608 : 0 ≤ om * (P * -Real.log P) := by positivity
  have core_arithmetic_eq_lem_2572 : 0 ≤ P * om := by positivity
  have matrix_linear_eq_lem_8308 : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, matrix_linear_eq_lem_8308]
  linarith

theorem log_exp_le_lem_82 (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    0 < (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 ∧
      (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 ≤ 1 / 4 ∧
      CoreArithmeticNs2830 ε ((min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2) := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  rw [← hom]
  have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have det_eq_lem_132 : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have h_le_hyp_11574 : s ≤ om / 16384 := by nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw h_step_hyp_10294 hδ
  have h_log_le_hyp_12 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_64 P = P + P * -Real.log P := by unfold logDef_64; ring
  have h_eq_zero_hyp_102 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, val_prod_le_lem_4⟩ := log_le_lem_972 tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 hom1 hs0 hs1 h_le_hyp_11574 hP hP1 hδ
  obtain ⟨q, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logDef_64 P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact log_le_lem_1138 tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 hom1 hs0 hs1 h_le_hyp_11574 hP hP1 hw det_eq_lem_132 hPs
    · exact log_le_lem_352 tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 hom1 hs0 hs1 h_le_hyp_11574 hP hP1 hw h_step_hyp_10294 hPs
  refine ⟨t, q, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774, ?_⟩
  have h_ne_zero_hyp_34 : 0 ≤ logDef_64 P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have h_eq_hyp_32 : 0 ≤ om * logDef_64 P := by positivity
  have h_step_hyp_48100 : 0 ≤ om * w := by positivity
  linarith


theorem log_exp_le_lem_110 (s : ℕ) (ε : ℝ) (prop_fld_734 : ε ≤ 1) (h_lt_hyp_750 : 1 ≤ ε * s) :
    1 / 2 ^ (5000 * s ^ 2) ≤ (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have h_le_hyp_15174 : 1 ≤ s := by exact_mod_cast hs1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2500 * s ^ 2 := ⟨_, rfl⟩
  have hN' : (N : ℝ) = 2500 * (s : ℝ) ^ 2 := by rw [hN]; push_cast; ring
  have hsq : (1 : ℝ) / 2 ^ (5000 * s ^ 2) = (1 / 2 ^ N) ^ 2 := by
    rw [hN, div_pow, one_pow, ← pow_mul]; ring_nf
  rw [hsq]
  apply pow_le_pow_left₀ (by positivity)
  apply le_min
  · have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : (1 : ℝ) / (2 ^ 22 * (s : ℝ) ^ 2) ≤ (ε / 256) ^ 2 / 64 := by
      have e : (1 : ℝ) / (2 ^ 22 * (s : ℝ) ^ 2) = (1 / (s : ℝ) / 256) ^ 2 / 64 := by
        field_simp; norm_num
      rw [e]
      gcongr
    have h2n : 2 ^ 22 * s ^ 2 ≤ 2 ^ N := by
      have det_eq_lem_132 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ h_le_hyp_15174
      have hle : 22 + s ^ 2 ≤ N := by rw [hN]; linarith
      calc 2 ^ 22 * s ^ 2 ≤ 2 ^ 22 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (22 + s ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : (2 : ℝ) ^ 22 * (s : ℝ) ^ 2 ≤ 2 ^ N := by exact_mod_cast h2n
    calc (1 : ℝ) / 2 ^ N ≤ 1 / (2 ^ 22 * (s : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) h2
      _ ≤ _ := h1
  · have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : 0 < ε / 256 := by positivity
    have hL : Real.log (ε / 256) ≤    0 := Real.log_nonpos tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2.le (by linarith)
    have hinv : 1 / (ε / 256) ≤ 256   * s := by
      rw [div_le_iff₀ tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2]; nlinarith
    have mvpoly_poly_tot_deg_le_lem_206 : Real.log (ε / 256) + Real.log (256 * s) = Real.log (ε * s) := by
      rw [← Real.log_mul tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2.ne' (by positivity)]; congr 1; ring
    have hpos : 0 ≤ Real.log (ε * s)  := Real.log_nonneg h_lt_hyp_750
    have h_le_hyp_2078 : 256 * s ≤ 2 ^ (9 * s) := by
      calc 256 * s ≤ 2 ^ 8 * 2 ^ s    := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (8 + s) := (pow_add   _ _ _).symm
        _ ≤ 2 ^ (9 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h_eq_hyp_32 : (256 : ℝ) * s ≤ 2 ^ (9 * s) := by exact_mod_cast h_le_hyp_2078
    have diff_on_diff_exists_lem_8 : Real.log (256 * s) ≤ 9 * s * Real.log 2 := by
      calc Real.log (256 * s) ≤ Real.log (2 ^ (9 * s)) := Real.log_le_log (by positivity) h_eq_hyp_32
        _ = 9 * s * Real.log 2 := by  rw [Real.log_pow]; push_cast; ring
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hA : 256 * (s : ℝ) * Real.log (ε / 256) ≤ (1 / (ε / 256)) * Real.log (ε / 256) :=
      mul_le_mul_of_nonpos_right hinv hL
    have hB : 256 * (s : ℝ) * (-(9    * s * Real.log 2)) ≤ 256 * (s : ℝ) * Real.log (ε / 256) :=
      mul_le_mul_of_nonneg_left (by   linarith) (by positivity)
    have hC : 0 ≤ (s : ℝ) ^ 2 * Real.log 2 := by positivity
    have matrix_linear_eq_lem_5150 : (1 : ℝ) / 2 ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [matrix_linear_eq_lem_5150, Real.exp_le_exp, hN']
    nlinarith

end Corollaries.SumProduct.ExplicitConstantsForm
