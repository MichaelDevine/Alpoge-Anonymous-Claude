module
public import Proofs.Finset.LogFinsetSum3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.ExpLogNs8
open Real LogFinsetNs3

theorem log_le_lem_671 {c b q : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hq : 0 < q) (aux_sym_1386 : q < 1) :
    negMulLog c + negMulLog b - negMulLog (c + b) ≤ c * -Real.log q + b * -Real.log (1 - q) := by
  have hlq : Real.log q < 0 := Real.log_neg hq aux_sym_1386
  have h_step_12648 : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [negMulLog_zero, zero_add, sub_self, zero_mul]
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [negMulLog_zero, add_zero, sub_self, zero_mul]
    nlinarith
  have hcb : 0 < c + b := by linarith
  have hq' : 0 < 1 - q := by linarith
  have h1 : Real.log (q * (c + b) / c) ≤ q * (c + b) / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((1 - q) * (c + b) / b) ≤ (1 - q) * (c + b) / b - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hc'.ne', Real.log_mul hq.ne' hcb.ne'] at h1
  rw [Real.log_div (by positivity) hb'.ne', Real.log_mul hq'.ne' hcb.ne'] at h2
  have e1 : c * (q * (c + b) / c - 1) = q * (c + b) - c := by field_simp
  have e2 : b * ((1 - q) * (c + b) / b - 1) = (1 - q) * (c + b) - b := by field_simp
  have m1 := mul_le_mul_of_nonneg_left h1 hc
  have aux_sym_1112 := mul_le_mul_of_nonneg_left h2 hb
  simp only [negMulLog]
  nlinarith [m1, aux_sym_1112, e1, e2]

private lemma log_le_lem_12 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have aux_sym_6589 : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith

private lemma log_sqrt_le_lem_83 {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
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

private lemma log_le_lem_515 {om s P : ℝ} (aux_sym_5019 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (h_step_41632 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * logDef_113 P + δ := by
  have h_step_660 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_113 P = P + P * -Real.log P := by unfold logDef_113; ring
  have h_step_34380 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_step_28023 : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := log_le_lem_12 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := log_le_lem_12 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := log_sqrt_le_lem_83 (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have aux_sym_10106 : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_step_34380
    have h_step_21241 : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right h_step_21241 hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith

private lemma log_le_lem_615 {om s P : ℝ} (aux_sym_5019 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (h_step_41632 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (aux_sym_4074 : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logDef_113 P + 2 * om * w := by
  have h_step_660 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_113 P = P + P * -Real.log P := by unfold logDef_113; ring
  have h_step_34380 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_step_28023 : s ≤ 1 := by linarith
  refine ⟨om, aux_sym_5019, by linarith, ?_⟩
  have h1 := log_le_lem_12 aux_sym_5019.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (aux_sym_4074.trans' h3.le) aux_sym_5019.le
          rwa [← mul_assoc, mul_one_div_cancel aux_sym_5019.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have aux_sym_10106 : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have h_step_21241 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have aux_sym_7858 : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have aux_sym_755 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have h_step_256 : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, aux_sym_755]
  linarith

private lemma log_le_lem_180 {om s P : ℝ} (aux_sym_5019 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (h_step_41632 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (h_step_9057 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logDef_113 P + 2 * om * w := by
  have h_step_660 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_113 P = P + P * -Real.log P := by unfold logDef_113; ring
  have h_step_34380 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_step_28023 : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have h_step_12211 : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have h_step_55180 : ξ ≤ 3 * s := by rw [hξ]; linarith
  have h_step_28908 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div h_step_12211.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have aux_sym_1247 := log_sqrt_le_lem_83 h_step_12211
  have aux_sym_2187 : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have h_step_28299 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log h_step_12211 (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have aux_sym_5336 : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) h_step_28299 (by positivity)
  have aux_sym_5555 : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left aux_sym_1247 hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have aux_sym_3657 : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have aux_sym_9236 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have aux_sym_4183 := mul_le_mul_of_nonneg_left aux_sym_9236 hP
  have aux_sym_7150 : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have aux_sym_9378 : 0 ≤ om * w := by positivity
  have aux_sym_7587 : 0 ≤ om * (P * -Real.log P) := by positivity
  have aux_sym_1301 : 0 ≤ P * om := by positivity
  have aux_sym_6595 : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, aux_sym_6595]
  linarith

theorem aux_lem_14364 (ε : ℝ) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧
    ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
        3 * ε / 256 * (logDef_113 P + w) + δ := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  have aux_sym_5019 : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have aux_sym_4074 : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have h_step_41632 : s ≤ om / 16384 := by nlinarith
  refine ⟨s ^ 2, by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw h_step_9057 hδ
  have h_step_660 : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logDef_113 P = P + P * -Real.log P := by unfold logDef_113; ring
  have h_step_34380 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, aux_sym_9449, aux_sym_799, aux_sym_8993⟩ := log_le_lem_515 aux_sym_5019 hom1 hs0 hs1 h_step_41632 hP hP1 hδ
  obtain ⟨q, aux_sym_2439, aux_sym_1386, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logDef_113 P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact log_le_lem_615 aux_sym_5019 hom1 hs0 hs1 h_step_41632 hP hP1 hw aux_sym_4074 hPs
    · exact log_le_lem_180 aux_sym_5019 hom1 hs0 hs1 h_step_41632 hP hP1 hw h_step_9057 hPs
  refine ⟨t, q, aux_sym_9449, aux_sym_799, aux_sym_2439, aux_sym_1386, ?_⟩
  have h_step_1004 : 0 ≤ logDef_113 P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have h_step_256 : 0 ≤ om * logDef_113 P := by positivity
  have h_step_42554 : 0 ≤ om * w := by positivity
  linarith

end AuxNs3019.AuxNs6261.ExpLogNs8
