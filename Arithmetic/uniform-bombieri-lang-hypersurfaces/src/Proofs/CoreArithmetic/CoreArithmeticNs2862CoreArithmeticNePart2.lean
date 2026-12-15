module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open Real

namespace CoreArithmeticNs1550

private lemma core_arithmetic_ne_zero_lem_472 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma exp_norm_le_lem_128 (l : ℝ) (T : ℕ) : Odd (abelianHeightsDef_318 l T) := by
  unfold abelianHeightsDef_318
  exact odd_two_mul_add_one _

private lemma exp_norm_le_lem_94 (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * expDef_12 p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (core_arithmetic_ne_zero_lem_472 Λ)
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have h_step_hyp_25766 : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold expDef_12
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact h_step_hyp_25766
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end CoreArithmeticNs1550

open CoreArithmeticNs1550 in
theorem norm_lt_lem_28 : CoreArithmeticNs1550 := by
  intro h_step_hyp_16272 h_step_hyp_44158 h_eq_hyp_9768 h_step_hyp_36676 h_step_hyp_52294 p _ Λ N T l S S' G G' c hp3 hodd hl h_step_hyp_26672 hω matrix_linear_eq_lem_8968 hT h_prime_mem_hyp_6 hN hG hG' hc hcb h_eq_hyp_5920 a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (core_arithmetic_ne_zero_lem_472 Λ)
  obtain ⟨hrn, h_sum_eq_hyp_28, h_step_hyp_39224⟩ := h_step_hyp_52294 p N T l ‖Λ.ω₁‖ hp3 hl hw hω matrix_linear_eq_lem_8968 hT h_prime_mem_hyp_6 hN
  have val_fld_1682 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ val_fld_1682
  have val_fld_5822 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ val_fld_1682) hT
    exact_mod_cast this
  have h_step_hyp_36446 : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h_step_hyp_51420 : Real.exp (-l ^ 2) ≤ 1 / 4 := h_sum_eq_hyp_28.trans h_step_hyp_36446
  have norm_le_lem_480 : Real.exp (-l ^ 2) ≤ 1 / 2 := h_step_hyp_51420.trans (by norm_num)
  have hn₁ : 1 ≤ abelianHeightsDef_318 l T := by unfold abelianHeightsDef_318; omega
  have hbounds := h_step_hyp_44158 p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, h_le_hyp_15198⟩ := hbounds
  have schemes_curves_eq_lem_3492 := h_step_hyp_16272 (mvpolyPolySumDef_24 G G' c) (l ^ 7) (polynomialRingsDef_716 p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (abelianHeightsDef_318 l T) (2 * T)
    (exp_norm_le_lem_128 l T) hY (by omega) (Real.exp_pos _) norm_le_lem_480 hA1 hA2
    (fun t s ht hs => ⟨(h_le_hyp_15198 t s ht hs).1, by
      refine (h_le_hyp_15198 t s ht hs).2.trans ?_
      unfold polynomialRingsDef_716; linarith⟩)
    (fun i hi j hj => by simpa using h_eq_hyp_5920 i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < expDef_12 p T l := by unfold expDef_12; positivity
  have h_eq_hyp_5496 := h_step_hyp_36676 p Λ c S S' (mvpolyPolySumDef_24 G G' c) a k (abelianHeightsDef_318 l T) (Real.exp (-l ^ 2))
    (expDef_12 p T l) (expDef_60 p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd h_step_hyp_26672 hn₁ hR hσ hrn h_step_hyp_51420 (exp_norm_le_lem_94 Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans h_sum_eq_hyp_28), hG'.2.1 t (ht.trans h_sum_eq_hyp_28)⟩)
    (fun t s ht hs => by simpa [expDef_60] using schemes_curves_eq_lem_3492 t s ht hs)
    (fun t s ht primeSpectrumIdealPrimeDef => h_eq_hyp_9768 p Λ l (l ^ 7) S S' G G' c t s hodd h_step_hyp_26672 (by positivity) hG hG' ht primeSpectrumIdealPrimeDef)
  exact h_eq_hyp_5496.trans_lt (h_step_hyp_39224 k hk)

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
