module

public import Proofs.ConvexMeasure.ConvexMeasureNs80ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs80LogCardLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

theorem convex_measure_prop_lem_1018 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (h_step_hyp_31472 : U' ≤ U)
    (hS : ConvexMeasureNs848 w sc h η m k₀ k₁ lo U zc) : ConvexMeasureNs848 w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans h_step_hyp_31472), fun q _ a b => h2 q a (b.trans h_step_hyp_31472)⟩

theorem log_card_le_lem_64 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {D R o ε S S₁ h_step_hyp_30626 : ℝ} (e j h₀ : ℕ),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_hyp_30626) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : AbelianHeightsNs16 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (IsCoreArithmeticLePred38 h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_hyp_30626))
          (2 ^ h₀ * (o + 70 * h_step_hyp_30626))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (IsCoreArithmeticLePred38 h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + ConvexMeasureNs1482.convexMeasureDef_656 sc) := by
  obtain ⟨c₁, hI⟩ := log_card_le_lem_200
  obtain ⟨c₂, h_step_hyp_33862⟩ := log_card_le_lem_212
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ h_step_hyp_30626 e j h₀ hT he hS hP hh hη hk deriv_card_coeff_prop_lem h_norm_hyp_18 matrix_linear_eq_lem_13028 h_card_hyp_30 h_eq_hyp_1778
    h_mem_hyp_1054 hsq h_norm_le_hyp_38 hR hD hU hUT hlo h_log_height_finrank_le_hyp hcard h_step_hyp_32286 h_le_hyp_15456 hj1 hj2 h_step_hyp_59622 s
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ val_fld_5822 hc'))
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_1130 : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_height_hyp_12
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have matrix_linear_eq_zero_lem_508 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have h_le_hyp_3136 : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 h_log_height_hyp_12]
  have h_exp_hyp_66 : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_508 h_log_height_hyp_12]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_log_hyp_70 : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_step_hyp_14030 : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [h_log_hyp_70]; exact mul_le_mul_of_nonneg_right h_step_hyp_14030 h_log_eq_hyp_6
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (deriv_coeff_nat_deg_le_lem_6 c₁ (le_max_left _ _)) hS hP deriv_card_coeff_prop_lem h_norm_hyp_18 matrix_linear_eq_lem_13028 h_card_hyp_30 h_eq_hyp_1778 h_mem_hyp_1054 hsq h_norm_le_hyp_38 hR hD
    (by linarith) h_le_hyp_3136 h_log_height_finrank_le_hyp hcard h_step_hyp_32286 h_le_hyp_15456 hj1 hj2 h_step_hyp_59622 s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have h_sum_hyp_116 : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have h_step_hyp_36166 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at h_card_hyp_30 ⊢; exact (mul_le_mul_of_nonneg_right h_sum_hyp_116 hcz).trans h_card_hyp_30
  have h_mem_hyp_1532 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at h_mem_hyp_1054 ⊢; exact (mul_le_mul_of_nonneg_right h_sum_hyp_116 hcz).trans h_mem_hyp_1054
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_eq_hyp_1778.prop_fld_2148
  have hδr : h_step_hyp_30626 ≤ 1 := h_eq_hyp_1778.prop_fld_2226
  have h_log_le_hyp_1036 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_le_hyp_7788 : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) h_log_le_hyp_1036
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_hyp_30626) ≤ S₁ / 2 := by
    linarith
  have h_eq_hyp_6942 : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [h_eq_hyp_1778.prop_fld_1016]
    linarith
  have hSup := convex_measure_prop_lem_1018 (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := h_step_hyp_33862 (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (deriv_coeff_nat_deg_le_lem_6 c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => deriv_card_coeff_prop_lem) (fun _ => hlq.trans h_norm_hyp_18) matrix_linear_eq_lem_13028 h_step_hyp_36166 h_eq_hyp_1778 hRh h_mem_hyp_1532
    h_eq_hyp_6942 (fun _ => by nlinarith) h_exp_hyp_66 h_log_height_finrank_le_hyp hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + ConvexMeasureNs1482.convexMeasureDef_656 sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + ConvexMeasureNs1482.convexMeasureDef_656 sc := by
    ring
  rw [e1, e2] at key
  exact key

end ArtinDedekindLSeries.CutOutInWeight
