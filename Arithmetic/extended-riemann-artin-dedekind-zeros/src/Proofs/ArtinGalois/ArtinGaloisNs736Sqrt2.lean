module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs36ExpLe562

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs736
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_prop_lem_2 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 X →
      PolynomialRingsNs1660 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.matrix_linear_exists_lem_470 a q X) := by
  refine ⟨44, fun E hE m q _ a X hF hX => ?_⟩
  obtain ⟨hcR, h_step_hyp_40680, -⟩ := hE
  obtain ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824, h_step_hyp_14174⟩ := hF
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := le_trans zero_le_one val_fld_588
  have hZT : E.Z ^ 12 ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (by norm_num)).trans h_step_hyp_40680
  have h_eq_hyp_1204 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824⟩
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.core_arithmetic_le_lem_6742
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hsq : Real.sqrt E.Z ≤ E.Z :=
    (Real.sqrt_le_sqrt (by nlinarith : E.Z ≤ E.Z ^ 2)).trans_eq (Real.sqrt_sq h_diff_hyp)
  have h_le_hyp_14548 : E.Z ^ 3 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hs : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_diff_hyp 3) hs (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZT
  have hm : (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_eq_hyp_8532 : 0 ≤ (Fintype.card E.w.D : ℝ) * m := by positivity
    calc (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ (Fintype.card E.w.D : ℝ) * m * E.Z :=
          mul_le_mul_of_nonneg_left (E.log_sqrt_le_fld.trans hsq) h_eq_hyp_8532
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hD h_mem_hyp_2948 (by positivity) h_diff_hyp) le_rfl h_diff_hyp (mul_nonneg h_diff_hyp h_diff_hyp)
      _ = E.Z ^ 3 := by ring
      _ ≤ E.sc.T ^ (1 / 4 : ℝ) := h_le_hyp_14548
  obtain ⟨z', hz', hd⟩ := ArtinGaloisNs36.exp_prop_of_log_card_lem E.ℛ (le_trans (by norm_num) hcR) h_eq_hyp_1204 h_step_hyp_14174 hX hm (le_trans (by norm_num) hcR)
  refine ⟨z', hz', hd.trans ?_⟩
  have he : E.sc.e ≤ (E.sc.T ^ 6)⁻¹ :=
    E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_exp_le_hyp_48 : E.sc.e * E.sc.T ^ 6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_pos val_fld_2864 6).le
    rwa [inv_mul_cancel₀ (pow_ne_zero _ val_fld_2864.ne')] at h
  have h1 : E.sc.e * E.sc.T ^ 5 * 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.sc.T by linarith [E.sc.artin_galois_le_lem_1846])
      (mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (pow_pos val_fld_2864 5).le)
    calc E.sc.e * E.sc.T ^ 5 * 2 ≤ E.sc.e * E.sc.T ^ 5 * E.sc.T := h
      _ = E.sc.e * E.sc.T ^ 6 := by ring
      _ ≤ 1 := h_exp_le_hyp_48
  set u : ℝ := E.sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg val_fld_2864.le _
  have h_lt_hyp_562 : u ^ 4 = E.sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_11240 : E.Z ^ 11 ≤ u := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_diff_hyp 11) hu0 (by norm_num : (4 : ℕ) ≠ 0), h_lt_hyp_562, ← pow_mul]
    exact h_step_hyp_40680
  have hfac : (2 : ℝ) * (Nat.factorial 21 : ℝ) ≤ u :=
    le_trans (by norm_num [Nat.factorial]) ((pow_le_pow_left₀ (by norm_num) E.prop_fld_1142 11).trans h_le_hyp_11240)
  have h2 : 2 * u ^ 20 ≤ Real.exp u := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp u hu0 21)
    rw [le_div_iff₀ (by positivity)]
    calc 2 * u ^ 20 * (Nat.factorial 21 : ℝ) = (2 * (Nat.factorial 21 : ℝ)) * u ^ 20 := by ring
      _ ≤ u * u ^ 20 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = u ^ 21 := by ring
  have hx : Real.exp (-u) * E.sc.T ^ 5 * 2 ≤ 1 := by
    have val_fld_5458 : E.sc.T ^ 5 = u ^ 20 := by rw [← h_lt_hyp_562]; ring
    rw [val_fld_5458, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
    linarith
  rw [← one_div, le_div_iff₀ (pow_pos val_fld_2864 3)]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs736

end
