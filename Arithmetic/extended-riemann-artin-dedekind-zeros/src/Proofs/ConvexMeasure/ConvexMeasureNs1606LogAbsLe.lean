module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1522LogAbsLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisLePart2
public import Proofs.ConvexMeasure.ConvexMeasureConeNs10ConeConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1606

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_abs_le_of_inj_lem_12 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (B' : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) →
      |tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (X o)))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')| ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := ArtinDedekindLSeries.Filter.ConvexMeasureNs1522.log_abs_le_of_inj_lem_30 hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_step_hyp_55370 J B' X hBX
  have mvpoly_poly_ideal_exists_lem_42 := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4
    h_abs_hyp_42 h_step_hyp_37910 Q hQ h_step_hyp_55370 J B' X hBX
  clear hF
  obtain ⟨h_le_hyp_264, -, h_le_hyp_14096⟩ := hE.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_le_hyp_264
  have h_le_hyp_4590 : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_le_hyp_264
  clear h_le_hyp_264
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one val_fld_5822
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.core_arithmetic_le_lem_686
  have h_le_hyp_7448 : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_le_hyp_10286 (le_max_right c₀ 4)) hS.prop_fld_538
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.prop_fld_800
      linarith [hS.r_le]
    have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.val_fld_5624]
  have val_fld_3886 : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_19300 : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (X o)))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    refine mvpoly_poly_ideal_exists_lem_42.trans (le_trans (le_of_eq ?_) val_fld_3886)
    simp
  have hAdd : MatrixLinearNs1134 (fun o => convexMeasureDef_326 1 (B' o) (X o)) := hBX.comp convex_measure_prop_lem_1638
  have h_step_hyp_7040 : ∀ α : MatrixLinearNs1586 κ m, MatrixLinearNs1134 (fun o => convexMeasureDef_326 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : MatrixLinearNs1586 κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (convex_measure_prop_of_surj_lem_8 _ hs)
  have hB : MatrixLinearNs1134 B' := hBX.comp (AnalyticZeroFree.ConvexMeasureConeNs10.convex_measure_eq_lem_3734 (Equiv.refl _))
  have h_le_hyp_3870 : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : MatrixLinearNs1586 κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (h_step_hyp_55370 α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add val_fld_2864]; norm_num
        have h_step_hyp_55768 : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
        nlinarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := w.card_le_lem_298 J (fun α o => convexMeasureDef_326 1 (B' o) (X o) α) h_step_hyp_7040 B' hB.1 h_le_hyp_3870
  have h_step_hyp_47216 : 100 * (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e * sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    refine le_trans ?_ val_fld_3886
    have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
    have h_step_hyp_45116 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h_le_hyp_11598 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg val_fld_2864.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (h_le_hyp_14096.trans_eq h_le_hyp_11598) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have h_le_hyp_12366 : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      nlinarith [h1, h2]
    have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) h_le_hyp_7448
    have hc : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (MatrixLinearNs1586 κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_le_hyp_12366 he0
        _ ≤ 1 := h_step_hyp_45116
    calc 100 * (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 val_fld_2864.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, h_step_hyp_19300⟩
  have : -(ConvexMeasureNs1482.tendstoDef sc 5) ≤ -(100 * (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e * sc.T) := neg_le_neg h_step_hyp_47216
  exact this.trans polynomial_rings_le_of_mvpoly_poly_lem_152

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1606
