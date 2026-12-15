module

public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ConvexMeasureNs1238

theorem card_sum_eq_zero_lem_6 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → ConvexMeasureNs1540 E.w E.sc m q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) ^ 2 ≤
        E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm h_mem_hyp_2948 hmn hσ h_step_hyp_31414 hr hq hX
  have h_le_hyp_11494 : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) :=
    convex_measure_prop_lem_1750 E (fun τ j k => convex_measure_le_lem_1258 E r (fun _ _ k => h_step_hyp_31414 k) τ j k)
      (fun τ j k => convex_measure_le_lem_1038 E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => convex_measure_eq_zero_lem_206 E _ (le_trans hrm hk) τ j)
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hon⟩
  have hcR : k + 5 ≤ E.matrixDef_284 := hE.1
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) (by omega) core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 hq hX
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_lt_hyp_530 : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega : k + 5 ≠ 0)) hE.2.1
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos h_lt_hyp_1728 _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos h_lt_hyp_1728 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos h_lt_hyp_530 _) (pow_le_pow_left₀ h_lt_hyp_530.le hZT _)
  have hy2 : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) ^ 2 ≤
      sumDef_634 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have h_step_hyp_9926 := sum_mem_lem_224 E (fun _ => σ) hrm (fun _ j => h_le_hyp_11494 j) (fun _ j => h_step_hyp_31414 j)
  rw [Finset.sum_const, nsmul_eq_mul] at h_step_hyp_9926
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold SchemesCurvesNs564.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.val_fld_5168.le h_lt_hyp_530.le)
  have h_lt_hyp_1880 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos h_lt_hyp_530 2).ne', one_mul]
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, mul_pow]
  calc (E.A : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (sumDef_634 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, h_step_hyp_9926, ← h_lt_hyp_1880, hA]
        ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
