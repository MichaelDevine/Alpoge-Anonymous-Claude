module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs1798ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1798ArtinGalois610

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_linear_eq_zero_lem_1342 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : ConvexMeasureNs884 L) (k₁ : κ), E.ArtinGaloisNs1154 m a q →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁))) (E.S.zmodZmodDef (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
               (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)) -
               tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁)) (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
               (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
          (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := by
  intro inf_place_fld_8 k
  obtain ⟨k', cr, hr⟩ := ArtinGaloisNs1798.artin_galois_prop_lem_610 (L := L) inf_place_fld_8 (k + 1)
  obtain ⟨cl, hl⟩ := ArtinGaloisNs1798.artin_galois_eq_zero_lem_1010 (L := L) inf_place_fld_8
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 h_ideal_hyp_96 h_step_hyp_57936 h_le_hyp_5428 hsA h_step_hyp_48522 a k₁ h_eq_hyp_5914
  have h_step_hyp_41694 : cr ≤ max cr cl + k + 10 := by omega
  have polynomial_rings_eq_lem_148 : cl ≤ max cr cl + k + 10 := by omega
  have h_step_hyp_18252 : E.ArtinGaloisNs1154 m (Θ (core_arithmetic_eq_lem_17920 k₁)) q := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, h_eq_hyp_5914.2.2.1, h_mem_hyp_1824 _, h_eq_hyp_5914.2.2.2.2⟩
  have h1 := hr E (hE.mono h_step_hyp_41694) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 h_ideal_hyp_96 h_step_hyp_57936 h_le_hyp_5428 hsA h_step_hyp_48522 k₁
  have h2 := hl E (hE.mono polynomial_rings_eq_lem_148) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hsA h_step_hyp_48522 (Θ (core_arithmetic_eq_lem_17920 k₁)) k₁ h_step_hyp_18252
  have h3 := hl E (hE.mono polynomial_rings_eq_lem_148) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hsA h_step_hyp_48522 a k₁ h_eq_hyp_5914
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have val_fld_5644 : (E.sc.T ^ E.matrixDef_284)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.exp_eventually_lem_18.1.1.1.trans val_fld_5644) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ val_fld_2864.ne'), one_mul]
  have h_le_hyp_10418 : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos h_diff_hyp _) ((pow_le_pow_right₀ val_fld_588 (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have matrix_linear_eq_lem_8390 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff_hyp.le _)
  have h_le_hyp_11984 : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg h_diff_hyp.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_hyp_14122 : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.prop_fld_1142)
    have h := mul_le_mul_of_nonneg_left h_step_hyp_14122 matrix_linear_eq_lem_8390
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998

end
