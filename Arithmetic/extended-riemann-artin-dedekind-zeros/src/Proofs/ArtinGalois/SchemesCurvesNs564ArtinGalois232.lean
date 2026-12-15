module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1888ArtinGalois2486
public import Proofs.ArtinGalois.ArtinGaloisNs1998CombinatoricsGraph
public import Proofs.ArtinGalois.ArtinGaloisNs1998MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisHostNsHostArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_232 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : ConvexMeasureNs884 L) (k₁ : κ), E.ArtinGaloisNs1154 m a q →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)) := by
  intro inf_place_fld_8 k
  obtain ⟨tensorKronecker, cr, hr⟩ := artin_galois_eq_zero_lem_104 (L := L) (inf_place_fld_8 + 2) (k + 1)
  obtain ⟨matrix_linear_eq_zero_lem_412, co, ho⟩ := ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998.matrix_linear_eq_zero_lem_1342 hH inf_place_fld_8 (tensorKronecker + k + 3)
  obtain ⟨cs, hs⟩ := ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998.combinatoricsGraphDef (L := L) inf_place_fld_8
  obtain ⟨cm, hm⟩ := ArtinDedekindLSeries.ArtinGaloisNs1888.move (L := L) inf_place_fld_8
  refine ⟨matrix_linear_eq_zero_lem_412, max (max cr co) (max cs cm) + inf_place_fld_8 + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 h_ideal_hyp_96 h_step_hyp_57936 h_le_hyp_5428 h_eq_hyp_4822 hsA h_step_hyp_48522 a k₁ h_eq_hyp_5914
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_hyp_9894 : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, h_step_hyp_18182, hu0, h_nat_deg_hyp_74, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hsA a k₁ h_eq_hyp_5914
  obtain ⟨h_eq_hyp_7806, h_step_hyp_61934⟩ :=
    ho E (hE.mono (by omega)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 h_ideal_hyp_96 h_step_hyp_57936 h_le_hyp_5428 hsA h_step_hyp_48522 a k₁ h_eq_hyp_5914
  have h_cont_hyp_126 := hm E (hE.mono (by omega)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 h_eq_hyp_4822 hsA h_step_hyp_48522 k₁
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have hZne : E.Z ≠ 0 := h_diff_hyp.ne'
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_ne_zero_hyp_1696 : 0 ≤ E.g.β := le_trans (pow_nonneg val_fld_2864.le _) E.exp_eventually_lem_18.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696 h_diff_hyp.le)]
  have h_step_hyp_41510 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁)))
        (E.S.zmodZmodDef (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
          (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)) -
      tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁))
        (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
          (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ (E.Z ^ tensorKronecker)⁻¹ :=
    h_eq_hyp_7806.trans (inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 (by omega)))
  have h_mem_hyp_3566 := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 h_step_hyp_18182 h_nat_deg_hyp_74 hwn h_step_hyp_41510
  have hlip := E.S.norm_iff_lem.abs_le_lem_950 (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁))
    (AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172))
    (AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem (E.A • (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
            (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172))))
  have hdist := (AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.core_arithmetic_le_lem_6818 E.S.norm_iff_lem _ _).trans h_cont_hyp_126
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left h_step_hyp_18182 (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have h_eq_hyp_726 := mul_le_mul_of_nonneg_left h_step_hyp_61934 E.A.coe_nonneg
  rw [mul_neg] at h_eq_hyp_726
  have h_step_hyp_14122 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.prop_fld_1142
  have matrix_linear_eq_lem_8390 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff_hyp.le _)
  have val_fld_2826 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_14122 matrix_linear_eq_lem_8390) h_ne_zero_hyp_1696
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have artin_galois_eq_lem_7932 : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have val_fld_1674 : (E.A : ℝ) * (E.Z ^ (tensorKronecker + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (tensorKronecker + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [artin_galois_eq_lem_7932]
      _ ≤ _ := val_fld_2826
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (sq_nonneg _)
  have hZT : E.Z ^ (inf_place_fld_8 + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (inf_place_fld_8 + 2) * E.Z * E.Z ^ k = E.Z ^ (inf_place_fld_8 + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + inf_place_fld_8 + k + 10) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ ≤ E.sc.T := hE.2.1
  have h_ne_zero_hyp_2010 : (E.sc.T ^ E.matrixDef_284)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by have := hE.1; omega))
  have h_step_hyp_51308 : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ val_fld_2864.ne'), one_mul]
  have h_ideal_eq_hyp_18 : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← h_step_hyp_51308]
    exact mul_le_mul_of_nonneg_left (E.exp_eventually_lem_18.1.1.1.trans h_ne_zero_hyp_2010) (pow_nonneg val_fld_2864.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.artin_galois_le_lem_1846 (le_self_pow₀ val_fld_5822 (by norm_num)))
  have core_arithmetic_eq_lem_23628 : 6 * E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (inf_place_fld_8 + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 matrix_linear_eq_lem_8390
  have val_fld_2138 : 2 * E.Z ^ (inf_place_fld_8 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (inf_place_fld_8 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX h_ne_zero_hyp_1696
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have h_eq_hyp_7488 : E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (E.A • (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
            (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)))) -
      2 * E.Z ^ (inf_place_fld_8 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have h_step_hyp_50434 : E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (tensorKronecker + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (E.A • (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
            (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg h_ne_zero_hyp_1696 matrix_linear_eq_lem_8390
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
