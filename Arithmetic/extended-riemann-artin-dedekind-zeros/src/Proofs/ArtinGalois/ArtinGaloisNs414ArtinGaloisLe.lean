module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinGaloisNs606ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs606ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs2096ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs414

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_276 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78, ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      haveI := ArtinGaloisNs846.val_fld_724
      ∑ k, (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) - ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / 2 ≤
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs606.artin_galois_le_lem_1588 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs606.artin_galois_le_lem_2870 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinDedekindLSeries.ArtinGaloisNs2096.artin_galois_prop_lem_2096 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_le_hyp_6298 (le_trans (le_max_left _ _) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_le_hyp_6298 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun ArtinGaloisNs846 R hx p hp X artinGaloisDef_1172 matrix_eq_zero_lem_168 => ?_⟩
  have h_step_hyp_55622 : (16 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hxm) p hp X artinGaloisDef_1172 matrix_eq_zero_lem_168
  obtain ⟨hvol, hN⟩ := hx₂ ArtinGaloisNs846 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X artinGaloisDef_1172 matrix_eq_zero_lem_168
  have hD := hx₃ ArtinGaloisNs846 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X artinGaloisDef_1172 matrix_eq_zero_lem_168
  haveI := ArtinGaloisNs846.val_fld_724
  have hlip := ArtinDedekindLSeries.ArtinGaloisNs2806.core_arithmetic_le_lem_1526 (R.prop_fld_288 p.1)
    (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) (R.IsZmodZmodExistsPred8 X) hvol
  rw [dist_comm] at hlip
  generalize h_le_hyp_4568 : dist (R.IsZmodZmodExistsPred8 X)
    (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) = D at hD hlip
  generalize h_tot_deg_le_hyp_6 : dist ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) Chain2.o = N at hN hlip
  have hD0 : 0 ≤ D := h_le_hyp_4568 ▸ dist_nonneg
  have val_fld_4070 : 0 ≤ N := h_tot_deg_le_hyp_6 ▸ dist_nonneg
  have hxp : 0 < ArtinGaloisNs846.x := by linarith
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_step_hyp_59778 : 0 < Real.sqrt ArtinGaloisNs846.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ ArtinGaloisNs846.a₀ := by
    by_contra h
    push_neg at h
    have : ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h h_step_hyp_59778) (pow_pos hxp 4)
    linarith
  have h_step_hyp_26472 : ArtinGaloisNs846.x ^ (-25 : ℝ) = (ArtinGaloisNs846.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have witt_subspace_eq_lem_2668 : ArtinGaloisNs846.x ^ (-8 : ℝ) = (ArtinGaloisNs846.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_step_hyp_26472] at hD
  rw [witt_subspace_eq_lem_2668] at hS ⊢
  have h_lt_hyp_1118 : 0 < ArtinGaloisNs846.x ^ 25 := pow_pos hxp 25
  have h_le_hyp_6580 : 0 < ArtinGaloisNs846.x ^ 8 := pow_pos hxp 8
  have val_fld_5152 : D ^ 2 * ArtinGaloisNs846.x ^ 25 ≤ ArtinGaloisNs846.I := by
    have := mul_le_mul_of_nonneg_right hD h_lt_hyp_1118.le
    rwa [mul_assoc, inv_mul_cancel₀ h_lt_hyp_1118.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ ArtinGaloisNs846.a₀ ^ 2 * ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 8 := by
    have h1 := pow_le_pow_left₀ val_fld_4070 hN 2
    have h2 : (ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4) ^ 2 = ArtinGaloisNs846.a₀ ^ 2 * ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 17 ≤ (ArtinGaloisNs846.I * ArtinGaloisNs846.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 25 ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.a₀ ^ 2 * ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 25 = (D ^ 2 * ArtinGaloisNs846.x ^ 25) * N ^ 2 := by ring
        _ ≤ ArtinGaloisNs846.I * N ^ 2 := mul_le_mul_of_nonneg_right val_fld_5152 (sq_nonneg _)
        _ ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.a₀ ^ 2 * ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 17) * ArtinGaloisNs846.x ^ 8 ≤ (ArtinGaloisNs846.I * ArtinGaloisNs846.a₀) ^ 2 * ArtinGaloisNs846.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 17) * ArtinGaloisNs846.x ^ 8 = D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 25 := by ring
        _ ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.a₀ ^ 2 * ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 8) := h4
        _ = (ArtinGaloisNs846.I * ArtinGaloisNs846.a₀) ^ 2 * ArtinGaloisNs846.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 h_le_hyp_6580
  have core_arithmetic_eq_lem_23628 : (D * N * (4 * ArtinGaloisNs846.x ^ 8)) ^ 2 ≤ (ArtinGaloisNs846.I * ArtinGaloisNs846.a₀) ^ 2 := by
    have h7 : (D * N * (4 * ArtinGaloisNs846.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 16) := by ring
    have h_dvd_hyp_98 : 16 * (D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 16) ≤ D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 17 := by
      have h_eq_hyp_32 : 0 ≤ D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 16) ≤ ArtinGaloisNs846.x * (D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 16) :=
            mul_le_mul_of_nonneg_right h_step_hyp_55622 h_eq_hyp_32
        _ = D ^ 2 * N ^ 2 * ArtinGaloisNs846.x ^ 17 := by ring
    linarith
  have h_step_hyp_48100 : D * N * (4 * ArtinGaloisNs846.x ^ 8) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 core_arithmetic_eq_lem_23628
  have h_step_hyp_13094 : D * N ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * (ArtinGaloisNs846.x ^ 8)⁻¹ / 4 := by
    have e : ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * (ArtinGaloisNs846.x ^ 8)⁻¹ / 4 = (ArtinGaloisNs846.I * ArtinGaloisNs846.a₀) / (4 * ArtinGaloisNs846.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.prop_fld_288 p.1).b
    (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
    ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) - (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs414

end
