module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2062ArtinGalois936
public import Proofs.ArtinGalois.ArtinGaloisNs2062ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2062ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2538
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_ne_zero_lem_10 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ArtinGaloisNs950 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : towerBound → convexMeasureDef_696 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.ArtinGaloisStruct502 f n m F Λ → f a τ i ≠ 0 →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q X)
          (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F
            (E.IsLogExpLePred8 (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q X)
          (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2062.artin_galois_ne_zero_lem_174 hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 h_le_hyp_1200 hX => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, h_step_hyp_47076, h_step_hyp_46990, h_mem_hyp_3406, h_step_hyp_10708, -⟩ := ArtinGaloisNs2062.artin_galois_eq_lem_5468 E hI matrix_eq_lem_2288 h_step_hyp_14174
  have h_step_hyp_36928 : ∀ {b : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m b q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.matrixDef_284 := h_eq_hyp_5152.1
  have h_ne_zero_hyp_1744 : 1 ≤ E.matrixDef_284 := by omega
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega : 2 * k + 9 ≠ 0)).trans h_eq_hyp_5152.2.1
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := val_fld_588.trans hZT
  have val_fld_2864 : 0 < E.sc.T := by linarith
  have h_le_hyp_15358 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have h1 : (E.sc.T ^ E.matrixDef_284)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff_hyp.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ h_diff_hyp.le hZT _
      _ ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 (by omega)
      _ ≤ E.g.β := h_step_hyp_55652
  have hw := (E.ℛ.coreArithmeticDef_824 X (h_step_hyp_36928 h_step_hyp_10708) h_step_hyp_14174 hX).integrable_integral_eq_of_tendsto_lem
  have hu := (E.ℛ.coreArithmeticDef_824 X (h_step_hyp_36928 h_step_hyp_47076) h_step_hyp_14174 hX).integrable_integral_eq_of_tendsto_lem
  have core_arithmetic_eq_lem_15176 := (E.ℛ.coreArithmeticDef_824 X (h_step_hyp_36928 h_step_hyp_46990) h_step_hyp_14174 hX).integrable_integral_eq_of_tendsto_lem
  have hu' := (E.ℛ.coreArithmeticDef_824 X (h_step_hyp_36928 h_mem_hyp_3406) h_step_hyp_14174 hX).integrable_integral_eq_of_tendsto_lem
  have h_step_hyp_16176 : ∀ {b : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m b q → norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E h_step_hyp_29610 m q b X hb hX
    have h0 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 b q X)
    nlinarith
  have h_step_hyp_26672 := h₁ E h_step_hyp_23638 f n m F Λ q X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 hX
  have huv := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ h_ne_zero_hyp_1744 (h_step_hyp_36928 h_step_hyp_47076) (h_step_hyp_36928 h_step_hyp_46990) h_step_hyp_14174 h_step_hyp_14174 hX hX
  have hwv := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ h_ne_zero_hyp_1744 (h_step_hyp_36928 h_step_hyp_10708) (h_step_hyp_36928 h_step_hyp_46990) h_step_hyp_14174 h_step_hyp_14174 hX hX
  have hdist : dist (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F
      (E.IsLogExpLePred8 (τ, i)))) q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs2062.artinGaloisDef_936 E (E.artinGaloisDef_1282 (sumDef_508 f)) F
        (E.IsLogExpLePred8 (τ, i)))) q X) (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := h_step_hyp_36928 h_mem_hyp_3406
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_3156 E.ℛ h_ne_zero_hyp_1744 (h_step_hyp_36928 h_step_hyp_47076) (h_step_hyp_36928 h_step_hyp_46990) hA' h_step_hyp_14174 hX
  exact ArtinGaloisNs2062.artin_galois_le_lem_1304 E k hw hu core_arithmetic_eq_lem_15176 hu' (h_step_hyp_16176 h_step_hyp_10708) (h_step_hyp_16176 h_step_hyp_46990) h_step_hyp_26672 huv hwv hdist h_le_hyp_15358 hβ

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2538

end
