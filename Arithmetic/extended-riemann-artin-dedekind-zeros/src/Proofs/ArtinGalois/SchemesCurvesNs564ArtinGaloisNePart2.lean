module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs582SumLe600
public import Proofs.ArtinGalois.ArtinGaloisNs212Split
public import Proofs.ArtinGalois.ArtinGaloisNs212ArtinGaloisLe
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_zero_lem_534 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ f : κ → ArtinGaloisNs950 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.sumDef_312 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => core_arithmetic_eq_lem_17920 k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.SchemesCurvesNs40 m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172) ≤
        E.logCardDef_2 κ q + (E.Z ^ k)⁻¹ := by
  intro inf_place_fld_8 k
  obtain ⟨c₁, h₁⟩ := ArtinDedekindLSeries.ArtinGaloisNs212.IsInjProdExistsPred hH inf_place_fld_8 (k + inf_place_fld_8 + 1)
  obtain ⟨c₂, h₂⟩ := ArtinDedekindLSeries.ArtinGaloisNs212.split hH inf_place_fld_8 (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF f hf hd r N ht hr hS hq hN
  have hn := ArtinDedekindLSeries.ArtinGaloisNs212.artin_galois_le_lem_1802 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have hlip := abs_le_lem_896 (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172)
    (core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
    (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
  rw [convex_measure_eq_lem_500 (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172), convex_measure_eq_lem_500 (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ inf_place_fld_8 := pow_pos hz _
  have e1 : E.Z ^ inf_place_fld_8 * (E.Z ^ (k + inf_place_fld_8 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + inf_place_fld_8 + 1 = (k + 1) + inf_place_fld_8 by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172) *
      dist (core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
        (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ inf_place_fld_8) * (E.Z ^ (k + inf_place_fld_8 + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
