module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs764CardLe1240
public import Proofs.ArtinGalois.ArtinGaloisNs764CardLe330
public import Proofs.ArtinGalois.ArtinGaloisNs764CardLe982
public import Proofs.ArtinGalois.ArtinGaloisNs1036SumEqZmod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2452
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_230 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂
        E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨linear_recurrence_eq_lem_486, c1, h1⟩ := ArtinGaloisNs764.card_le_lem_1240 (L := L) κ (k + 1)
  obtain ⟨linear_recurrence_eq_lem_500, c2, h2⟩ := ArtinGaloisNs764.card_le_lem_330 (L := L) κ (k + 1)
  obtain ⟨linear_recurrence_eq_lem_320, matrix_linear_eq_lem_12938, h3⟩ := ArtinGaloisNs764.card_le_lem_982 (L := L) κ (k + 1)
  obtain ⟨linear_recurrence_eq_lem_844, combinatoricsGraphDef_634, h4⟩ := ArtinGaloisNs764.card_le_lem_480 (L := L) κ (k + 1)
  refine ⟨max (max linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500) (max linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844), max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb h_step_hyp_14068 hR1 hRb hS hS' hU
  have h_diff_hyp : 0 < E.Z := by linarith [E.prop_fld_1142]
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_step_hyp_33862 : ∀ {j : ℕ}, j ≤ max (max linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500) (max linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844) → ∀ {a : ConvexMeasureNs884 L},
      E.ArtinGaloisNs1166 m r (E.Z ^ (max (max linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500) (max linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844)))⁻¹ a → E.ArtinGaloisNs1166 m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => SchemesCurvesNs564.ArtinGaloisNs1166.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 hj)) ha
  obtain ⟨H', hU'⟩ := ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb (h_step_hyp_33862 (by simp) h_step_hyp_14068) (h_step_hyp_33862 (by simp) hR1)
    (fun z => h_step_hyp_33862 (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb (h_step_hyp_33862 (by simp) h_step_hyp_14068) (h_step_hyp_33862 (by simp) hR1)
    (fun z => h_step_hyp_33862 (by simp) (hRb z)) hS hS' hU'
  have matrix_linear_eq_lem_9940 := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb (h_step_hyp_33862 (by simp) h_step_hyp_14068) (h_step_hyp_33862 (by simp) hR1)
    (fun z => h_step_hyp_33862 (by simp) (hRb z)) hS hS' hU'
  have matrix_linear_eq_lem_662 := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb (h_step_hyp_33862 (by simp) h_step_hyp_14068) (h_step_hyp_33862 (by simp) hR1)
    (fun z => h_step_hyp_33862 (by simp) (hRb z)) hS hS' hU'
  have h_lt_hyp_1880 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
      linarith [E.prop_fld_1142]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_diff_hyp.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) matrix_linear_eq_lem_9940)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 matrix_linear_eq_lem_662)
  refine t2.trans ?_
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2452

end
