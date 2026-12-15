module

public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1242
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_10398 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : towerBound → A}
    {Y : towerBound → B} {T : towerBound → C} {H : towerBound → D} (h : MatrixLinearNs1134 fun ω => ((X ω, Y ω, T ω), H ω)) :
    MatrixLinearNs1134 fun ω => (X ω, Y ω, H ω, T ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem artin_galois_le_of_abs_lem_14 {V : Type*} [MetricSpace V] [CoreArithmeticNs3666 V] [CoreArithmeticNs176 V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |tensorLiouvilleDef_126 F B - M| ≤ δ) (hN : norm_integral_eq_of_measurable_lem F ≤ N) : tensorLiouvilleDef_126 A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896 F A B)
  have h2 := abs_le.1 hm
  have h3 : norm_integral_eq_of_measurable_lem F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 F).trans hN)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 A F]
  linarith [h1.2, h2.2]

theorem card_le_lem_1158 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ν → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (T : ν → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, Y ω, fun z => T z ω)) → norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) (E.S.CoreArithmeticNs2796 X) ≤
        sumDef_566 m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr core_arithmetic_eq_of_has_deriv_lem_2 hs f₁ f₂ f₃ f₄ fb r₀ r₁ IsCoreArithmeticEqPred2272 h_step_hyp_25174 h_step_hyp_13340 hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr core_arithmetic_eq_of_has_deriv_lem_2 hs f₁ f₂ f₃ f₄ fb r₀ r₁ IsCoreArithmeticEqPred2272 h_step_hyp_25174 h_step_hyp_13340
    (artin_galois_eq_lem_10398 hH)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.S.CoreArithmeticNs2796 X)]
  have key := artin_galois_le_of_abs_lem_14 _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have h_diff_hyp : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have val_fld_454 : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have h_step_hyp_47216 : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right val_fld_454 (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, h_step_hyp_47216]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1242

end
