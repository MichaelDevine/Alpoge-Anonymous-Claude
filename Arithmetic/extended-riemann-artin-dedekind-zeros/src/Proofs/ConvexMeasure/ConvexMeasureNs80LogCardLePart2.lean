module

public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs80ExpAbsMem
public import Proofs.ConvexMeasure.ConvexMeasureNs80ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_card_le_lem_212 : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ},
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : AbelianHeightsNs16 w sc h η (coreArithmeticDef_1118 h₀ P) q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (IsCoreArithmeticLePred38 h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (coreArithmeticDef_1118 h₀ P)) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (IsCoreArithmeticLePred38 h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + ConvexMeasureNs1482.convexMeasureDef_656 sc) := by
  obtain ⟨c, hc⟩ := log_card_le_lem_14
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 hT he hS hP hh hη hk deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 hcard
    h_eq_hyp_1778 hR hS₁ hD h_mem_hyp_3974 hlo h_log_le_hyp_308 h_cont_hyp_160 val_fld_4958 hU s
  have h_le_hyp_9248 : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      ConvexMeasureNs1482.zmodDef_336 sc.n (convexMeasureDef_770 h η (coreArithmeticDef_1118 h₀ P) x) (convexMeasureDef_770 h η (IsCoreArithmeticLePred38 h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), h_le_hyp_9248, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => convex_measure_le_of_sum_lem_8 sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have h_step_hyp_49362 : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_cont_hyp_160 (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (IsCoreArithmeticLePred38 h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (convex_measure_prop_lem_962 h₀ hP) deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 (by rw [h_le_hyp_9248]; exact hcard) h_eq_hyp_1778 hR (by rw [h_le_hyp_9248]; exact hS₁) hD h_mem_hyp_3974
    hlo h_log_le_hyp_308 h_step_hyp_49362 val_fld_4958 (Real.sqrt_nonneg _) (convex_measure_prop_lem_1450 h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine ConvexMeasureNs1482.log_prop_of_card_lem_2 hT ?_ ?_ hU s.y ?_ hδ
  · rw [h_le_hyp_9248]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 matrix_linear_eq_lem_13028) hcard
  · intro x j μ
    simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594]
    split_ifs
    · exact convex_measure_le_lem_3036 h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (convex_measure_prop_lem_962 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (convex_measure_prop_lem_1450 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80
