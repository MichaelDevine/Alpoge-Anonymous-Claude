module

public import Proofs.ArtinGalois.ArtinGaloisNs414ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs414WittSubspaceLt
public import Proofs.ArtinGalois.ArtinGaloisNs414ArtinGalois320
public import Proofs.ConvexMeasure.ArtinGaloisNs414MeasurableAbsSum

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.artin_galois_prop_of_sum_lem_72 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      ∀ p ∈ R.artinGaloisDef_78,
        ∑ ν : Fin ArtinGaloisNs846.N, (R.r' * ArtinGaloisNs846.a₀ * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) -
            ArtinGaloisNs846.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
          (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs414.artin_galois_le_lem_276 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs414.IsWittSubspaceLtPred2 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs414.artin_galois_prop_lem_320 hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs414.log_sum_integral_prop_lem (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, g₂⟩ := h₂ h_le_hyp_6298 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, g₃⟩ := h₃ h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₄, g₄⟩ := h₄ h_le_hyp_6298 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hB := g₁ ArtinGaloisNs846 R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hP := g₂ ArtinGaloisNs846 R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hF := g₃ ArtinGaloisNs846 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hN := g₄ ArtinGaloisNs846 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) := by
    have IsConvexMeasureExistsPred82 : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.prop_fld_1142
    have hh : 0 ≤ ArtinGaloisNs846.h := le_trans (pow_nonneg IsConvexMeasureExistsPred82 _) R.prop_fld_1728
    have ha : 0 ≤ ArtinGaloisNs846.a₀ := by unfold ArtinGaloisNs692.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (ε / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.ArtinGaloisNs1844) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.ArtinGaloisNs1844 := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (ε / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) = ε / 2 * ((Fintype.card R.ArtinGaloisNs1844 : ℝ) / (Fintype.card R.ArtinGaloisNs1844 : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.ArtinGaloisNs1844 : ℝ) = (ArtinGaloisNs846.N : ℝ) + (Fintype.card (Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (ArtinGaloisNs846.N : ℝ) * (ε / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) + (ArtinGaloisNs846.N : ℝ) * (ε / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) +
      (Fintype.card (Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem) : ℝ) * (ε / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) ≤ ε / 2 := by
    have h2 : (ArtinGaloisNs846.N : ℝ) * (ε / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) + (ArtinGaloisNs846.N : ℝ) * (ε / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) +
        (Fintype.card (Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem) : ℝ) * (ε / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) = ((ArtinGaloisNs846.N : ℝ) + (Fintype.card (Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem) : ℝ)) * (ε / (2 * (Fintype.card R.ArtinGaloisNs1844 : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have h_le_hyp_4932 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 h_le_hyp_4932 a2 hB ⊢
  linarith

end ArtinDedekindLSeries
