module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois2836
public import Proofs.ArtinGalois.ArtinDedekindLSeriesExpLe372
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois420
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogExpLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogLe540
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart6
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart4
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.IsCombinatoricsGraphIffPred16 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
    let δ : ℝ := (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹
    ∃ yp mvpolyPolyDef_1426 y2 : ArtinGaloisNs846.w.W.M.F,
      (ArtinGaloisNs846.w.IsRat yp (R.Z ^ 20) (ArtinGaloisNs846.D + ArtinGaloisNs846.I * ArtinGaloisNs846.h) ∧ norm_integral_eq_of_measurable_lem (absDef_564 yp) ≤ δ ∧
        dist yp (R.IsZmodZmodExistsPred8 X) ≤ ArtinGaloisNs846.x ^ (-11 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) * Real.log ArtinGaloisNs846.x) ∧
      (ArtinGaloisNs846.w.IsRat mvpolyPolyDef_1426 (R.Z ^ 20) (ArtinGaloisNs846.h / ArtinGaloisNs846.x) ∧ norm_integral_eq_of_measurable_lem (absDef_564 mvpolyPolyDef_1426) ≤ δ ∧ dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ≤ (R.sc'.T)⁻¹) ∧
      (ArtinGaloisNs846.w.IsRat y2 (R.Z ^ 20) (ArtinGaloisNs846.h / ArtinGaloisNs846.x) ∧ norm_integral_eq_of_measurable_lem (absDef_564 y2) ≤ δ ∧
        dist y2 ((ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1772.artin_galois_prop_lem_2836 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs1772.artin_galois_prop_lem_420 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs1772.exp_le_lem_372 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs1772.exp_prop_of_log_card_lem_2 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_hyp_20200, h₅⟩ := ArtinGaloisNs1772.artin_galois_le_lem_1472 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ h_step_hyp_20200)))) c₆, ?_⟩
  intro h_le_hyp_6298 hc₀ convexMeasureDef_830 primitiveElementConstant c B
  have hc := le_trans (le_max_left _ _) hc₀
  have h_ne_zero_hyp_1800 : c₆ ≤ h_le_hyp_6298 := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ h_le_hyp_6298 := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ h_le_hyp_6298 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ h_le_hyp_6298 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have h_step_hyp_29520 : h_step_hyp_20200 ≤ h_le_hyp_6298 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ h_le_hyp_6298 hc₁ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, k₂⟩ := h₂ h_le_hyp_6298 hc₂ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, k₃⟩ := h₃ h_le_hyp_6298 hc₃ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₄, k₄⟩ := h₄ h_le_hyp_6298 hc₄ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₅, h_le_hyp_6352⟩ := h₅ h_le_hyp_6298 h_step_hyp_29520 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₆, h_step_hyp_1334⟩ := h₆ h_le_hyp_6298 h_ne_zero_hyp_1800 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro ArtinGaloisNs846 R hx₀ X artinGaloisDef_1172 h_ideal_le_hyp_2 δ
  have hx := le_trans (le_max_left _ _) hx₀
  have h_le_hyp_2442 : x₆ ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ ArtinGaloisNs846.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have h_dvd_hyp_48 : x₄ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have h_le_hyp_10946 : x₅ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := ArtinGaloisNs846.val_fld_724
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
  obtain ⟨h_lt_hyp_1504, h_step_hyp_57650, h_step_hyp_16200, h_step_hyp_23468, h_le_hyp_150, val_fld_588, h_step_hyp_18408, hrange, h_le_hyp_3772, hdist, h_le_hyp_10326, h_step_hyp_4080⟩ := k₃ ArtinGaloisNs846 R hx₃
  obtain ⟨val_fld_4958, polynomial_rings_le_lem_644, hc1, norm_le_lem_26⟩ := h_le_hyp_6352 ArtinGaloisNs846 R h_le_hyp_10946 X artinGaloisDef_1172 h_ideal_le_hyp_2
  obtain ⟨-, -, -, hT, hA, -⟩ := h_step_hyp_1334 ArtinGaloisNs846 R h_le_hyp_2442
  obtain ⟨hsplit, hN, -⟩ := ArtinGaloisNs1772.artin_galois_le_lem_3704 R X artinGaloisDef_1172 h_ideal_le_hyp_2 hT hA
  obtain ⟨y, hyR, h_step_hyp_37684⟩ := k₁ ArtinGaloisNs846 R hx₁ X artinGaloisDef_1172 h_ideal_le_hyp_2
  obtain ⟨z, h_mem_hyp_2100, h_diff_hyp_86⟩ := k₂ ArtinGaloisNs846 R hx₂ X artinGaloisDef_1172 h_ideal_le_hyp_2
  obtain ⟨u, h_mem_hyp_98, h_nat_deg_hyp_74, hud⟩ := ArtinGaloisNs1772.log_le_lem_540 ArtinGaloisNs846.w hyR h_mem_hyp_2100 val_fld_588 h_step_hyp_18408 (hsplit ▸ hN) h_step_hyp_37684 h_diff_hyp_86 h_lt_hyp_1504 h_step_hyp_57650
  obtain ⟨mvpolyPolyDef_1426, h_step_hyp_11562, hAn, combinatoricsGraphDef_90⟩ := k₄ ArtinGaloisNs846 R h_dvd_hyp_48 (ArtinGaloisNs1772.CombinatoricsGraphStruct34 R X artinGaloisDef_1172) val_fld_4958 hc1 1 le_rfl val_fld_588 (ArtinGaloisNs1772.matrixLinearDef_622 R)
    h_step_hyp_23468 h_le_hyp_150
  obtain ⟨y2, h_le_hyp_2010, h2n, h_step_hyp_43548⟩ := k₄ ArtinGaloisNs846 R h_dvd_hyp_48 (ArtinGaloisNs1772.MatrixLinearNs1474 R X artinGaloisDef_1172) polynomial_rings_le_lem_644 norm_le_lem_26 ((ArtinGaloisNs846.x ^ 10).toNNReal) h_le_hyp_10326 h_step_hyp_4080
    (ArtinGaloisNs1772.matrixLinearDef_622 R) h_step_hyp_23468 h_le_hyp_150
  refine ⟨u, mvpolyPolyDef_1426, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, h_step_hyp_43548⟩⟩
  · refine AnalyticZeroFree.Field.Ext.IsRat.mono h_mem_hyp_98 hrange ?_
    linarith
  · exact le_trans h_nat_deg_hyp_74 h_step_hyp_16200
  · rw [hsplit]; exact le_trans hud hdist
  · exact h_step_hyp_11562
  · rw [one_smul] at combinatoricsGraphDef_90; exact combinatoricsGraphDef_90
  · exact h_le_hyp_2010

end ArtinDedekindLSeries
