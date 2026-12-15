module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ArtinGalois.ArtinGaloisNs498Flat
public import Proofs.ArtinGalois.ArtinGaloisNs498ZmodZmod10
public import Proofs.ArtinGalois.ArtinGaloisNs498Measurable4
public import Proofs.ArtinGalois.ArtinGaloisNs498Eq8
public import Proofs.ArtinGalois.ArtinGaloisNs498LogLe312
public import Proofs.ArtinGalois.ArtinGaloisNs498CoreArithmeticEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.core_arithmetic_eq_lem_24 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      (∀ p : R.supp, ∀ b : Fin ArtinGaloisNs846.I,
        (R.L' p).CardLogExpStruct ArtinGaloisNs846.a₀ (fun k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} => R.S k.1) ArtinGaloisNs846.sc.n ⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
          R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
          R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ ArtinGaloisNs846.sc.n) ∧
      (∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k))) ∧
      ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q ∧ ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 R.q' ∧
      (∀ p : R.supp, (R.L' p).IsArtinGaloisLePred72 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q ∧ (R.L' p).SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((ArtinGaloisNs846.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.artinGaloisDef_78, (R.L' p).IsArtinGaloisLePred72 ArtinGaloisNs846.sc.n R.r' ArtinGaloisNs846.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.sc.n R.q') ∧
      (Fintype.card ArtinGaloisNs846.w.D : ℝ) * R.q' ≤ R.sc'.τ * ArtinGaloisNs846.q / 32 ∧
      (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ R.Z ∧ R.logCardDef ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs498.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs498.zmodZmodDef_10 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs498.core_arithmetic_prop_of_prime_lem_8 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs498.val_eq_lem_8 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_hyp_20200, h₅⟩ := ArtinGaloisNs498.coreArithmeticDef_60 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := ArtinGaloisNs498.core_arithmetic_eq_lem_22174 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_step_hyp_20200 c₆)))), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, h_step_hyp_29520, h_ne_zero_hyp_1800⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ h_le_hyp_6298 hc₁ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, g₂⟩ := h₂ h_le_hyp_6298 hc₂ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, g₃⟩ := h₃ h_le_hyp_6298 hc₃ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₄, g₄⟩ := h₄ h_le_hyp_6298 hc₄ convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₅, h_step_hyp_45706⟩ := h₅ h_le_hyp_6298 h_step_hyp_29520 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₆, h_step_hyp_39168⟩ := h₆ h_le_hyp_6298 h_ne_zero_hyp_1800 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun ArtinGaloisNs846 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, h_dvd_hyp_48, h_le_hyp_10946, h_le_hyp_2442⟩ := hx
  have f := g₁ ArtinGaloisNs846 R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ ArtinGaloisNs846 R hx₂
  have t := g₃ ArtinGaloisNs846 R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ ArtinGaloisNs846 R h_dvd_hyp_48
  obtain ⟨s₁, s₂, s₃⟩ := h_step_hyp_45706 ArtinGaloisNs846 R h_le_hyp_10946
  obtain ⟨k₁, k₂⟩ := h_step_hyp_39168 ArtinGaloisNs846 R h_le_hyp_2442
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end ArtinDedekindLSeries
