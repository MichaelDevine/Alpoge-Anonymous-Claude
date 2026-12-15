module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic336
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

def IsMvpolyPolyMatrixExistsPred98 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥

def IsMvpolyPolyMatrixExistsPred128 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ h : ℝ, m.mvpolyPolyIdealDef_80 = (h : EReal)

def IsSuppExistsPred2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g),
    m.Regular2 → (∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≤ (normalizedLogAbs w w c : EReal)) →
    (Function.support m.PrimeSpectrumInjPrimeSpectrumStruct).Finite → ∃ h : ℝ, m.mvpolyPolyIdealDef_80 = (h : EReal)

theorem polynomial_rings_prop_lem_1254 (hB : IsMvpolyPolyMatrixExistsPred140) (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98)
    (hH : IsSuppExistsPred2) : IsMvpolyPolyMatrixExistsPred128 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := h_step_hyp_33476 g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem polynomial_rings_prop_lem_692 (h_step_hyp_62912 : IsMatrixExistsPred62) (h₃ : IsAbelianHeightsEqPred82)
    (h₄ : IsAbelianHeightsEqPred776) (h₆ : IsAbelianHeightsEqPred1188) (h₇ : IsAbelianHeightsEqPred1046)
    (h₈ : ∀ g, @AbelianHeightsStruct234 g) (h₉ : ∀ g, @PrimeSpectrumStruct6 g) (hAn : IsAnalyticMatrixEqPred)
    (h_step_hyp_1640 : IsAnalyticAbsExistsPred2) (h_step_hyp_1060 : IsMatrixDetDerivExistsPred) (h_step_hyp_20934 : IsMvpolyPolyMatrixExistsPred12)
    (h_step_hyp_26658 : IsMvpolyPolyMatrixExistsPred118) (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_step_hyp_35448 : IsMvpolyPolyMatrixExistsPred52)
    (h_step_hyp_52428 : IsSchemesCurvesEqPred258) (h_step_hyp_57386 : IsSchemesCurvesEqPred184) (h_step_hyp_47638 : IsSchemesCurvesEqPred392)
    (h_step_hyp_25966 : IsSchemesCurvesEqPred332) (h_exists_hyp_344 : IsSchemesCurvesEqPred128)
    (h_step_hyp_20774 : IsSchemesCurvesEqPred158) (h_step_hyp_60506 : IsSchemesCurvesEqPred228)
    (h_le_hyp_4390 : IsMvpolyPolyMatrixExistsPred30) (h₁₁ : ∀ g, @SuppStruct4 g)
    (h_step_hyp_33476 : IsMvpolyPolyMatrixExistsPred98) (hH : IsSuppExistsPred2) : IsMvpolyPolyMatrixExistsPred128 :=
  polynomial_rings_prop_lem_1254
    (core_arithmetic_prop_lem_860
      (core_arithmetic_prop_lem_336 h_step_hyp_62912 h₃ h₄
        (schemes_curves_prop_lem_882 h_step_hyp_62912 hAn h_step_hyp_1640 h_step_hyp_1060 h_step_hyp_20934 h_step_hyp_26658 h_step_hyp_52250 h_step_hyp_35448 h_step_hyp_52428 h_step_hyp_57386
          h_step_hyp_47638 h_step_hyp_25966 h_exists_hyp_344 h_step_hyp_20774 h_step_hyp_60506) h₆ h₇ h₈ h₉)
      h_le_hyp_4390 h₁₁)
    h_step_hyp_33476 hH

end Arithmetic2.AbelianHeights
