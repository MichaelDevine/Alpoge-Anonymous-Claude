module
public import Proofs.AbelianHeights.AbelianHeightsEq
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsExists
public import Proofs.ConvexMeasure.AbelianHeightsCoeffNormSum
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings1952
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesInj
public import Proofs.WittSubspace.AbelianHeightsAbelianHeightsEq
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurves246
public import Proofs.SchemesCurves.AbelianHeightsCoeffEq716
public import Proofs.PolynomialRings.AbelianHeightsSumExists86
public import Proofs.ConvexMeasure.AbelianHeightsMeasurableAbsEq
public import Proofs.AbelianHeights.SumMem1114
public import Proofs.CoreArithmetic.AbelianHeightsNormAbsEq
public import Proofs.MatrixLinear.AbelianHeightsSumLeMatrixPart2
public import Proofs.TorusFourier.AbelianHeightsNormLeMatrixPart2
public import Proofs.MatrixLinear.AbelianHeightsSchemesCurvesIff
public import Proofs.ComplexAnalytic.AbelianHeightsMvpolyPolyEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial

theorem polynomial_rings_eq_lem_810 : IsMatrixPrimeEqPred2 :=
  complex_analytic_eq_lem_620 matrix_linear_eq_lem_8244

theorem polynomial_rings_eq_lem_3892 : IsMatrixLtPred24 :=
  abs_eq_lem_166

theorem mvpoly_poly_matrix_exists_lem_16 : IsMatrixLtPred6 :=
  mvpoly_poly_eq_lem_2238

theorem MvpolyPolyMatrixStruct48 {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
      IsMvpolyPolyPropPred40 L i τ M F ρ :=
  MvpolyPolyMatrixStruct62 polynomial_rings_eq_lem_810 M L i τ hτ

theorem supp_ne_zero_lem_12 : IsPrimeSpectrumInjEqPred :=
  schemes_curves_eq_lem_892 polynomial_rings_eq_lem_2232

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem polynomial_rings_eq_of_supp_lem_8 (hs : IsPrimeSpectrumIdealNormIdealNeZeroPred) (m : AbelianHeightsNs168 L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.PrimeSpectrumInjPrimeSpectrumStruct).Finite)
    (zmodDef_48 : ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊤ ∧ m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥) (hreg : m.Regular2) :
    (m.smul c hc).mvpolyPolyIdealDef_80 = m.mvpolyPolyIdealDef_80 :=
  abelian_heights_eq_of_supp_lem prime_spectrum_eq_lem_24 log_eq_lem_104
    witt_subspace_eq_lem_1458 coeff_norm_sum_eq_lem_2 hs m c hc hfin zmodDef_48 hreg

theorem polynomial_rings_eq_lem_3344 (hc : IsPolynomialRingsEqPred112) (m m' : AbelianHeightsNs168 L K g)
    (h_step_hyp_50286 : m.PolynomialRingsStruct188 m') : m.mvpolyPolyIdealDef_80 = m'.mvpolyPolyIdealDef_80 :=
  abelian_heights_eq_lem_3028 schemes_curves_eq_lem_3110 polynomial_rings_eq_lem_1900
    (coeff_eq_lem_582 abs_eq_zero_lem_54) hc m m' h_step_hyp_50286

end AbelianHeightsNs168

theorem polynomial_rings_prop_of_mvpoly_poly_lem_724 (hR : IsMvpolyPolyMatrixExistsPred162) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
        IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
          IsMvpolyPolyPropPred40 L i τ M F ρ ∧ ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 :=
  abelian_heights_prop_of_mvpoly_poly_lem_14 polynomial_rings_eq_lem_810 hR g

end Arithmetic2.AbelianHeights
