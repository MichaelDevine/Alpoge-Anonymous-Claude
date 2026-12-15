module
public import Proofs.AbelianHeights.Smul

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def LogNormAbsStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def PrimeSpectrumIdealNormIdealStruct24 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def IsNormNeZeroPred18 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).IsCoeffNormSumEqPred s = (‖s c‖₊ : ENNReal) ^ 2 * m.IsCoeffNormSumEqPred s

def IsPolynomialRingsNeZeroPred36 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).primeSpectrumCoeffDef L' K' = algebraMap L K' c • m.primeSpectrumCoeffDef L' K'

def IsPolynomialRingsEqPred276 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : AbelianHeightsNs168 L K g), m.PolynomialRingsStruct188 m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.primeSpectrumCoeffDef L' K' = m'.primeSpectrumCoeffDef L' K'

def IsPrimeSpectrumIdealNormIdealNeZeroPred : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).PrimeSpectrumInjPrimeSpectrumStruct w =
      m.PrimeSpectrumInjPrimeSpectrumStruct w + ((-((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def IsPrimeSpectrumLogSuppNePred : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g),
    m.Regular2 → (Function.support m.PrimeSpectrumInjPrimeSpectrumStruct).Finite → (∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊤ ∧ m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥) →
    m.mvpolyPolyIdealDef_80 = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.PrimeSpectrumInjPrimeSpectrumStruct w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.IsCoeffNormSumEqPred s).toReal) : ℝ) : EReal)

def IsMvpolyPolyAbsNeZeroPred6 : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def IsCoeffLePred6 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AbelianHeightsNs168 L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.IsCoeffNormSumEqPred s = m'.IsCoeffNormSumEqPred s

def IsPolynomialRingsEqPred112 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AbelianHeightsNs168 L K g),
    m.ring = m'.ring → m.PolynomialRingsStruct188 m' → ∀ s : L →+* ℂ, m.IsCoeffNormSumEqPred s = m'.IsCoeffNormSumEqPred s

def IsCoeffExistsPred32 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AbelianHeightsNs168 L K g),
    ∃ n n' : AbelianHeightsNs168 L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def IsDiffMatrixEqPred2 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ (c : CoreArithmeticNs3768 g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => matrixDef_362 M τ (z + t • w) c

def IsMatrixPrimeEqPred2 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    (mvpolyPolyIdealDef_176 L i τ M).IsPrime

def IsMatrixLtPred24 : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ P ∈ mvpolyPolyIdealDef_176 L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ mvpolyPolyIdealDef_176 L i τ M

def IsMatrixLtPred6 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CoreArithmeticNs3768 g M) ∉ mvpolyPolyIdealDef_176 L i τ M

def IsMvpolyPolyMatrixExistsPred58 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∃ x : Fin g → mvpolyPolyDef_804 hM ρ, IsTranscendenceBasis L x

def IsMvpolyPolyMatrixExistsPred162 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2

def IsPolynomialRingsEqPred776 : Prop := IsDiffMatrixEqPred2 → IsMatrixPrimeEqPred2

def IsPolynomialRingsEqPred1524 : Prop := IsMvpolyPolyAbsNeZeroPred6 → IsCoeffLePred6

def IsPolynomialRingsEqPred290 : Prop := IsMvpolyPolyAbsNeZeroPred6 → IsPolynomialRingsEqPred112

def IsPolynomialRingsEqPred884 : Prop := IsPolynomialRingsNeZeroPred36 → IsPrimeSpectrumIdealNormIdealNeZeroPred

def IsPolynomialRingsEqPred1258 : Prop :=
  IsMatrixLtPred24 → IsMatrixPrimeEqPred2 → IsMvpolyPolyMatrixExistsPred58

def IsPolynomialRingsEqPred218 : Prop := IsMvpolyPolyMatrixExistsPred58 → IsMvpolyPolyMatrixExistsPred162

def IsPrimeSpectrumValIffPred2 : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), InLogLattice O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def IsPrimeSpectrumInjEqPred : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    (m.primeSpectrumDef_36 (K' := K') w w').Nonempty

def IsPolynomialRingsEqPred1068 : Prop := IsPrimeSpectrumValIffPred2 → IsPrimeSpectrumInjEqPred

end Arithmetic2.AbelianHeights
