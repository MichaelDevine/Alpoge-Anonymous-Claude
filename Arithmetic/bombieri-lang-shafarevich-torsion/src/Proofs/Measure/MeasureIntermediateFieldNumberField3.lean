module
public import Proofs.NumberField.NumberFieldKaehlerIdeal

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def numberFieldRingHomComplexDef_18 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def numberFieldIdealNormDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (aux_sym_3788 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (aux_sym_3788 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def ringHomComplexNormDef_13 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : AuxNs1953 L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).integralRingHomAlgHomDef s = (‖s c‖₊ : ENNReal) ^ 2 * m.integralRingHomAlgHomDef s

def numberFieldAlgHomDef_14 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).kaehlerAlgHomCoeffDef L' K' = algebraMap L K' c • m.kaehlerAlgHomCoeffDef L' K'

def numberFieldDef_51 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : AuxNs1953 L K g), m.auxDef_5676 m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.kaehlerAlgHomCoeffDef L' K' = m'.kaehlerAlgHomCoeffDef L' K'

def numberFieldIdealLogDef_3 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).intermediateFieldNumberFieldIdealDef w =
      m.intermediateFieldNumberFieldIdealDef w + ((-((aux_sym_3788 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def numberFieldRingHomComplexDef_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g),
    m.AuxNs315 → (Function.support m.intermediateFieldNumberFieldIdealDef).Finite → (∀ w, m.intermediateFieldNumberFieldIdealDef w ≠ ⊤ ∧ m.intermediateFieldNumberFieldIdealDef w ≠ ⊥) →
    m.ringHomComplexLogDef = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.intermediateFieldNumberFieldIdealDef w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.integralRingHomAlgHomDef s).toReal) : ℝ) : EReal)

def measureMvpolyComplexDef_2 : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def ringHomComplexCoeffDef_3 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AuxNs1953 L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.integralRingHomAlgHomDef s = m'.integralRingHomAlgHomDef s

def ringHomComplexDef_9 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AuxNs1953 L K g),
    m.ring = m'.ring → m.auxDef_5676 m' → ∀ s : L →+* ℂ, m.integralRingHomAlgHomDef s = m'.integralRingHomAlgHomDef s

def coeffDef_41 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : AuxNs1953 L K g),
    ∃ n n' : AuxNs1953 L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def matrixComplexDerivDef_22 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∀ (c : aux_sym_10374 g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => aux_sym_3667 M τ (z + t • w) c

def matrixRingHomComplexDef_3 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    (mvpolyMatrixIdealDef_10 L i τ M).IsPrime

def matrixRingHomComplexDef_11 : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ P ∈ mvpolyMatrixIdealDef_10 L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ mvpolyMatrixIdealDef_10 L i τ M

def matrixRingHomComplexDef_4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : aux_sym_10374 g M) ∉ mvpolyMatrixIdealDef_10 L i τ M

def numberFieldMvpolyMatrixDef_23 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∃ x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsTranscendenceBasis L x

def numberFieldMvpolyMatrixDef_57 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315

def auxDef_6920 : Prop := matrixComplexDerivDef_22 → matrixRingHomComplexDef_3

def auxDef_12845 : Prop := measureMvpolyComplexDef_2 → ringHomComplexCoeffDef_3

def auxDef_3052 : Prop := measureMvpolyComplexDef_2 → ringHomComplexDef_9

def auxDef_7702 : Prop := numberFieldAlgHomDef_14 → numberFieldIdealLogDef_3

def auxDef_10723 : Prop :=
  matrixRingHomComplexDef_11 → matrixRingHomComplexDef_3 → numberFieldMvpolyMatrixDef_23

def auxDef_2268 : Prop := numberFieldMvpolyMatrixDef_23 → numberFieldMvpolyMatrixDef_57

def intermediateFieldNumberFieldKaehlerDef_2 : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), InLogLatticeInternal O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def intermediateFieldNumberFieldAlgHomDef_7 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlaceInternal w w' →
    (m.numberFieldIdealAlgHomDef_3 (K' := K') w w').Nonempty

def auxDef_9161 : Prop := intermediateFieldNumberFieldKaehlerDef_2 → intermediateFieldNumberFieldAlgHomDef_7

end aux_sym_5167.aux_sym_6953
