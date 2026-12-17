module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.NumberField.NumberFieldKaehlerMvpoly2
public import Proofs.Measure.MeasureNumberFieldPlaceNeZero
public import Proofs.NumberField.NumberFieldFinrankIdealLe2
public import Proofs.NumberField.NumberFieldMvpolyMatrix69
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open NumberField IsDedekindDomain Height Module

def auxDef_6070 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ numberFieldMvpolyMatrixDef_28 g M hM (N g M)

def auxDef_6120 (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ numberFieldMvpolyMatrixDef_28 g M hM (N g M) ∧
      matrixDetComplexDef_7 g M (b g M) ∧ numberFieldMvpolyMatrixDef_8 g M hM ∧
      numberFieldMvpolyMatrixDef_49 g M hM (δ g M) ∧ numberFieldMvpolyMatrixDef_10 g M hM

def logSqrtDef_9 (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def numberFieldMvpolyMatrixDef_31 (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : aux_sym_10374 g M → K),
      finrank ℚ K = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → mvpolyMatrixIdealDef_3 K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (aux_sym_10374 g M) K →ₐ[K] F),
        mvpolyMatrixRingHomDef_8 K i τ M F ρ → ∀ m : AuxNs1953 K (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          m.ringHomComplexLogDef ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def logDef_144 (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def galoisNumberFieldFinrankDef_3 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def galoisIntermediateFieldNumberFieldDef_3 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → AuxNs1421 Ω → A.matrixDetRingHomDef_5 σ Ω →
      (∀ w ∉ S, A.algHomDef_122 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : aux_sym_10374 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.algHomDef_216 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def auxDef_11521 (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def intermediateFieldNumberFieldFinrankDef_20 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K),
    finrank ℚ K = d → A.dim = g → A.matrixRingHomComplexDef_12 →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.algHomDef_122 w) →
    ∀ m : AuxNs1953 K A.auxDef_212 g, m.AuxNs315 →
      m.ringHomComplexLogDef ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def finsetSumDef_45 (M₀ : ℕ → ℕ → ℕ) (h_step_4994 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (AuxStruct245 : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |AuxStruct245 (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (h_step_4994 g n (8 * M₀ g n) d' : ℝ)⌉₊

def auxDef_9201 : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), auxDef_6120 L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_4 g M hM) →
      numberFieldMvpolyMatrixDef_31 (fun g => L g * R g) (logSqrtDef_9 N δ b)

def auxDef_6242 : Prop := galoisNumberFieldFinrankDef_3 logDef_144

def auxDef_4270 : Prop := galoisIntermediateFieldNumberFieldDef_3 auxDef_11521

def auxDef_1465 : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (h_step_4994 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (AuxStruct245 : ℕ → ℕ → ℝ),
    numberFieldMvpolyMatrixDef_9 M₀ h_step_4994 → galoisIntermediateFieldNumberFieldDef_3 D → intermediateFieldNumberFieldMvpolyDef_23 →
      numberFieldFinrankRingHomDef_16 → galoisNumberFieldFinrankDef_3 AuxStruct245 → algHomDef_47 →
        intermediateFieldNumberFieldMatrixDef_5 → intermediateFieldNumberFieldFinrankDef_20 (finsetSumDef_45 M₀ h_step_4994 D AuxStruct245)

end aux_sym_5167.aux_sym_6953.AuxNs6654
