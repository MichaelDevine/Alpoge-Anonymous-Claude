module
public import Proofs.Scheme.SchemeIntermediateFieldNumberFieldDefs
public import Proofs.Galois.GaloisNumberFieldTrace

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module MvPolynomial

def intermediateFieldNumberFieldFinrankDef_3 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K),
      finrank ℚ K = d → A.dim = g → A.matrixRingHomComplexDef_12 →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.algHomDef_122 w) →
      ∀ m : AuxNs1953 K A.auxDef_212 g, m.AuxNs315 →
        m.ringHomComplexLogDef ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def galoisIntermediateFieldNumberFieldDef_8 : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → AuxNs1421 Ω → A.matrixDetRingHomDef_5 σ Ω →
      (∀ w ∉ S, A.algHomDef_122 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : aux_sym_10374 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.algHomDef_216 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def intermediateFieldNumberFieldMvpolyDef_23 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), AuxNs1421 Ω → A.matrixDetRingHomDef_5 σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : aux_sym_10374 A.dim M → L), i.comp (algebraMap K L) = σ →
      ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y → A.algHomDef_216 (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (aux_sym_10374 A.dim M) L →ₐ[L] F)
      (φ : A.auxDef_212 →+* intermediateFieldMvpolyAlgHomDef_5 hM ρ), mvpolyMatrixRingHomDef_8 L i Ω M F ρ ∧
      IsCompositumInternal (algebraMap K L) (algebraMap K A.auxDef_212)
        (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) φ

def numberFieldRingHomAlgHomDef : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : AuxNs1953 K E g, ∃ m' : AuxNs1953 L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))

def numberFieldFinrankRingHomDef_6 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def numberFieldFinrankRingHomDef_7 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AuxNs1953 K E g) (m' : AuxNs1953 L E' g), m.AuxNs315 → m'.AuxNs315 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.ennrealSumDef_2 ≤ ((finrank K L : ℝ) : EReal) * m.ennrealSumDef_2

def numberFieldPlaceRingHomDef_4 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AuxNs1953 K E g) (m' : AuxNs1953 L E' g), m.AuxNs315 → m'.AuxNs315 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.intermediateFieldNumberFieldIdealDef w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.intermediateFieldNumberFieldIdealDef w

def numberFieldPlaceFinrankDef_7 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def auxDef_11146 : Prop :=
  numberFieldPlaceRingHomDef_4 → numberFieldPlaceFinrankDef_7 → numberFieldFinrankRingHomDef_7

def algHomDef_47 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (x : A.auxDef_212), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.auxDef_212)

def numberFieldFinrankRingHomDef_16 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : AuxNs1953 K E g, m.AuxNs315 → ∃ m' : AuxNs1953 L E' g, m'.AuxNs315 ∧
      ((finrank K L : ℝ) : EReal) * m.ringHomComplexLogDef ≤ m'.ringHomComplexLogDef

def auxDef_14180 : Prop :=
  numberFieldRingHomAlgHomDef → numberFieldFinrankRingHomDef_6 → numberFieldFinrankRingHomDef_7 → numberFieldFinrankRingHomDef_16

def galoisNumberFieldFinrankDef_9 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def auxDef_5755 : Prop := galoisNumberFieldFinrankDef_18 → galoisNumberFieldFinrankDef_9

end aux_sym_5167.aux_sym_6953
