module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904
public import Proofs.ArtinGalois.AbelianHeightsMatrix540
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def IsArtinGaloisPropPred38 {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def IsMvpolyPolyPropPred96 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) : Prop :=
  Siegel τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c) P = 0) ∧
    IsMvpolyPolyPropPred86 ρ s τ σ ε ∧ IsMvpolyPolyPropPred128 hM ρ s τ σ ε

def IsArtinGaloisExistsPred430 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def IsGaloisEqPred : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', IsArtinGaloisPropPred38 (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def IsGaloisNeZeroPred2 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', IsArtinGaloisPropPred38 (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def IsArtinGaloisEqPred1856 : Prop :=
  IsArtinGaloisExistsPred430 → IsGaloisEqPred → IsGaloisNeZeroPred2

def IsCoeffExistsPred20 : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : AbelianHeightsNs168 L E' g, ∃ n : AbelianHeightsNs168 L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (γ : L →+* L))

def IsArtinGaloisExistsPred166 : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : AbelianHeightsNs168 L E g),
    m.sum_eq_lem_32 ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.sum_eq_lem_32 = e • m'.sum_eq_lem_32

def IsCoeffEqPred4 : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : AbelianHeightsNs168 L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.sum_eq_lem_32 = e • m'.sum_eq_lem_32 → n.sum_eq_lem_32 = Γ e • n'.sum_eq_lem_32

def IsArtinGaloisNeZeroPred34 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).sum_eq_lem_32 = algebraMap L K c • m.sum_eq_lem_32

def IsArtinGaloisEqPred118 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (AbelianHeightsNs168 L E' g) → Nonempty (AbelianHeightsNs168 K E g)

def IsGaloisExistsPred : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : AbelianHeightsNs168 L E' g, m.Regular2 → m'.Regular2 →
      ∃ a : L, a ≠ 0 ∧ m.sum_eq_lem_32 = algebraMap L E' a • m'.sum_eq_lem_32) →
    (∀ (m m' : AbelianHeightsNs168 L E' g) (a : L), a ≠ 0 → m.sum_eq_lem_32 = algebraMap L E' a • m'.sum_eq_lem_32 →
      m'.Regular2 → m.Regular2) →
    (∃ m₁ : AbelianHeightsNs168 L E' g, m₁.Regular2) → Nonempty (AbelianHeightsNs168 K E g) →
    ∃ m : AbelianHeightsNs168 K E g, m.Regular2 ∧ ∃ m' : AbelianHeightsNs168 L E' g, m'.Regular2 ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))

def IsArtinGaloisEqPred1734 : Prop :=
  IsCoeffExistsPred → IsGaloisNeZeroPred2 → IsCoeffExistsPred20 → IsArtinGaloisExistsPred166 → IsCoeffEqPred4 →
    IsGaloisExistsPred

def IsArtinGaloisMemPred22 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g), m.Regular2 → m'.Regular2 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))) →
      m'.mvpolyPolyIdealDef_80 = ((finrank K L : ℝ) : EReal) * m.mvpolyPolyIdealDef_80

def IsArtinGaloisEqPred226 : Prop :=
  IsArtinGaloisMemPred20 → PrimeSpectrumIdealSumStruct → FinrankSumStruct6 →
    IsArtinGaloisMemPred22

def IsMvpolyPolyMatrixExistsPred138 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g),
    IsMvpolyPolyPropPred96 hM ρ s τ σ ε → IsMvpolyPolyPropPred94 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (IsMatrixAbsMatrixExistsPred2 τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = mvpolyPolyDef_400 hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def IsArtinGaloisEqPred1952 : Prop :=
  IsMatrixExistsPred176 → IsMatrixExistsPred142 → IsMvpolyPolyMatrixExistsPred138

def IsMvpolyPolyMatrixNeZeroPred : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (c : ℂ),
    IsMvpolyPolyPropPred96 hM ρ s τ σ ε → ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 →
    (∀ᵐ z, mvpolyPolyDef_400 hM m s τ σ ε z = c) →
    m.IsCoeffNormSumEqPred s = (‖c‖₊ : ENNReal) ^ 2 * volume (IsMatrixAbsMatrixExistsPred2 τ M)

def IsArtinGaloisEqPred966 : Prop :=
  IsMeasurableMatrixLtPred → IsDiffOnDiffContLePred → IsMvpolyPolyMatrixExistsPred138 → IsMvpolyPolyCoeffExistsPred28 →
    IsCoeffLePred6 → IsMvpolyPolyMatrixNeZeroPred

def IsMvpolyPolyMatrixEqZeroPred8 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
    Siegel τ → IsMvpolyPolyPropPred40 L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c) P = 0

def IsArtinGaloisEqPred1848 : Prop :=
  IsMatrixLtPred24 → IsMatrixLtPred6 → IsMvpolyPolyMatrixEqZeroPred8

def IsMvpolyPolyMatrixExistsPred10 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
            (ε : CoreArithmeticNs3768 g M → ℂ), IsMvpolyPolyPropPred96 hM ρ s τ' σ ε

def IsMvpolyPolyMatrixExistsPred46 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ (m m' : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (a : L),
          a ≠ 0 → m.sum_eq_lem_32 = algebraMap L (mvpolyPolyDef_804 hM ρ) a • m'.sum_eq_lem_32 → m'.Regular2 →
          m.Regular2

def IsArtinGaloisEqPred32 : Prop :=
  IsMvpolyPolyMatrixExistsPred10 → IsMvpolyPolyMatrixLtPred24 → IsMvpolyPolyMatrixEqPred14 → IsMvpolyPolyMatrixExistsPred88 →
    IsMatrixLtPred6 → IsMvpolyPolyMatrixNeZeroPred → IsMvpolyPolyMatrixExistsPred46

def IsMvpolyPolyMatrixExistsPred108 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m m' : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          m'.Regular2 → m.PolynomialRingsStruct188 m' → ∀ s : L →+* ℂ, m.IsCoeffNormSumEqPred s = m'.IsCoeffNormSumEqPred s

def IsArtinGaloisEqPred1604 : Prop :=
  IsMvpolyPolyMatrixExistsPred10 → IsMvpolyPolyMatrixLtPred24 → IsMvpolyPolyMatrixEqPred14 → IsMvpolyPolyMatrixExistsPred88 →
    IsMatrixLtPred6 → IsMvpolyPolyMatrixNeZeroPred → IsMvpolyPolyMatrixExistsPred108

def IsMvpolyPolyMatrixExistsPred114 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m m' : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          m.Regular2 → m'.Regular2 →
          ∃ a : L, a ≠ 0 ∧ m.sum_eq_lem_32 = algebraMap L (mvpolyPolyDef_804 hM ρ) a • m'.sum_eq_lem_32

def IsArtinGaloisExistsPred172 : Prop :=
  IsMvpolyPolyMatrixLtPred10 → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    IsMvpolyPolyMatrixExistsPred110 g M hM) → IsAbelianHeightsExistsPred248 → IsNormLtPred2 → IsMatrixEqPred62 →
    IsMvpolyPolyMatrixExistsPred114

def IsMvpolyPolyMatrixExistsPred102 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m m' : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          m.Regular2 → m'.Regular2 → m.mvpolyPolyIdealDef_80 = m'.mvpolyPolyIdealDef_80

def IsArtinGaloisEqPred1592 : Prop :=
  IsMvpolyPolyMatrixExistsPred114 → IsMvpolyPolyMatrixExistsPred140 → IsMvpolyPolyMatrixExistsPred98 → IsPrimeSpectrumIdealNormIdealNeZeroPred → IsMvpolyPolyMatrixExistsPred108 →
    IsArtinGaloisNeZeroPred34 → IsPolynomialRingsEqPred276 → IsNormNeZeroPred18 → IsMvpolyPolyMatrixExistsPred102

def IsPrimeSpectrumExistsPred6 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    A.IsMatrixExistsPred160 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) → ∃ m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, m.Regular2 ∧
      ∃ h : ℝ, m.mvpolyPolyIdealDef_80 = (h : EReal)

def IsPrimeSpectrumEqPred8 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    A.IsMatrixExistsPred160 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) → ∀ m m' : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim,
      m.Regular2 → m'.Regular2 → m.mvpolyPolyIdealDef_80 = m'.mvpolyPolyIdealDef_80

end Arithmetic2.AbelianHeights
