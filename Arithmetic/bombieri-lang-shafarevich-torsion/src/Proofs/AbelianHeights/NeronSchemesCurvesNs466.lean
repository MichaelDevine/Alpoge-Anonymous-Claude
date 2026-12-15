module
public import Proofs.SchemesCurves.NeronRegularOn
public import Proofs.AbelianHeights.MatrixLinearNs2836LogHeightDiscr
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module CoreArithmeticNs3868
open scoped Nat

def SchemesCurvesNs466 : Prop := IsSchemesCurvesPropPred12 fun L R _ _ _ A 𝒩 => 𝒩.IsSchemeExistsPred2 → ∀ O : Subalgebra (𝓞 L) A.SchemesCurvesStruct8,
  IsSmoothPlace L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localRing z ⊆ O

def IsAbelianHeightsExistsPred200 : Prop := IsSchemesCurvesPropPred12 fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.SchemesCurvesStruct8, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localRing z ⊆ O

def IsAbelianHeightsEqPred710 (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def SchemesCurvesNs94 : Prop := IsSchemesCurvesPropPred12 fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.SchemesCurvesStruct8,
  IsAbelianHeightsEqPred710 L O ∧ 𝒩.localRing z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def SchemesCurvesNs888 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → IsAbelianHeightsEqPred710 L B →
    (∀ O, IsSmoothPlace L O → B ≤ O → RegularOn L O ω) → RegularOn L B ω

def ConvexMeasureNs34 : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : AbelianVariety L) (𝒩 : SchemesCurvesNs618 A R), 𝒩.IsSchemeExistsPred2 ∧ IsProper 𝒩.hom

def SchemesCurvesNs198 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : AbelianVariety L), ∃ (A' : AbelianVariety L') (ψ : A.SchemesCurvesStruct8 →+* A'.SchemesCurvesStruct8),
    IsCompositum a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure IsChart (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : IsSmoothPlace L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def IsPrimeSpectrumPropPred28 (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    IsCompositum (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → IsAbovePlace w w' →
      P L' K' w'

def MatrixLinearNs1212 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), IsChart w O T → IsPrimeSpectrumPropPred28 K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', IsChart w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def SchemesCurvesNs658 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → IsPrimeSpectrumPropPred20 w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ IsChart w O' T

def ArtinGaloisNs88 (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬IsPrimeSpectrumPropPred28 K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        IsChart w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def PrimeSpectrumIdealPrimeStruct2 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, IsChart w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def IsAbelianHeightsLtPred42 : Prop := ArtinGaloisNs88 (· < ·) fun _ _ => 1
def IsPadicValEqPred : Prop := ArtinGaloisNs88 (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def IsPrimeSpectrumValExistsPred2 {ι : Type} (m : AbelianHeightsNs168 L K g) (y : ι → L) (a : L) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => ∀ c ∈ smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def AbelianHeightsNs164 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CoreArithmeticNs3768 g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
  (m m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (IsMatrixLinearLtPred38 hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → IsMvpolyPolyPropPred224 hM ρ y m₀ N₁ →
  IsMvpolyPolyPropPred12 hM ρ δ → m.sum_eq_lem_32 = algebraMap L (mvpolyPolyDef_804 hM ρ) a • m₀.sum_eq_lem_32 →
  (∀ x : mvpolyPolyDef_804 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    IsPrimeSpectrumValExistsPred2 m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def IsAbelianHeightsExistsPred228 (m : AbelianHeightsNs168 L K g) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => ∃ c ∈ smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K'), c ≠ 0

def IsAbelianHeightsEqPred10 (m : AbelianHeightsNs168 L K g) (H : ℝ) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => IsSchemesCurvesPropPred32 m (smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K')) H

def WittSubspaceIdealsNs : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : AbelianHeightsNs168 L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.Regular2 →
  IsAbelianHeightsExistsPred228 m → IsPrimeSpectrumValExistsPred2 m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.IsCoeffNormSumEqPred s).toReal / 2) → IsAbelianHeightsEqPred10 m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def CoreArithmeticNs2758 : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g),
  IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))) →
    (IsAbelianHeightsExistsPred228 m' ↔ IsAbelianHeightsExistsPred228 m) ∧ ∀ H, IsAbelianHeightsEqPred10 m' H → IsAbelianHeightsEqPred10 m H

def IsAbelianHeightsEqPred : Prop := IsSchemesCurvesPropPred70 (fun _ _ _ => 0) fun _ _ _ _ m _ => IsAbelianHeightsExistsPred228 m

def CoreArithmeticNs316 (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : CoreArithmeticNs3768 g M → L), IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    IsMatrixPropPred16 L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), IsMvpolyPolyPropPred40 L i τ M F ρ →
      ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 → IsAbelianHeightsExistsPred228 m →
        IsAbelianHeightsEqPred10 m (2 * logHeight y / finrank ℚ L + C g M)

def IsFinrankLePred60 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AbelianHeightsNs168 L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.Regular2 →
    IsAbelianHeightsEqPred10 m H → m.mvpolyPolyIdealDef_80 ≤ ((finrank ℚ L * H : ℝ) : EReal)

def schemesCurvesDef_788 (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := artinGaloisDef_1314 M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def IsAbelianHeightsEqPred858 : Prop := SchemesCurvesNs466 → IsAbelianHeightsExistsPred200 → SchemesCurvesNs94 → SchemesCurvesNs888 → IsFinrankEqPred22
def MatrixLinearNs846 : Prop := IsPrimeSpectrumValIffPred → SchemesCurvesNs658 → IsAbelianHeightsLtPred42
def ArtinGaloisNs258 : Prop := SchemesCurvesNs658 → PrimeSpectrumIdealPrimeStruct2
def ArtinGaloisNs1060 : Prop := IsFinrankPrimeNeZeroPred → PrimeSpectrumIdealPrimeStruct2 → IsPadicValEqPred
def IsAbelianHeightsEqPred302 : Prop := IsPrimeSpectrumValIffPred → IsPrimeSpectrumExistsPred2 → IsAbelianHeightsEqPred334 → SchemesCurvesNs658 → MatrixLinearNs1212 →
  IsAbelianHeightsLtPred42 → IsPadicValEqPred → AbelianHeightsNs164
def SchemesCurvesTransportNs : Prop := IsMvpolyPolyMatrixExistsPred124 → IsMvpolyPolyMatrixExistsPred152 → IsPrimeSpectrumFinrankMatrixExistsPred2 → IsMatrixLtPred50 →
  IsCoeffExistsPred → CoreArithmeticNs2758 → IsAbelianHeightsEqPred
def IsLogSqrtLtPred : Prop := AbelianHeightsNs164 → WittSubspaceIdealsNs → CoreArithmeticNs2758 →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), IsArtinGaloisLtPred40 L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM) → CoreArithmeticNs316 (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def CoreArithmeticNs1430 : Prop := CoreArithmeticNs2758 → IsAbelianHeightsEqPred → IsArtinGaloisEqPred686 → IsMatrixLtPred50 →
  IsCoeffExistsPred → IsArtinGaloisEqPred998 → IsMatrixLtPred12 →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), MatrixLinearNs2836.IsLogHeightDiscrFinrankLePred M₁ C₁ → (CoreArithmeticNs316 M₂ fun g M => C₂ g M) →
    CoreArithmeticNs1160 (schemesCurvesDef_788 M₁ M₂ C₁ C₂)
def IsAbelianHeightsEqPred1072 : Prop := IsFinrankEqPred22 → ∀ C, CoreArithmeticNs1160 C → IsSchemesCurvesExistsPred18 C
def ArtinGaloisNs2892 : Prop := MatrixLinearNs1212 → IsPrimeSpectrumEqPred → IsPrimeSpectrumInjEqPred2 → IsFinrankLePred60

end Arithmetic2.AbelianHeights.Neron
