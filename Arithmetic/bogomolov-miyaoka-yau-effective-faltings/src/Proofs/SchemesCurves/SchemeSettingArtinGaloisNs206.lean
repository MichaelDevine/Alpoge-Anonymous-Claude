import Proofs.SchemesCurves.SchemeSettingFinrankLogLt
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct166
import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36
import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open Scheme (MatrixLinearNs2330)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure ArtinGaloisNs206 : Prop extends Scheme.SchemesCurvesStruct36 where
  polynomial_rings_mem_of_has_deriv_deriv_lem : CoreArithmeticNs3662.LinearRecurrenceNs64
  core_arithmetic_eq_lem_21906 : SchemesCurvesStruct40
  card_le_lem_860 : WittSubspaceNs360
  schemes_curves_eq_lem_1644 : CoreArithmeticNs184
  branch : SmoothCurve.MatrixLinearNs118
  IsMvpolyPolyAbsEventuallyPred : LinearRecurrenceNs140
  val_fld_6592 : IsSchemesCurvesEqPred230
  val_fld_570 : AbelianHeightsStateNs.IsFinrankMeasurableNormNeZeroPred
  embed : AbelianHeightsStateNs.WittSubspaceNs378
  val_fld_3038 : AbelianHeightsStateNs.IsIdealPrimeExistsPred
  val_fld_5958 : MvpolyPolyStruct12
  SchemesCurvesNs606 : AbelianHeightsStateNs.IsAbsSchemeIffPred
  core_arithmetic_eq_lem_6184 : AbelianHeightsStateNs.SchemesCurvesNs258
  val_fld_2664 : AbelianHeightsStateNs.IsSchemeIffPred4
  restrict : AbelianHeightsStateNs.CoreArithmeticNs102
  mvpolyPolyDef_1154 : AbelianHeightsStateNs.SchemesCurvesStruct72
  val_fld_1500 : AbelianHeightsStateNs.SchemesCurvesStruct110

theorem ArtinGaloisNs206.convex_measure_le_lem_18 (k : ArtinGaloisNs206) : SchemesCurvesStruct166 := { k, k.toSchemesCurvesStruct36 with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure SchemesCurvesStruct12 {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  mvpoly_poly_exists_lem_126 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  schemes_curves_eq_lem_248 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurve.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurve.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, SmoothCurve.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def Log2 (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.WittSubspaceWeightNs2 O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def submodule_eq_lem_8 (m : ℕ) : Set K := {φ | MatrixLinearNs2330 d m φ ∧ ∀ O ≠ ⊤, Log2 d O m φ}

def LinearRecurrenceNs4 (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, MatrixLinearNs2330 d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def IsAbsExistsPred288 {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, SchemesCurvesStruct12 d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, SmoothCurve.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def IsPrimeExistsPred198 : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), IsAbsExistsPred288 d B θ

def CombinatoricsGraphNs838 (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), LinearRecurrenceNs4 d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → IsNormSumIntegralEqPred σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, Log2 d (core_arithmetic_mem_lem_4 v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def matrixLinearDef_1494 {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (submoduleMatrixDetDef m (finPlaceNormSumDef σ m s t)).toReal

def ArtinGaloisNs1844 : Prop := IsSchemePropPred8 fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  IsChart f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (core_arithmetic_prop_of_inj_lem C i U h) ∧
    SchemesCurvesStruct12 d B θ ∧ ∀ a, d (core_arithmetic_prop_of_inj_lem C i U h a) = core_arithmetic_prop_of_inj_lem C i U h (δ a) * θ

def IsSchemesCurvesIffPred50 : Prop := IsPolynomialRingsPropPred62 fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    IsPrimeExistsPred198 d ∧ ∀ φ, φ • power_2 E m (D E _ t) ∈ CardStruct C f i m ↔ φ ∈ submodule_eq_lem_8 d m

def FinrankStruct10 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E), 2 ≤ C.genus →
  finrank E (C.pluriforms ∅ 1) = C.genus ∧ ∀ m ≥ 2, finrank E (C.pluriforms ∅ m) = (2 * m - 1) * (C.genus - 1)

def SchemesCurvesStruct104 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (IsPrimeLePred60 C m h ↔ CombinatoricsGraphNs838 d t m h)

def SchemesCurvesNs42 : Prop := IsSchemesCurvesPropPred16 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, SchemesCurvesStruct12 d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    Log2 d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def IsWeightedHomogPrimeTotDegExistsPred : Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, IsAbsExistsPred288 d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ submodule_eq_lem_8 d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, SchemesCurvesStruct12 d B θ → φ ∈ submodule_eq_lem_8 d m → φ / θ ^ m ∈ B

def IsSchemesCurvesExistsPred126 : Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), LinearRecurrenceNs4 d m s

def CombinatoricsGraphNs40 : Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ d _ m => IsPrimeExistsPred198 d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = submodule_eq_lem_8 d m ∧ M.FG ∧ ∀ φ, MatrixLinearNs2330 d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def IsSubmoduleIffPred32 : Prop := IsSchemesCurvesPropPred16 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => IsPrimeExistsPred198 d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' submodule_eq_lem_8 d m),
    Log2 d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' submodule_eq_lem_8 d m)

def IsSubadditiveTensorNorm : Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, finPlaceNormSumDef σ m s t (fun j => σ (c j)) = IsNormSumIntegralEqPred σ m (∑ j, c j • s j) t) ∧
  (∀ c, finPlaceNormSumDef (ComplexEmbedding.conjugate σ) m s t (star c) = finPlaceNormSumDef σ m s t c) ∧
    (LinearRecurrenceNs4 d m s → IsAbelianHeightsPropPred28 m (finPlaceNormSumDef σ m s t))

def CoreArithmeticNs3786 : Prop := IsSchemesCurvesPropPred16 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (IsFunctionField L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, Log2 d (O.comap (algebraMap E L)) m φ → Log2 d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (LinearRecurrenceNs4 d m s → LinearRecurrenceNs4 d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      finPlaceNormSumDef τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = finPlaceNormSumDef (τ.comp (algebraMap E L)) m s t

def IsFinrankEqPred14 : Prop := IsSchemesCurvesPropPred16 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  CombinatoricsGraphNs838 d' (algebraMap K K' t) m (finrank E L * h) → CombinatoricsGraphNs838 d t m h

def IsFinrankSubmoduleExistsPred12 : Prop := IsSchemesCurvesPropPred16 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => IsPrimeExistsPred198 d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = submodule_eq_lem_8 d m → LinearRecurrenceNs4 d m s → (∀ j, s j ∈ M) →
    CombinatoricsGraphNs838 d' (algebraMap K K' t) m (finrank E L * matrixLinearDef_1494 M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, CombinatoricsGraphNs838 d' (algebraMap K K' t) m h → finrank E L * matrixLinearDef_1494 M m s t ≤ h)

def IsArtinGaloisEqPred2224 : Prop := ArtinGaloisNs206 → Integral
def PolynomialRingsNs416 : Prop := ArtinGaloisNs206 → Integral → ArtinGaloisNs1844
def IsMonoNeZeroPred : Prop := ArtinGaloisNs206 → Integral → CombinatoricsGraphNs30
def IsSchemesCurvesEqPred210 : Prop := ArtinGaloisNs206 → Integral → ArtinGaloisNs1844 → CombinatoricsGraphNs30 → IsWeightedHomogPrimeTotDegExistsPred → IsSchemesCurvesIffPred50
def IsSchemesCurvesEqPred204 : Prop := ArtinGaloisNs206 → Integral → ArtinGaloisNs1844 → CombinatoricsGraphNs30 → IsWeightedHomogPrimeTotDegExistsPred → CombinatoricsGraphNs40 → IsSchemesCurvesIffPred50 → SectionIdentities
def IsSchemesCurvesEqPred262 : Prop := ArtinGaloisNs206 → FinrankStruct10
def IsSchemesCurvesEqPred286 : Prop := ArtinGaloisNs206 → FinPlaceStruct12 → SchemesCurvesStruct104
def IsSchemesCurvesEqPred132 : Prop := ArtinGaloisNs206 → SchemesCurvesNs42
def IsWittSubspaceEqPred344 : Prop := ArtinGaloisNs206 → FinPlaceStruct12 → SchemesCurvesNs42 → IsWeightedHomogPrimeTotDegExistsPred
def IsSchemesCurvesEqPred6 : Prop := ArtinGaloisNs206 → IsSchemesCurvesExistsPred126
def IsArtinGaloisEqPred548 : Prop := ArtinGaloisNs206 → IsWeightedHomogPrimeTotDegExistsPred → IsSchemesCurvesExistsPred126 → Bounded2 → CombinatoricsGraphNs40
def IsArtinGaloisEqPred652 : Prop := ArtinGaloisNs206 → IsSchemesCurvesLtPred6 → IsDiffOnDiffMatrixEventuallyPred → IsSubadditiveTensorNorm
def IsSchemesCurvesEqPred166 : Prop := ArtinGaloisNs206 → SchemesCurvesNs42 → CoreArithmeticNs1798 → IsWeightedHomogPrimeTotDegExistsPred → IsSubmoduleIffPred32
def IsSchemesCurvesEqPred26 : Prop := ArtinGaloisNs206 → CoreArithmeticNs3786
def IsSchemesCurvesEqPred162 : Prop := FinPlaceStruct12 → IsSubadditiveTensorNorm → CoreArithmeticNs3786 → IsFinrankEqPred14
def IsSchemesCurvesEqPred346 : Prop := FinPlaceStruct12 → CombinatoricsGraphNs40 → IsSubmoduleIffPred32 → WittSubspaceNs16 → IsSubadditiveTensorNorm → IsMatrixDetLogExistsPred → CoreArithmeticNs3786 → IsFinrankSubmoduleExistsPred12
def IsSchemesCurvesEqPred116 : Prop := IsIdealIffPred18
def IsSchemesCurvesEqPred10 : Prop := ArtinGaloisNs206 → IsWittPropPred
def IsSchemesCurvesEqPred292 : Prop := ArtinGaloisNs206 → IsTensorLiouvilleEventuallyPred
def IsSchemesCurvesEqPred64 : Prop := ArtinGaloisNs206 → IsIdealIffPred18 → IdealSchemeStruct48 → IdealSchemeStruct18
def IsSchemesCurvesEqPred90 : Prop := ArtinGaloisNs206 → Integral → ArtinGaloisNs1844 → NodeIdentities → PointBounds → PrimeSpectrumIdealCardStruct
def IsSchemesCurvesEqPred264 : Prop := ArtinGaloisNs206 → Integral → ArtinGaloisNs1844 → NodeIdentities → PointBounds → IsTensorLiouvilleEventuallyPred → IdealSchemeStruct18 → PrimeSpectrumIdealCardStruct → PrimeSpectrumIdealValStruct6
def IsSchemesCurvesEqPred250 : Prop := NodeIdentities → PrimeSpectrumIdealValStruct6 → IsArtinGaloisExistsPred284 → IsFinrankLePred16

end Arithmetic2.Parshin.SchemeSetting
