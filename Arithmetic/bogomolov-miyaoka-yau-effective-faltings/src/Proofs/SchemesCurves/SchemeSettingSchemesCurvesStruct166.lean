import Proofs.SchemesCurves.SchemeSettingChart
import Proofs.SchemesCurves.SmoothCurveSumEq44

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure SchemesCurvesStruct166 : Prop where
  IsCombinatoricsGraphIffPred16 : CMFieldProperties
  centre : SmoothCurve.CoreArithmeticNs2600
  sections : SmoothCurve.IsWeightedHomogPrimeTotDegExistsPred
  val_fld_2422 : ArtinGaloisNs418
  val_fld_1014 : SchemesCurvesStruct102
  val_fld_748 : IsSchemesCurvesLtPred18
  powers : IsArtinGaloisLePred26
  val_fld_2046 : IsSchemesCurvesIffPred6
  IsMvpolyPolyExistsPred114 : SchemesCurvesNs322
  standard : IsFinrankSubmoduleValIffPred
  val_fld_3836 : ValAbsStruct8
  val_fld_90 : IsFinrankEqPred18
  rank : AbelianHeightsStateNs.ConvexMeasureNs60
  cramer : AbelianHeightsStateNs.MatrixLinearNs724
  val_fld_1264 : AbelianHeightsStateNs.SchemesCurvesNs642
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

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def finPlaceNormSumDef (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def core_arithmetic_mem_lem_4 (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def submoduleMatrixDetDef (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure IsAbelianHeightsPropPred28 (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def IsSchemesCurvesPropPred116 (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := SchemesCurvesStruct114 fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def IsSchemesCurvesPropPred16 (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def IsSchemePropPred8 (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : SmoothCurve E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : SmoothCurve E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    IsModel C f i → P C f i

def Integral : Prop := IsSchemePropPred8 fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (constants_2 f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = core_arithmetic_prop_of_inj_lem C i U h a) ∧ (∀ x φ, e φ ∈ localRing x ↔ φ ∈ localRing (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def CombinatoricsGraphNs30 : Prop := IsSchemePropPred8 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, SmoothCurve.Over A W → ∃ j, ∀ h a, core_arithmetic_prop_of_inj_lem C i (U (y j)) h a ∈ W

def IntegralPoints : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → witt_subspace_eq_lem_48 C a σ m s t c = a * finPlaceNormSumDef σ m s t c

def FinPlaceStruct12 : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ core_arithmetic_mem_lem_4 v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, core_arithmetic_mem_lem_4 v = O

def CoreArithmeticNs1798 : Prop := IsSchemesCurvesPropPred16 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def WittSubspaceNs16 : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (core_arithmetic_mem_lem_4 v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (core_arithmetic_mem_lem_4 v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def PolynomialRingsStruct8 : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    wedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def IsSchemesCurvesLtPred6 : Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  SmoothCurve.Over E W → φ • power_2 E m (D E K t) ∈ pluriformsOn E m (W : Set K)) → IsNormSumIntegralEqPred σ m φ t < ⊤

def IsDiffOnDiffMatrixEventuallyPred : Prop := IsSchemesCurvesPropPred116 fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, finPlaceNormSumDef σ m s t (fun j => σ (c j)) = IsNormSumIntegralEqPred σ m (∑ j, c j • s j) t) ∧
  (∀ c, finPlaceNormSumDef (ComplexEmbedding.conjugate σ) m s t (star c) = finPlaceNormSumDef σ m s t c) ∧
    (LinearIndependent E s → (∀ j, IsNormSumIntegralEqPred σ m (s j) t < ⊤) → IsAbelianHeightsPropPred28 m (finPlaceNormSumDef σ m s t))

def IsMatrixDetLogExistsPred : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → IsAbelianHeightsPropPred28 m N → 0 < submoduleMatrixDetDef m N ∧ submoduleMatrixDetDef m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → submoduleMatrixDetDef m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * submoduleMatrixDetDef m N) ∧
  submoduleMatrixDetDef m (fun c => N (star c)) = submoduleMatrixDetDef m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (submoduleMatrixDetDef m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (submoduleMatrixDetDef m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def Bounded2 : Prop := SchemesCurvesStruct114 fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, SmoothCurve.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def MvpolyPolyIdealStruct34 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : NodeRing b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def IsFinPlacePropPred6 (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → IsNodal δ → P A δ q

def IsIdealIffPred18 : Prop := IsFinPlacePropPred6 fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → MvpolyPolyIdealStruct34 q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def IsWittPropPred : Prop := IsFinPlacePropPred6 fun A {_ B} _ _ _ _ _ δ q => IsDualising δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, MvpolyPolyIdealStruct34 q (π ^ m)

def IdealSchemeStruct48 : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (IsNode f y b ↔ MvpolyPolyIdealStruct34 (hU.primeIdealOf y).asIdeal b)

def IsTensorLiouvilleEventuallyPred : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), IsNodalChart f U θ →
  IsNodalChart f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, IsUnitAt y c ∧ θ = c • θ'

def IsIdealIffPred16 : Prop := IsSchemePropPred8 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, IsChart f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def PointBounds : Prop := IsSchemePropPred8 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), AbelianHeightsStateNs.sum_eq_lem_44 o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (AbelianHeightsStateNs.sum_eq_lem_44 p)).hom.FormallySmooth} ↪
    Node2 f P.asIdeal, ∀ p, AbelianHeightsStateNs.sum_eq_lem_44 (e p).1.1 = AbelianHeightsStateNs.sum_eq_lem_44 p.1

def IsArtinGaloisExistsPred284 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), IsStable C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (Local2 l))) (j : C.X ⟶ 𝒴)
      (e : Node2 f l.asIdeal ↪ Node2 g (IsLocalRing.maximalIdeal _)), IsStable C g j ∧ ∀ q, (e q).1.2 = q.1.2

def IsSchemesCurvesEqPred370 : Prop := FinPlaceStruct12
def IsArtinGaloisEqPred2170 : Prop := SchemesCurvesStruct166 → FinPlaceStruct12 → CoreArithmeticNs1798
def MatrixLinearNs550 : Prop := FinPlaceStruct12 → WittSubspaceNs16
def IsCoreArithmeticEqPred2326 : Prop := FinPlaceStruct12 → WittSubspaceNs16 → PolynomialRingsStruct8
def IsWittSubspaceEqPred1540 : Prop := SchemesCurvesStruct166 → Bounded2
def IsSchemesCurvesEqPred170 : Prop := IsMatrixDetLogExistsPred
def IsSchemesCurvesEqPred216 : Prop := SchemesCurvesStruct166 → IsSchemesCurvesLtPred6
def IsSchemesCurvesEqPred238 : Prop := SchemesCurvesStruct166 → IsDiffOnDiffMatrixEventuallyPred
def IsSchemesCurvesEqPred94 : Prop := SchemesCurvesStruct166 → IntegralPoints
def IsSchemesCurvesEqPred254 : Prop := IdealSchemeStruct48
def IsSchemesCurvesEqPred356 : Prop := SchemesCurvesStruct166 → Integral → IsIdealIffPred16
def IsCoreArithmeticEqPred2370 : Prop := SchemesCurvesStruct166 → Integral → IsIdealIffPred16 → IsIdealIffPred18 → IsWittPropPred → IdealSchemeStruct48 → NodeIdentities
def IsMatrixLinearEqPred1636 : Prop := SchemesCurvesStruct166 → Integral → NodeIdentities → PointBounds
def IsArtinGaloisEqPred152 : Prop := SchemesCurvesStruct166 → Integral → IsIdealIffPred16 → IsTensorLiouvilleEventuallyPred → IsArtinGaloisExistsPred284

end Arithmetic2.Parshin.SchemeSetting
