import Proofs.WittSubspace.ParshinArtinGaloisNs846
import Proofs.SchemesCurves.SmoothCurveSumEq44

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure SchemesCurvesStruct36 : Prop where
  IsCombinatoricsGraphIffPred16 : CMFieldProperties
  centre : SmoothCurve.CoreArithmeticNs2600
  sections : IsWeightedHomogPrimeTotDegExistsPred
  val_fld_1654 : SchemesCurvesNs184
  val_fld_6552 : IsSchemesCurvesEqPred152
  val_fld_2422 : ArtinGaloisNs418
  val_fld_248 : SchemesCurvesStruct134
  val_fld_1014 : SchemesCurvesStruct102
  val_fld_748 : IsSchemesCurvesLtPred18
  powers : IsArtinGaloisLePred26
  val_fld_2046 : IsSchemesCurvesIffPred6
  IsMvpolyPolyExistsPred114 : SchemesCurvesNs322
  standard : IsFinrankSubmoduleValIffPred
  val_fld_3836 : ValAbsStruct8
  val_fld_90 : IsFinrankEqPred18
  artinGaloisDef_1588 : CoreArithmeticNs1800
  rank : AbelianHeightsStateNs.ConvexMeasureNs60
  cramer : AbelianHeightsStateNs.MatrixLinearNs724
  MatrixLinearNs2090 : AbelianHeightsStateNs.PolynomialRingsNs1664
  val_fld_1264 : AbelianHeightsStateNs.SchemesCurvesNs642

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def WittSubspaceWeightNs2 (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure ConvexMeasureStruct14 (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  mvpoly_poly_exists_lem_126 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  schemes_curves_eq_lem_248 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurve.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurve.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def PolynomialRingsNs2168 (h : Fin n → K) : Prop :=
  ∀ W, WittSubspaceWeightNs2 O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure IsAbsExistsPred288 (ν : ℕ) : Prop where
  patch : ∀ i, ConvexMeasureStruct14 O d (B i) (θ i)
  cover : ∀ W, WittSubspaceWeightNs2 O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ PolynomialRingsNs2168 O d B θ ch (∑ k, a k • h k)

def MatrixLinearNs2330 (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, SmoothCurve.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def LinearRecurrenceNs4 (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, MatrixLinearNs2330 d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def ArtinGaloisStruct466 (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def IsSchemesCurvesPropPred84 (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F ArtinGaloisStruct462]
    [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] (_ : Frame ArtinGaloisStruct462 K), Derivation F K₀ K₀ → Prop) : Prop :=
  SchemesCurvesStruct114 fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) (d : Derivation F K₀ K₀),
    adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def ArtinGaloisCoreNs : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def InjStruct12 : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → IsNodal δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def IdealPrimeStruct12 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def LinIndepCardStruct : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def CardNatDegStruct : Prop := ArtinGaloisStruct466 fun {F K} _ _ _ _ O d => ∀ B θ, ConvexMeasureStruct14 O d B θ →
  (∃ W : ValuationSubring K, WittSubspaceWeightNs2 O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def CombinatoricsGraphNs40 : Prop := ArtinGaloisStruct466 fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, IsAbsExistsPred288 O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, MatrixLinearNs2330 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, LinearRecurrenceNs4 O d B θ w G

def CombinatoricsGraphNs42 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def MvpolyPolyAbsStruct2 : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def Closed2 : Prop := ArtinGaloisStruct466 fun {_ K} _ _ _ _ O d => ∀ B θ, ConvexMeasureStruct14 O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, WittSubspaceWeightNs2 O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def CoreArithmeticNs1128 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_2 t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ localRing x ↔ f ∈ localRing (i x)) ∧
      ∀ y, (∀ a : O, (constants_2 t a)⁻¹ ∈ localRing y) → y ∈ Set.range i

def SchemeStruct70 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (constants_2 t a) = algebraMap F C.field a) → (∀ x f, e f ∈ localRing x ↔ f ∈ localRing (i x)) →
  (∀ y, (∀ a : O, (constants_2 t a)⁻¹ ∈ localRing y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' submoduleDef_2 U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, SmoothCurve.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, SmoothCurve.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def ConvexMeasureNs1584 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_2 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart t U θ → ∃ B θ', ConvexMeasureStruct14 O d B θ' ∧ (B : Set C.field) = e '' submoduleDef_2 U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ submoduleDef_2 U, IsUnitAt y (e.symm (d (e b) / θ'))

def WittSubspaceNs1084 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → IsSchemeExistsPred8 C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), IsAbsExistsPred288 O d B θ ch ν

def SchemesCurvesStruct48 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F), O ≠ ⊤ →
  C.IsSchemesCurvesExistsPred4 O → IsSchemeExistsPred8 C O 0

def SchemesCurvesStruct162 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • power_2 F m (D F _ t) ∈ C.pluriforms ∅ m ↔ MatrixLinearNs2330 d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.forms ↔ MatrixLinearNs2330 d 1 φ) ∧
    ∀ (m : ℕ) φ v, IsLogarithmic (φ • power_2 F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def PolynomialRingsNs24 : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent ArtinGaloisStruct462 (algebraMap K₀ K ∘ e)

def IsSchemesCurvesIffPred38 : Prop := IsSchemesCurvesPropPred84 fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  MatrixLinearNs2330 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def IsFinrankLinIndepSubmoduleIffPred : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span ArtinGaloisStruct462 (algebraMap K₀ K '' {φ | MatrixLinearNs2330 d w φ}) ∧ finrank ArtinGaloisStruct462 (X.R 1 0) = genus ArtinGaloisStruct462 K ∧
    (2 ≤ w → 2 ≤ genus ArtinGaloisStruct462 K → ∃ e : Fin (dim (genus ArtinGaloisStruct462 K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, MatrixLinearNs2330 d w φ ↔ φ ∈ Submodule.span F (.range e))

def SchemesCurvesStruct98 : Prop := ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue ArtinGaloisStruct462 ℝ), adjoin ArtinGaloisStruct462 (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap ArtinGaloisStruct462 K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, IsArtinGaloisPropPred20 V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def IsSumIffPred22 : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, ConvexMeasureStruct14 O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), LinearRecurrenceNs4 O d B θ w G →
  ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → ArtinGaloisStruct462) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, IsArtinGaloisPropPred20 V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def IsFinPlaceIffPred2 : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : Plane F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ genus ArtinGaloisStruct462 K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.WittSubspaceNs42 F y ↔ y ∈ Set.range (algebraMap K₀ K)) → IsAbsExistsPred288 O d B θ ch ν → IsSubmoduleSumFinPlaceIffPred C X (genus ArtinGaloisStruct462 K) l ν

def IsPolyNormIntegralLePred2 : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial ArtinGaloisStruct462), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) p =
    Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      IsNormSumIntegralEqPred (σ.comp (algebraMap F ArtinGaloisStruct462)) m φ t

def IsSchemesCurvesLePred4 : Prop := IsSchemesCurvesPropPred84 fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F ArtinGaloisStruct462] (n : ℕ)
  (C : Plane F K n) (σ : ArtinGaloisStruct462 →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.WittSubspaceNs42 F y → y ∈ Set.range (algebraMap K₁ K)) → IsNormSumIntegralEqPred (σ.comp (algebraMap E ArtinGaloisStruct462)) m φ t ≤ 1 →
    IsPolyNormIntegralLePred C X σ m (algebraMap K₁ K φ)

def IsMvpolyPolyFinrankIffPred : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), MatrixLinearNs1476 n z G →
  ∃ C : Plane F K n, finrank ℚ F * C.H ≤ logHeightSuppCoeffDef G ∧ 0 ≤ C.H ∧ (∀ y, C.WittSubspaceNs42 F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E ArtinGaloisStruct462], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap ArtinGaloisStruct462 K (up a)), C.WittSubspaceNs42 E y

def SchemesCurvesStruct124 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • power_2 E m (D E _ t) = (s * c) • power_2 E m (D E _ t') ∧ ∀ σ, C.mass_2 σ m s t = IsNormSumIntegralEqPred σ m (s * c) t'

def TowerConstants : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), IsFunctionField F K₀ → IsFunctionField E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F ArtinGaloisStruct462) (_ : Algebra E ArtinGaloisStruct462) (_ : Algebra ArtinGaloisStruct462 K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F ArtinGaloisStruct462 K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E ArtinGaloisStruct462 K) (_ : MatrixLinearNs232 ArtinGaloisStruct462 K)
    (X : Frame ArtinGaloisStruct462 K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def IsSchemesCurvesEqPred130 : Prop := ArtinGaloisCoreNs
def IsSchemesCurvesEqPred376 : Prop := SchemesCurvesStruct36 → InjStruct12
def IsSchemesCurvesEqPred314 : Prop := SchemesCurvesStruct36 → IdealPrimeStruct12
def IsSchemesCurvesEqPred154 : Prop := LinIndepCardStruct
def WittSubspaceNs1030 : Prop := SchemesCurvesStruct36 → ArtinGaloisCoreNs → CardNatDegStruct
def IsArtinGaloisEqPred548 : Prop := ArtinGaloisCoreNs → CardNatDegStruct → CombinatoricsGraphNs40
def IsSchemesCurvesEqPred176 : Prop := CombinatoricsGraphNs42
def IsSchemesCurvesEqPred348 : Prop := MvpolyPolyAbsStruct2
def ArtinGaloisNs2830 : Prop := ArtinGaloisCoreNs → MvpolyPolyAbsStruct2 → Closed2
def IsArtinGaloisEqPred710 : Prop := CoreArithmeticNs1128
def IsSchemesCurvesEqPred70 : Prop := SchemesCurvesStruct36 → SchemeStruct70
def IsSchemesCurvesEqPred40 : Prop := SchemesCurvesStruct36 → ArtinGaloisCoreNs → InjStruct12 → IdealPrimeStruct12 → CoreArithmeticNs1128 → SchemeStruct70 → ConvexMeasureNs1584
def IsMatrixLinearEqPred1614 : Prop := SchemesCurvesStruct36 → ArtinGaloisCoreNs → LinIndepCardStruct → ConvexMeasureNs1584 → WittSubspaceNs1084
def IsSchemesCurvesEqPred174 : Prop := SchemesCurvesStruct36 → ArtinGaloisCoreNs → SchemesCurvesStruct48
def IsSchemesCurvesEqPred34 : Prop := SchemesCurvesStruct36 → SchemesCurvesStruct162
def IsSchemesCurvesEqPred350 : Prop := SchemesCurvesStruct36 → PolynomialRingsNs24
def IsSchemesCurvesEqPred388 : Prop := LinearRecurrenceNs64 → SchemesCurvesStruct36 → IsSchemesCurvesIffPred38
def IsSchemesCurvesEqPred366 : Prop := LinearRecurrenceNs64 → PolynomialRingsNs24 → IsSchemesCurvesIffPred38 → IsFinrankLinIndepSubmoduleIffPred
def IsSchemesCurvesEqPred24 : Prop := SchemesCurvesStruct98
def IsSchemesCurvesEqPred320 : Prop := ArtinGaloisCoreNs → MvpolyPolyAbsStruct2 → PolynomialRingsNs24 → SchemesCurvesStruct98 → IsSumIffPred22
def IsSchemesCurvesEqPred88 : Prop := ArtinGaloisCoreNs → CombinatoricsGraphNs40 → CombinatoricsGraphNs42 → Closed2 → IsFinrankLinIndepSubmoduleIffPred → IsSumIffPred22 → IsFinPlaceIffPred2
def IsSchemesCurvesEqPred362 : Prop := SchemesCurvesStruct36 → IsPolyNormIntegralLePred2
def IsSchemesCurvesEqPred306 : Prop := LinearRecurrenceNs64 → SchemesCurvesStruct36 → IsPolyNormIntegralLePred2 → IsSchemesCurvesLePred4
def IsSchemesCurvesEqPred378 : Prop := PolynomialRingsNs24 → IsMvpolyPolyFinrankIffPred
def IsSchemesCurvesEqPred236 : Prop := SchemesCurvesStruct36 → SchemesCurvesStruct124
def IsArtinGaloisEqPred550 : Prop := LinearRecurrenceNs64 → SchemesCurvesStruct36 → TowerConstants
def WittSubspaceNs1038 : Prop := SchemesCurvesStruct36 → WittSubspaceNs1084 → SchemesCurvesStruct48 → SchemesCurvesStruct162 → PolynomialRingsNs24 → IsFinrankLinIndepSubmoduleIffPred → IsFinPlaceIffPred2 → IsSchemesCurvesLePred4 → IsMvpolyPolyFinrankIffPred →
  SchemesCurvesStruct124 → TowerConstants → (∀ g, 2 ≤ g → IsMvpolyPolyFinrankExistsPred72 g) → IsAbelianHeightsExistsPred270 → IsPrimeSpectrumFinrankLogExistsPred

end Arithmetic2.Parshin.Scheme
