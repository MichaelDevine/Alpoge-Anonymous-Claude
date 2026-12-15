module
public import Proofs.SchemesCurves.CompleteVarietiesPlace
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Module IsLocalRing Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

def schemesCurvesDef_680 {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def matrix_linear_eq_lem_128 {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def Dominates {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def SchemesCurvesSchemeNs {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def MatrixLinearNs764 : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (matrix_linear_eq_lem_128 δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (matrix_linear_eq_lem_128 δ fun m => schemesCurvesDef_680 δ (L m) h) ≠ 0 ∧
      ∏ m, v (schemesCurvesDef_680 δ (L m) h) ≤ v h * v (matrix_linear_eq_lem_128 δ fun m => schemesCurvesDef_680 δ (L m) h)

def CoreArithmeticNs2076 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def MatrixLinearNs1838 : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def CoreArithmeticNs2656 : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), Dominates O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ Dominates O' ρ' ∧ O'.comap ι = O

def MatrixLinearNs1660 : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (matrix_linear_eq_lem_128 δ p) →
    IsPartOfParameters z → ∃ l : Fin r ↪ Fin n, IsUnit (matrix_linear_eq_lem_128 (δ ∘ l) z)

def IdealValProdStruct : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), Dominates O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (matrix_linear_eq_lem_128 d p) →
  ρ h ≠ 0 → HasNormalCrossings h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = schemesCurvesDef_680 d L h) ∧ ρ (matrix_linear_eq_lem_128 d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (matrix_linear_eq_lem_128 d u))

def MatrixLinearNs558 : Prop := MatrixLinearNs764 → CoreArithmeticNs2076 → MatrixLinearNs1838 → CoreArithmeticNs2656 → MatrixLinearNs1660 →
  IdealValProdStruct

def SchemesCurvesNs524 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, PolynomialRingsNs314 x f → f ∈ O

def SchemesCurvesNs190 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → PolynomialRingsNs314 x f → ∃ a b : V.K, (∀ y ∈ U.1, PolynomialRingsNs314 y a ∧ PolynomialRingsNs314 y b) ∧ IsUnitAt x b ∧ b * f = a

def SchemesCurvesNs688 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), MvpolyPolyIdealStruct80 U t

def SchemesCurvesNs578 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, PolynomialRingsNs314 x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, Dominates O' (algebraMap (V.X.presheaf.stalk x) V.K)

def LinIndepSumStruct12 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), MvpolyPolyIdealStruct80 U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, PolynomialRingsNs314 x f →
      ∃ c : Fin V.dim → V.K, (∀ l, PolynomialRingsNs314 x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def SchemesCurvesNs846 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, PolynomialRingsNs314 x f → ∃ c : Fin V.dim → V.K, (∀ l, PolynomialRingsNs314 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def SchemesCurvesNs884 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k), Module.rank V.K Ω[V.K⁄k] = V.dim

def SchemesCurvesStruct272 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.SchemesCurvesNs8) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → MvpolyPolyIdealStruct80 U t → K.IsSchemesCurvesIffPred46 ω → K.IsSchemesCurvesMemPred18 U κ → D.IsClosedExistsPred2 →
  D.IsSchemesCurvesMemPred18 U h → SchemesCurvesSchemeNs O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • finrankSubmoduleMatrixDef (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = schemesCurvesDef_680 d L h) ∧
        1 ≤ O.valuation (h * matrix_linear_eq_lem_128 d u / ∏ i, u i)

def SchemesCurvesStruct44 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.SchemesCurvesNs8) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → MvpolyPolyIdealStruct80 U t → K.IsSchemesCurvesIffPred46 ω → K.IsSchemesCurvesMemPred18 U κ → SchemesCurvesSchemeNs O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • finrankSubmoduleMatrixDef (t ∘ I)

def SchemesCurvesNs422 : Prop := IdealValProdStruct → SchemesCurvesNs578 → LinIndepSumStruct12 → SchemesCurvesNs846 → SchemesCurvesNs884 →
  IsSumExistsPred68 → SchemesCurvesStruct272

def SchemesCurvesNs326 : Prop := SchemesCurvesNs578 → LinIndepSumStruct12 → IsSumExistsPred68 → SchemesCurvesStruct44

def SchemesCurvesNs150 : Prop := SchemesCurvesNs190 → LinIndepSumStruct12

end Arithmetic2.CompleteVarieties
