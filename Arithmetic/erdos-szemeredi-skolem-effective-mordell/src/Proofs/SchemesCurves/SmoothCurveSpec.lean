import Proofs.SchemesCurves.SmoothCurveChart

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure CoreArithmeticNs3992 (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (convex_measure_eq_lem_122 R φ)) ⟶ X
  b : Spec (.of (convex_measure_eq_lem_122 R φ⁻¹)) ⟶ X
  val_fld_5124 : IsOpenImmersion a
  val_fld_4572 : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  abs_le_lem_908 : a ≫ t = spec (algebraMap R _)
  prop_fld_1838 : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := convex_measure_eq_lem_122 R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := convex_measure_eq_lem_122 R φ))).toRingHom) a b

def CoreArithmeticNs2600 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, constants_2 t a ∈ W) → ∃! x : X, Dominates W (localRing x)

def IsWeightedHomogPrimeTotDegExistsPred : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, constants_2 t a ∈ submoduleDef_2 U) ∧ (∀ f, f ∈ submoduleDef_2 U ↔ ∀ x ∈ U, f ∈ localRing x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ localRing x, ∃ s ∈ submoduleDef_2 U, s ≠ 0 ∧ s⁻¹ ∈ localRing x ∧ s * f ∈ submoduleDef_2 U) ∧
      ∀ W : ValuationSubring X.functionField, submoduleDef_2 U ⊆ W → ∃ x ∈ U, Dominates W (localRing x))

def SchemesCurvesNs632 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (constants_2 t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' submoduleDef_2 U ∧ IsChart B z

def PolynomialRingsStruct268 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (constants_2 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), IsAbsExistsPred288 𝒜

def IsPolynomialRingsPropPred62 (P : ∀ {F : Type} [Field F] (C : SmoothCurve F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def SchemesCurvesNs184 : Prop := IsPolynomialRingsPropPred62 fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (constants_2 t a) = algebraMap F C.field a

def IsSchemesCurvesEqPred152 : Prop := IsPolynomialRingsPropPred62 fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def ArtinGaloisNs418 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F), IsArtinGaloisExistsPred16 F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = localRing x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def SchemesCurvesStruct50 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def WittSubspaceNs60 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F),
  ∃ e : C.CoreArithmeticNs62 ≃ card_le_lem_860 F C.field, ∀ x, (e x).1.toSubring = localRing x.polynomial_rings_prop_lem_22

def SubmoduleStruct60 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (U V : C.X.Opens), C.AbelianHeightsNs8 U V →
  ∃ A B : Subalgebra F C.field, CoreArithmeticNs150 A B ∧ C.wittSubspaceDef_970 U = A.toSubmodule ∧ C.wittSubspaceDef_970 V = B.toSubmodule ∧
    C.wittSubspaceDef_970 (U ⊓ V) = (A ⊔ B).toSubmodule

def CoreArithmeticNs144 : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def MvpolyPolyIdealStruct : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ convex_measure_eq_lem_122 R φ ⊔ convex_measure_eq_lem_122 R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ convex_measure_eq_lem_122 R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := convex_measure_eq_lem_122 R φ) (b := convex_measure_eq_lem_122 R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := convex_measure_eq_lem_122 R φ) (b := convex_measure_eq_lem_122 R φ⁻¹))).toRingHom)

def ArtinGaloisNs760 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (CoreArithmeticNs3992 R φ)

def SchemesCurvesStruct70 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : CoreArithmeticNs3992 R φ), IsSeparated G.t

def SchemesCurvesNs276 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : CoreArithmeticNs3992 R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (convex_measure_eq_lem_122 R ψ)) → Smooth G.t)

def SchemesCurvesNs268 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : CoreArithmeticNs3992 O φ), φ ≠ 0 → ∃ (G' : CoreArithmeticNs3992 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def SchemesCurvesNs926 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : CoreArithmeticNs3992 F φ),
  IsFunctionField F K → Transcendental F φ → GeometricallyIntegral G.t

def SchemesCurvesNs670 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : CoreArithmeticNs3992 F φ),
  IsFunctionField F K → Transcendental F φ → ∃ (C : SmoothCurve F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.AbelianHeightsNs8 U V

def WittSubspaceNs524 : Prop := ∀ (g r : ℕ) (ε B : ℝ), PrimeSpectrumIdealNormIdealStruct8 g r ε B ↔ FinPlaceDiscrFinrankStruct10 g r ε B

def WittSubspaceAtPrimeNs : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → SmoothCurve F), n ≤ Nat.card ι ∧ ∀ (C' : SmoothCurve F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.IsSubmoduleExistsPred4 (C j)

end Arithmetic2.SmoothCurve
