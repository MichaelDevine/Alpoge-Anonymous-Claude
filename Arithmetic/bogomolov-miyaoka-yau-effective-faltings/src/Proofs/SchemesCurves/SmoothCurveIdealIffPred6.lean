import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg
import Proofs.SchemesCurves.SmoothCurveVanishesAt

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open Arithmetic2.MilnorWood.Field (IsArtinGaloisExistsPred56 ArtinGaloisStruct466)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def IsIdealValIffPred6 (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def ArtinGaloisNs2378 (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def IsIdealValLtPred [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsMatrixLinearEqPred1266 (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ IsFinrankEventuallyPred κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def IsSchemesCurvesLtPred (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  IsMatrixLinearEqPred1266 g w φ ∧ IsArtinGaloisExistsPred56 j φ.1 ∧ (j φ.1).order < 0

def IsSchemesCurvesPropPred118 (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), IsSchemesCurvesLtPred g w j φ ∧ IsIdealValIffPred6 (convex_measure_eq_lem_122 O φ.1) T

end

def IsFinPlaceAbsSchemeExistsPred {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = localRing y}

def IsFinPlacePropPred6 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    IsFinrankEventuallyPred F K g → (∃ t, (j t).order = 1) → P g w O j

structure SchemesCurvesStruct280 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378 M.artin_galois_iff_of_mvpoly_poly_lem_72 (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  generic : ArtinGaloisStruct650 (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.PolynomialRingsStruct14 Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ ArtinGaloisStruct650 B'

def IsFinrankIffPred10 : Prop := ArtinGaloisStruct466 fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), IsArtinGaloisExistsPred56 j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ convex_measure_eq_lem_122 k y ↔ IsArtinGaloisExistsPred56 j f

def SchemesCurvesStruct136 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → IsFinrankEventuallyPred k K 0 ∧ convex_measure_eq_lem_122 k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, IsFinrankEventuallyPred k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → IsArtinGaloisExistsPred56 j u ∧ (j u).order = -1

def CoreArithmeticNs3258 : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), IsMatrixLinearEqPred1266 g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), Genus.IsCoeffEqZeroPred6 μ Φ ∧
    (∀ f, IsArtinGaloisExistsPred56 j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, IsArtinGaloisExistsPred56 j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → IsSchemesCurvesLtPred g w.1 j f)

def IsSchemesCurvesMemPred22 : Prop := IsFinPlacePropPred6 fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), IsMatrixLinearEqPred1266 g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (convex_measure_eq_lem_122 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def IsCoeffIffPred2 : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), IsSchemesCurvesLtPred g w.1 j φ →
  (∀ f, f ∈ convex_measure_eq_lem_122 O φ.1 ↔ IsArtinGaloisExistsPred56 j f ∧ f ∈ V) ∧ Algebra.adjoin F (convex_measure_eq_lem_122 O φ.1 : Set K) = convex_measure_eq_lem_122 F φ.1 ∧
    (∀ f ∈ convex_measure_eq_lem_122 F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ convex_measure_eq_lem_122 O φ.1) ∧
      ∃ s : convex_measure_eq_lem_122 O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def IsSurjAbsMemPred : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), IsMatrixLinearEqPred1266 g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ convex_measure_eq_lem_122 O φ.1} = convex_measure_eq_lem_122 κ (ρ φ)

def IsSchemesCurvesExistsPred86 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (W : ValuationSubring M.K), IsIdealValLtPred M.O W →
  ∃ Q A, MatrixLinearStruct96 Γ Q A ∧ Dominates W (A : Set M.K)

def IsIdealValExistsPred : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) Q A (T : Set (ValuationSubring M.K)), MatrixLinearStruct96 Γ Q A →
  ArtinGaloisNs2378 M.artin_galois_iff_of_mvpoly_poly_lem_72 T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def IsIdealValIffPred4 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) P₀ T B, SchemesCurvesStruct280 Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, IsIdealValLtPred M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, MatrixLinearStruct96 Γ Q A →
    Dominates W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def IsValExistsPred92 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) P₀ T B, SchemesCurvesStruct280 Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, IsIdealValLtPred M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, IsIdealValLtPred M.O W → W.valuation (y - b) < 1

def IsIrredExistsPred : Prop := SchemesCurvesStruct200 fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def IsSchemesCurvesEqPred338 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) P₀ T B, SchemesCurvesStruct280 Γ P₀ T B → IsIdealValIffPred6 B T

def IsSchemesCurvesIffPred14 : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), IsAbsExistsPred288 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → ArtinGaloisNs2378 𝒜 (insert P₀ T) → IsSchemesCurvesPropPred118 g w.1 O j T

def IsIdealValIffPred2 : Prop := IsFinPlacePropPred6 fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff j)), (∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    IsSchemesCurvesPropPred118 g w.1 O j T → DivisorReduction g I w.1

def IsSubmoduleCoeffIffPred : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : regularOff j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (regularOff j)), IsDisc g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (regularOff j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    IsSchemesCurvesLtPred g w.1 j φ ∧ ∀ f (a : regularOff j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def IsIdealValIffPred : Prop := IsFinPlacePropPred6 fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff j)), (∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    DivisorReduction g I w.1 → IsSchemesCurvesPropPred118 g w.1 O j T

def DiscrStruct : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def IsSchemesCurvesExistsPred52 : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ IsSchemesCurvesLtPred g w.1 j φ ∧ convex_measure_eq_lem_122 O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), IsSchemesCurvesLtPred g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ convex_measure_eq_lem_122 O φ.1 = Algebra.adjoin O {y}

def IsValIffPred8 : Prop := IsFinPlacePropPred6 fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (IsSchemesCurvesPropPred118 g w.1 O j T ↔ ArtinGaloisNs3078 f w)

def WittSubspaceVanishingNs2 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = localRing y → (∀ f, VanishesAt y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def IsSchemesCurvesExistsPred114 : Prop := IsPolynomialRingsPropPred62 fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (constants_2 t a) = algebraMap F C.field a) ∧ ∀ y, e '' localRing (i y) = localRing y

def ClosedAbsSchemeStruct : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (constants_2 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    IsAbsExistsPred288 𝒜 ∧ ArtinGaloisNs2378 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing y}

def SchemesCurvesStruct230 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (O : ValuationSubring F)
  (φ : C.field) (G : CoreArithmeticNs3992 O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (convex_measure_eq_lem_122 O φ).val.toRingHom ≫ G.a

def IdealPrimeValStruct2 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring F) (φ : C.field)
  (G : CoreArithmeticNs3992 O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (convex_measure_eq_lem_122 O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = localRing y →
    (∀ p : PrimeSpectrum (convex_measure_eq_lem_122 O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (convex_measure_eq_lem_122 O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def IdealClosedPrimeStruct : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : CoreArithmeticNs3992 R φ)
  (J : Ideal (convex_measure_eq_lem_122 R φ)) (s : convex_measure_eq_lem_122 R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (convex_measure_eq_lem_122 R φ ⧸ J) →
  Algebra.Etale R (convex_measure_eq_lem_122 R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (convex_measure_eq_lem_122 R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (convex_measure_eq_lem_122 R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def IsFinPlacePropPred (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → IsArtinGaloisIffPred116 P.x j → Q P w O j

def IsSchemesCurvesEqPred246 : Prop := IsFinPlacePropPred fun P w O j => P.IsMvpolyPolyPropPred52 O → IsSchemesCurvesPropPred118 P.C.genus w.1 O j (IsFinPlaceAbsSchemeExistsPred (P.Δ : Set P.C.X))

def IsSchemesCurvesEqPred248 : Prop := IsFinPlacePropPred fun P w O j => IsSchemesCurvesPropPred118 P.C.genus w.1 O j (IsFinPlaceAbsSchemeExistsPred (P.Δ : Set P.C.X)) → P.IsMvpolyPolyPropPred52 O

end Arithmetic2.SmoothCurve
