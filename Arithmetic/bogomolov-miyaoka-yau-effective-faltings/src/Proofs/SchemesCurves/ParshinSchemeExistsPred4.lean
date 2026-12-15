import Proofs.SchemesCurves.ParshinSchemePred10
import Proofs.SchemesCurves.SmoothCurveSumEq44

noncomputable section

namespace Arithmetic2.Parshin

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

def IsSchemeExistsPred4 : Prop := ∃ (C : SmoothCurve ℚ) (O : ValuationSubring ℚ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ ∧ 3 ≤ C.genus ∧ IsSchemePropPred10 C O 1 t i ∧ ¬IsSchemePropPred10 C O 0 t i

namespace ConvexMeasureNs34

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

structure SchemesCurvesStruct196 (ψ : K) (a : O[X]) : Prop where
  fin : Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)
  mvpoly_poly_exists_lem_126 : IsFractionRing (convex_measure_eq_lem_122 O ψ) K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] convex_measure_eq_lem_122 O ψ)
  deriv_sum_eq_of_coeff_lem : ∃ δ : Derivation O (convex_measure_eq_lem_122 O ψ) (convex_measure_eq_lem_122 O ψ), δ ≠ 0 ∧ IsDualising δ ∧ IsNodal δ ∧
    ∀ (k : Type) [Field k] [Algebra O k], Nonempty ({p : convex_measure_eq_lem_122 O ψ →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0})

def IsSchemesCurvesEqPred150 (x y : K) (a : F[X]) : Prop := Transcendental F x ∧ adjoin F {x, y} = ⊤ ∧ y ^ 2 = aeval x a ∧ y ∉ F⟮x⟯

end

def SchemesCurvesStruct216 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → IsSchemesCurvesEqPred150 x y (a.map O.subtype) → Squarefree a →
    ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y

def IdealDerivCoeffStruct : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → IsSchemesCurvesEqPred150 x y (a.map O.subtype) → Squarefree a →
  (∃ n, IsUnit (a.coeff n)) → Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) → SchemesCurvesStruct196 O x a

def IsFinPlaceFinrankExistsPred : Prop := ∀ a : ℚ[X], Squarefree a → a.natDegree = 8 → ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K)
  (x y : K), IsSchemesCurvesEqPred150 x y a ∧ IsSchemesCurvesEqPred150 x⁻¹ (y / x ^ 4) a.reverse ∧ IsFunctionField ℚ K ∧
    LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
      ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ core_arithmetic_eq_lem_2900 ℚ K

def ArtinGaloisNs1284 : Prop := ∃ (O : ValuationSubring ℚ) (_ : IsDiscreteValuationRing O) (a : O[X]), O ≠ ⊤ ∧ IsUnit (2 : O) ∧
  a.Monic ∧ a.natDegree = 8 ∧ Squarefree (a.map O.subtype) ∧ Squarefree a ∧ Squarefree a.reverse ∧
  Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) ∧ IsCoprime a.reverse a.reverse.derivative ∧
  (∀ (k : Type) [Field k] [Algebra O k] (c : k), aeval c a = 0 → aeval c a.derivative = 0 → c = 0) ∧
  ¬IsUnit (a.coeff 0) ∧ ¬IsUnit (a.coeff 1)

def IsArtinGaloisIffPred110 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime],
    Algebra.FormallySmooth A (Localization.AtPrime p) ↔ ∃ b, δ b ∉ p

def ArtinGaloisNs1844 : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B),
  CategoryTheory.CategoryStruct.comp j t = spec (algebraMap O B) → δ ≠ 0 → IsDualising δ → IsNodal δ →
    ∃ θ, IsNodalChart t j.opensRange θ

def DerivCoprimeNcardStruct : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (x : K) (a a' : O[X]), IsFunctionField F K → Transcendental F x → SchemesCurvesStruct196 O x a → SchemesCurvesStruct196 O x⁻¹ a' →
  IsCoprime a' a'.derivative → ∃ (C : SmoothCurve F) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳), Nonempty (C.field ≃ₐ[F] K) ∧ ∀ ν : ℕ, IsSchemePropPred10 C O ν t i ↔
      ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ ν

def IsSchemesCurvesEqPred214 : Prop := SchemesCurvesStruct216
def IsSchemesCurvesEqPred330 : Prop := AbelianHeightsStateNs.WittSubspaceStruct26 → SchemesCurvesStruct216 → IdealDerivCoeffStruct
def IsWittSubspaceEqPred508 : Prop := CoreArithmeticStruct334 → IsFinPlaceFinrankExistsPred
def IsSchemesCurvesEqPred312 : Prop := ArtinGaloisNs1284
def IsSchemesCurvesEqPred196 : Prop := AbelianHeightsStateNs.ConvexMeasureNs60 → AbelianHeightsStateNs.MatrixLinearNs724 → AbelianHeightsStateNs.IsIdealPrimeExistsPred → IsArtinGaloisIffPred110
def PolynomialRingsNs416 : Prop := AbelianHeightsStateNs.MatrixLinearNs724 → ArtinGaloisNs1844
def IsSchemesCurvesEqPred186 : Prop := CoreArithmeticStruct334 → IsArtinGaloisIffPred110 → ArtinGaloisNs1844 → DerivCoprimeNcardStruct
def IsSchemesCurvesEqPred284 : Prop := CoreArithmeticStruct334 → IdealDerivCoeffStruct → IsFinPlaceFinrankExistsPred → ArtinGaloisNs1284 → DerivCoprimeNcardStruct → IsSchemeExistsPred4

end ConvexMeasureNs34

end Arithmetic2.Parshin
