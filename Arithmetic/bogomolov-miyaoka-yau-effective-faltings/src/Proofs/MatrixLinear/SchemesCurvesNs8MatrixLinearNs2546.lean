import Proofs.WittSubspace.MilnorWoodDivisorDisc
import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
open MatrixLinearNs110
open Genus.PolynomialRingsNs50 (ConvexMeasureNs20)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def MatrixLinearNs2546 {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def IsSubmoduleCoeffIffPred6 (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def IsMatrixLinearExistsPred304 {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def ArtinGaloisDefsNs : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), MatrixLinearNs2546 j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    MatrixLinearNs2546 j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def MatrixLinearStruct208 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), MatrixLinearNs2546 j → IsPointedCurve g A → IsPointedCurve g A'

def FinPlaceSubmoduleStruct : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → MatrixLinearNs2546 j → IsPointedCurve g A → v ∈ InjSurjStruct L {w} →
  IsSubmoduleCoeffIffPred6 g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    IsSubmoduleCoeffIffPred6 g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def IsNcardExistsPred38 : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), IsPointedCurve g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def CoreArithmeticNs214 : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def FinPlaceIdealSubmoduleStruct : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    IsMatrixLinearExistsPred304 χ B v

def FinPlaceGaloisIdealStruct4 : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ InjSurjStruct L {w}, IsMatrixLinearExistsPred304 χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def MatrixLinearStruct238 : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, MatrixLinearNs2546 j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → IsMarkedDisc g χ' v ι' μ → ∃ ι, IsDivisorDisc g χ v ι μ

def ArtinGaloisNs2940 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  MarkedHeightAt g n (r * n.factorial) ε B → DivisorHeightAt g n r ε (B + 2 * r * n.factorial)

def IsMatrixLinearEqPred206 : Prop := ConvexMeasureNs20 → ArtinGaloisDefsNs → MatrixLinearStruct208
def IsMatrixLinearEqPred1556 : Prop := ConvexMeasureNs20 → FinPlaceInjStruct4 → ArtinGaloisDefsNs → FinPlaceSubmoduleStruct
def IsMatrixLinearEqPred1972 : Prop := ConvexMeasureNs20 → IsNcardExistsPred38
def IsMatrixLinearEqPred428 : Prop := FinPlaceInjStruct4 → FinPlaceGaloisIdealStruct2 → ArtinGaloisDefsNs → MatrixLinearStruct208 → FinPlaceSubmoduleStruct → IsNcardExistsPred38 →
  CoreArithmeticNs214 → FinPlaceIdealSubmoduleStruct → FinPlaceGaloisIdealStruct4 → MatrixLinearStruct238 → ArtinGaloisNs2940

theorem matrix_linear_prop_lem_1330 (ext : ArtinGaloisDefsNs) (polynomial_rings_mem_of_has_deriv_deriv_lem : IsMatrixLinearEqPred206) (model : IsMatrixLinearEqPred1556) (finrankDef_16 : IsMatrixLinearEqPred1972)
    (split : CoreArithmeticNs214) (IsMatrixLePred24 : FinPlaceIdealSubmoduleStruct) (discr_log_prime_le_lem : FinPlaceGaloisIdealStruct4) (matrix_linear_eq_lem_10600 : MatrixLinearStruct238)
    (last : IsMatrixLinearEqPred428) (c : ConvexMeasureNs20) (sums : FinPlaceInjStruct4) (sumDef_50 : FinPlaceGaloisIdealStruct2) : ArtinGaloisNs2940 :=
  last sums sumDef_50 ext (polynomial_rings_mem_of_has_deriv_deriv_lem c ext) (model c sums ext) (finrankDef_16 c) split IsMatrixLePred24 discr_log_prime_le_lem matrix_linear_eq_lem_10600

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
