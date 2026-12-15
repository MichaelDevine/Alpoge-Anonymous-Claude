import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGaloisNs950
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMvpolyPolyTotDegExistsPred44 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  ConvexMeasurePermNs τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (CoreArithmeticNs1070 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < CoreArithmeticNs1070 ∧ CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → X ^ c < l →
    ∃ (G : GeneralPosition g L) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T →+* ℂ) (O : ValuationSubring L), ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ∧
      G.ConvexMeasureSitesNs2 I c₀ l ξ ∧ G.IsArtinGaloisEqPred476 c₀ l (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16) τ τ' ∧ CoreArithmeticNs82 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 → IsArtinGaloisExistsPred496 (ξ I.ζ) G.U G.U' (mvpoly_poly_coeff_ne_zero_lem O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[CoreArithmeticNs98 T] L), B.card * K ≤ c * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ∧ IsSaturated O B ∧
        ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 →
          CoreArithmeticNs170 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (mvpoly_poly_coeff_ne_zero_lem O σ) t → tensor_liouville_le_lem_2 (G.K T ξ) σ ∈ B
def IsFinrankPrimeValExistsPred6 : Prop := ∀ g M m, ConvexMeasureSitesNs g M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 30 R₀ ∧
  ∀ (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (t : SchemesCurvesNs588 g M) (τ τ' : ArtinGaloisNs1088 g)
  (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (v' : ℕ → PlacedSiteTensor g ℤ) (𝒬 : Finset ℕ),
  ArtinGaloisNs1958 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → CoreArithmeticNs3660 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O t) →
  ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def IsWittSubspaceExistsPred94 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 34 R₀ ∧
  ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M) (y : MatrixLinearNs1568 g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) →
  IsComplexAnalyticMemPred8 𝔥 τ → SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs1728 O σ ∧ ∃ c, σ (y c) ≠ y c) →
  ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end MatrixLinearNs2372.ComplexAnalyticNs108
