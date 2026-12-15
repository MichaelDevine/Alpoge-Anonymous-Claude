import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMvpolyPolyExistsPred238 : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def IsPolynomialRingsExistsPred376 : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : CoreArithmeticNs30 g M m) t, ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def IsMvpolyPolyCardExistsPred38 : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ CoreArithmeticNs1650 T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ CurveReduction.deg_ne_lem T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : MatrixLinearNs1428.ComplexAnalyticNs60 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    MatrixLinearNs1270 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : mvpolyPolyDef_588 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      MatrixLinearNs1428.zmodDef_250 (Q.P k) (mvpolyPolyDef_574 fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[CoreArithmeticNs98 T] L) k, σ (b k) ≠ b k → ∃ x ∈ mvpolyPolyDef_588 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * mvpolyPolyDef_146 T J) ^ i
def IsPolynomialRingsExistsPred26 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    CoreArithmeticNs1474 I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = mvpolyPolyDef_574 (fun i => val ev (T i)) ∧ lin_indep_iff_of_mvpoly_poly_lem p.2 = τ ∧ matrix_linear_iff_of_mvpoly_poly_lem_2 p.2 = τ' ∧ p.2.2 = S
def IsMvpolyPolyExistsPred232 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ → IsMvpolyPolyExpExistsPred16 c Y 𝒮
def IsPolynomialRingsExistsPred498 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition g L), ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.ConvexMeasureSitesNs2 I c₀ l ξ →
  (∀ k, G.ζ k ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧ 2 ^ g * N * G.U' a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) ∧ ∀ i, CoreArithmeticNs1650 T (x i) (X ^ c) (2 ^ X ^ c)
def IsArtinGaloisExistsPred248 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition g L), ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.ConvexMeasureSitesNs2 I c₀ l ξ →
  FiniteDimensional (CoreArithmeticNs98 T) (G.K T ξ) ∧ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ≤ (X + l) ^ c

end MatrixLinearNs2372.ComplexAnalyticNs108
