import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34
import Proofs.MatrixLinear.MatrixLinearNs642CombinatoricsGraphNs30

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642
open Matrix Complex CoreArithmeticNs192 CoreArithmeticNs192.ConvexMeasureNs1588
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def coeff_abs_eq_zero_lem (τ : ArtinGaloisNs1088 g) : ℝ := 1 + ((artinGaloisDef_132 τ)ᵀ * artinGaloisDef_132 τ).trace
def IsNormAbsExistsPred8 (𝔥 : Lie g) : Set (ArtinGaloisNs1088 g → ℂ) := {f | ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ IsAbsExistsPred6 𝔥, ‖f τ‖ ≤ C * coeff_abs_eq_zero_lem τ ^ n}
def PolynomialRingsNs300 (𝔥 : Lie g) : Subgroup (IsMultiplicativeSpectrumPoint g) := Subgroup.closure {δ | MatrixLinearNs1586 𝔥 (matrixMatrixDef_34 δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) (j : G → ArtinGaloisNs1088 g → ℂ) (ν : ArtinGaloisNs1088 g → ℝ)
def CoreArithmeticNs3786 : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ PolynomialRingsNs300 𝔥, ∀ τ ∈ IsAbsExistsPred6 𝔥, a γ τ = arithmeticAction δ.1 τ
def CoreArithmeticNs3878 : Prop := ∃ Λ : Subgroup (PolynomialRingsNs300 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ IsAbsExistsPred6 𝔥, a γ τ = arithmeticAction δ.1.1 τ
def ArtinGaloisStruct252 : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ IsAbsExistsPred6 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * coeff_abs_eq_zero_lem τ ^ n ∧ ν τ ^ n * coeff_abs_eq_zero_lem τ ≤ C
structure ArtinGaloisNs2300 : Prop where
  sp : MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔥
  ne : (IsAbsExistsPred6 𝔥).Nonempty
  mul : ∀ τ ∈ IsAbsExistsPred6 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ IsAbsExistsPred6 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  artin_galois_prop_lem_1672 : ∀ γ, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) (j γ) ∧ ∀ p q, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ IsAbsExistsPred6 𝔥, artinGaloisDef_132 (a γ τ) = ψ (artinGaloisDef_132 τ)
  threeSiteGhzOrWittVar : ∀ γ, ∀ τ ∈ IsAbsExistsPred6 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : ArtinGaloisStruct252 𝔥 ν
  ker : {γ | ∀ τ ∈ IsAbsExistsPred6 𝔥, a γ τ = τ}.Finite
  up : CoreArithmeticNs3786 𝔥 a
def IsNormAbsExistsPred14 (Γ : Subgroup G) : Set (ArtinGaloisNs1088 g → ℂ) := {f | ∃ k : ℕ, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ IsAbsExistsPred6 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ IsAbsExistsPred6 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def DiffOnDiffAnalyticStruct : Prop := ∀ g (𝔥 : Lie g) τ₀, ConvexMeasureNs1540 𝔥 τ₀ → (∀ f, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ IsAbsExistsPred6 𝔥}) ∧
  ∀ (ι : Type) (f : ι → ArtinGaloisNs1088 g → ℂ), (∀ i, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ IsAbsExistsPred6 𝔥, coeff_abs_eq_zero_lem τ ≤ R → ‖f i τ‖ ≤ u i) →
      ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) fun τ => ∑' i, f i τ
def IsComplexAnalyticIffPred14 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j ν, ArtinGaloisNs2300 𝔥 a j ν → ∀ Γ W,
  Closed2 (IsAbsExistsPred6 𝔥) (IsNormAbsExistsPred14 𝔥 a j ν Γ) W ↔ Closed2 (IsAbsExistsPred6 𝔥) (IsNormAbsExistsPred8 𝔥) W ∧ IsAbsExistsPred10 a Γ W = W
def IsComplexAnalyticEqPred94 : Prop := DiffOnDiffAnalyticStruct → IsComplexAnalyticIffPred14
def IsDetIffPred8 : Prop := ∀ g (𝔥 : Lie g) τ₀, ConvexMeasureNs1540 𝔥 τ₀ →
  SchemesCurvesNs262 𝔥 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed2 (IsAbsExistsPred6 𝔥) (IsNormAbsExistsPred8 𝔥) W ∧ IsAbsExistsPred10 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) Γ W = W
def matrix_linear_eq_lem_11002 : Prop := IsPolynomialRingsExistsPred286 → IsComplexAnalyticIffPred14 → IsDetIffPred8
def PolynomialRingsNs1144 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w, SchemesCurvesNs262 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → MatrixLinearNs2372.F.ArtinGaloisStruct628 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) ∧ ∀ τ ∈ IsAbsExistsPred6 𝔥,
    ZilberPinkHolds (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) (WittSubspaceNs904 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (finrankDef_12 𝔥 τ)
def IsPolynomialRingsEqPred982 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j ν, ArtinGaloisNs2300 𝔥 a j ν → CoreArithmeticNs3878 𝔥 a →
  ∀ τ ∈ IsAbsExistsPred6 𝔥, ZilberPinkHolds (IsAbsExistsPred6 𝔥) (IsNormAbsExistsPred14 𝔥 a j ν ⊤) (WittSubspaceNs904 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (finrankDef_12 𝔥 τ)
def IsArtinGaloisEqPred972 : Prop := IsComplexAnalyticIffPred14 → IsDetIffPred8 → PolynomialRingsNs1144 → IsPolynomialRingsEqPred982

namespace CombinatoricsGraphNs30
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ} (c : CombinatoricsGraphNs30 L J₀ g m)
def rho (R : Type) [Field R] (x : Fin n → R) : AbelianHeightsNs14 g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def matrixLinearDef_28 (x : Fin n → ℝ) : AbelianHeightsNs14 g ℝ := (2 : ℝ) • c.rho ℝ x + ∑ k, c.t k • toR (c.z k)
def complexAnalyticDef_2 : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def ArtinGaloisNs2824 (τ : ArtinGaloisNs1088 g) (x : Fin n → ℝ) : Prop := τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2 ∧ MatrixLinearNs2372.artinGaloisDef_132 τ = c.matrixLinearDef_28 x
def ConvexMeasureNs1594 {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) : Prop := ∀ γ τ x, c.ArtinGaloisNs2824 τ x → c.ArtinGaloisNs2824 (a γ τ) (PureShimura.arithmeticAction γ.1 x)
end CombinatoricsGraphNs30
def CoreArithmeticNs186 (P : ∀ {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}, CombinatoricsGraphNs30 L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : MatrixMatrixSumStruct n) J₀ (c : CombinatoricsGraphNs30 L J₀ g m), J₀ ∈ matrix_linear_nonempty_lem_12 L → P c

def IsMvpolyPolySumExistsPred10 : Prop := CoreArithmeticNs186 fun {_ n m L J₀} c => ConvexMeasureNs1540 c.complexAnalyticDef_2 c.τ₀ ∧ c.ArtinGaloisNs2824 c.τ₀ J₀ ∧ matrixLinearDef_510 L J₀ = finrankDef_12 c.complexAnalyticDef_2 c.τ₀ ∧ (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.complexAnalyticDef_2 ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.rho ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.rho R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.rho R (ad L R x *ᵥ y) = c.rho R x * c.rho R y - c.rho R y * c.rho R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * matrix_linear_mem_lem_2370 L R + matrix_linear_mem_lem_2370 L R * ad L R x = 0
def IsPolynomialRingsExistsPred100 : Prop := CoreArithmeticNs186 fun {_ _ _ L J₀} c => ∀ τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2, ∃ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, c.ArtinGaloisNs2824 τ x
def IsMatrixLinearExistsPred158 : Prop := CoreArithmeticNs186 fun {_ _ _ L J₀} c => ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∃ τ, c.ArtinGaloisNs2824 τ x
def MvpolyPolyCoeffStruct60 : Prop := CoreArithmeticNs186 fun {g _ _ L J₀} c => ∃ (B : ArtinGaloisNs1088 g → MatrixLinearNs718 L J₀) (T : MatrixLinearNs718 L J₀ → Fin g → Fin g → ℂ) (d : MatrixLinearNs718 L J₀ → ℂ),
  (∀ p q, ComplexAnalyticNs154 (IsAbsExistsPred6 c.complexAnalyticDef_2) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, IsFrame L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, IsFrame L J₀ x F} ∧ ∀ τ x, c.ArtinGaloisNs2824 τ x → IsFrame L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B c.τ₀) ∧
    ∀ F, IsFrame L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def IsDetNormEqPred : Prop := CoreArithmeticNs186 fun {g _ _ L J₀} c => ∀ B : ArtinGaloisNs1088 g → MatrixLinearNs718 L J₀, (∀ τ x, c.ArtinGaloisNs2824 τ x → IsFrame L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B c.τ₀)) →
  ArtinGaloisStruct252 c.complexAnalyticDef_2 fun τ => ‖((of (B τ))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B τ)).det‖
def IsAbsMemPred8 : Prop := CoreArithmeticNs186 fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g),
  (∀ γ ∈ Γ, IsMatrixLinearEqPred634 L J₀ γ) → c.ConvexMeasureNs1594 a → CoreArithmeticNs3786 c.complexAnalyticDef_2 a ∧ {γ | ∀ τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2, a γ τ = τ}.Finite
def IsArtinGaloisEqPred2246 : Prop := CoreArithmeticNs186 fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g),
  SchemesCurvesGaloisNs L J₀ Γ → c.ConvexMeasureNs1594 a → CoreArithmeticNs3878 c.complexAnalyticDef_2 a
def IsPolynomialRingsEventuallyPred2 : Prop := CoreArithmeticNs186 fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.complexAnalyticDef_2, ∀ τ x, c.ArtinGaloisNs2824 τ x → (τ ∈ IsAbsExistsPred6 𝔨 ↔ x ∈ PureShimura.IsAbsExistsPred6 L J₀ U)) ∧
  (∀ 𝔨 ≤ c.complexAnalyticDef_2, (IsAbsExistsPred6 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.ArtinGaloisNs2824 τ x → (τ ∈ IsAbsExistsPred6 𝔨 ↔ x ∈ PureShimura.IsAbsExistsPred6 L J₀ U)) ∧
  ∀ γ, IsMatrixLinearEqPred634 L J₀ γ → ∃ (φ : c.complexAnalyticDef_2 ≃ₗ⁅ℚ⁆ c.complexAnalyticDef_2) (ψ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ), (∀ A : c.complexAnalyticDef_2, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.matrixLinearDef_28 (PureShimura.arithmeticAction γ x) = ψ (c.matrixLinearDef_28 x)
def IsMatrixLinearEqPred1968 : Prop := DiffOnDiffAnalyticStruct → IsPolynomialRingsEqPred982 → IsMvpolyPolySumExistsPred10 → IsPolynomialRingsExistsPred100 → IsMatrixLinearExistsPred158 → MvpolyPolyCoeffStruct60 → IsDetNormEqPred → IsAbsMemPred8 → IsArtinGaloisEqPred2246 → IsPolynomialRingsEventuallyPred2 → ZilberPink

end MatrixLinearNs642
