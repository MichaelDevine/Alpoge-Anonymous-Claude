import Proofs.MatrixLinear.ConvexMeasureNs1588MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs192AbsExistsPred10
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.CoreArithmeticNs1442
open Matrix Complex MatrixLinearNs2372
open CoreArithmeticNs192.ConvexMeasureNs1588 (matrix_linear_eq_lem_10708 cone_2 matrix_linear_eq_lem_120 CoreArithmeticNs1370 IsMatrixMatrixEqZeroPred4 IsMatrixLinearExistsPred2 ZilberPinkHolds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev MatrixLinearNs1734 (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure ArtinGaloisNs2300 (Q : MatrixLinearNs1734 m ℤ) (g : ℕ) where
  c : Fin m → AbelianHeightsNs14 g ℚ
  sp : ∀ i, PolynomialRingsNs660 (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : IsMatrixLinearExistsPred2 Q
section
variable (R : Type) [Field R] (K : ArtinGaloisNs2300 Q g)
def primeDef (Q : MatrixLinearNs1734 m ℤ) : MatrixLinearNs1734 m R := Q.map (Int.cast : ℤ → R)
def IsMatrixLinearEqZeroPred10 {R : Type} [Field R] (Q : MatrixLinearNs1734 m ℤ) (A : MatrixLinearNs1734 m R) : Prop := Aᵀ * primeDef R Q + primeDef R Q * A = 0
def ArtinGaloisNs2300.IsNormLePred22 : (Fin m → R) →ₗ[R] AbelianHeightsNs14 g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def ArtinGaloisNs2300.rho (A : MatrixLinearNs1734 m R) : AbelianHeightsNs14 g R := (-4 : R)⁻¹ • ∑ j, K.IsNormLePred22 R ((A * (primeDef R Q)⁻¹)ᵀ j) * K.IsNormLePred22 R (Pi.single j 1)
def ArtinGaloisNs2300.complexAnalyticDef_2 : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, IsMatrixLinearEqZeroPred10 Q A ∧ Y = K.rho ℚ A}
def ArtinGaloisNs2300.matrixDetDef_42 (z : Fin m → ℂ) : AbelianHeightsNs14 g ℝ :=
  (-2 / (matrix_linear_eq_lem_10708 Q z (star z)).re) • (K.IsNormLePred22 ℝ (fun i => (z i).re) * K.IsNormLePred22 ℝ fun i => (z i).im)
def ArtinGaloisNs2300.lo (z : Fin m → ℂ) : ArtinGaloisNs1088 g := (K.IsNormLePred22 ℂ z).toBlocks₂₁
def ArtinGaloisNs2300.sumDef_80 (z : Fin m → ℂ) : ArtinGaloisNs1088 g := (K.IsNormLePred22 ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def ArtinGaloisNs2300.MatrixLinearProductsNs : Set (Fin m → ℂ) := {z ∈ cone_2 Q | ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = K.matrixDetDef_42 z}
def ArtinGaloisNs2300.Lift (x : AbelianHeightsNs14 g ℚ) (h : MatrixLinearNs1734 m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.IsNormLePred22 ℚ v = ε • K.IsNormLePred22 ℚ (primeDef ℚ h *ᵥ v) * x
def ArtinGaloisNs2300.CoreArithmeticStepNs2 (σ : ArtinGaloisNs1088 g → Fin m → ℂ) : Prop := (∀ i, CoreArithmeticNs192.ComplexAnalyticNs154 (absDef_314 g) fun τ => σ τ i) ∧
  ∀ z ∈ K.MatrixLinearProductsNs, ∃ t : ℂ, t ≠ 0 ∧ σ (K.sumDef_80 z) = t • z
def ArtinGaloisNs2300.matrix_linear_eq_lem_2192 (σ : ArtinGaloisNs1088 g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := K.sumDef_80 (matrix_linear_eq_lem_120 γ.1 (σ τ))
def ArtinGaloisNs2300.combinatoricsGraphDef_306 (σ : ArtinGaloisNs1088 g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : ArtinGaloisNs1088 g) : ℂ :=
  (K.lo (matrix_linear_eq_lem_120 γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def ArtinGaloisStruct436 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.IsNormLePred22 R) ∧ (∀ v, PolynomialRingsNs660 (K.IsNormLePred22 R v) ∧ ∀ w,
      K.IsNormLePred22 R v * K.IsNormLePred22 R w + K.IsNormLePred22 R w * K.IsNormLePred22 R v = (-2 * v ⬝ᵥ primeDef R Q *ᵥ w) • 1 ∧
      (K.IsNormLePred22 R v * K.IsNormLePred22 R w).trace = -2 * g * v ⬝ᵥ primeDef R Q *ᵥ w ∧ IsMatrixLinearEqZeroPred10 Q ((vecMulVec v w - vecMulVec w v) * primeDef R Q) ∧
      K.IsNormLePred22 R v * K.IsNormLePred22 R w - K.IsNormLePred22 R w * K.IsNormLePred22 R v = (-4 : R) • K.rho R ((vecMulVec v w - vecMulVec w v) * primeDef R Q)) ∧
    IsLinearMap R (K.rho R) ∧ ∀ A, IsMatrixLinearEqZeroPred10 Q A → PolynomialRingsNs660 (K.rho R A) ∧
      (∀ v, K.rho R A * K.IsNormLePred22 R v - K.IsNormLePred22 R v * K.rho R A = K.IsNormLePred22 R (A *ᵥ v)) ∧
      K.rho R A ∈ Submodule.span R {Y | ∃ v w, Y = K.IsNormLePred22 R v * K.IsNormLePred22 R w - K.IsNormLePred22 R w * K.IsNormLePred22 R v} ∧
      ∀ B, IsMatrixLinearEqZeroPred10 Q B → IsMatrixLinearEqZeroPred10 Q (A * B - B * A) ∧
        K.rho R (A * B - B * A) = K.rho R A * K.rho R B - K.rho R B * K.rho R A) ∧
  (∀ Y, Y ∈ K.complexAnalyticDef_2 ↔ ∃ A, IsMatrixLinearEqZeroPred10 Q A ∧ Y = K.rho ℚ A) ∧ (∀ Y, Y ∈ matrixLinearDef_666 K.complexAnalyticDef_2 ↔ ∃ A, IsMatrixLinearEqZeroPred10 Q A ∧ Y = K.rho ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (MatrixLinearNs1734 m ℚ)) (𝔩 : Lie g), (∀ A, IsMatrixLinearEqZeroPred10 Q A → (A ∈ 𝔨 ↔ K.rho ℚ A ∈ 𝔩)) → ∀ A : MatrixLinearNs1734 m ℝ, IsMatrixLinearEqZeroPred10 Q A →
    (A ∈ Submodule.span ℝ ((fun A : MatrixLinearNs1734 m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (MatrixLinearNs1734 m ℚ))) ↔ K.rho ℝ A ∈ matrixLinearDef_666 𝔩)
def IsValExistsPred6 : Prop := ∀ n (Q : MatrixLinearNs1734 (n + 2) ℤ), IsMatrixLinearExistsPred2 Q → ∀ z₀ ∈ cone_2 Q, ∃ (g : ℕ) (K : ArtinGaloisNs2300 Q g),
  ∃ z₁ ∈ connectedComponentIn (cone_2 Q) z₀, ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = K.matrixDetDef_42 z₁ ∧ finrankDef_12 K.complexAnalyticDef_2 τ = n
def IsAnalyticExistsPred8 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g),
  (∀ z ∈ cone_2 Q, K.matrixDetDef_42 z * K.matrixDetDef_42 z = -1 ∧ PolynomialRingsNs660 (K.matrixDetDef_42 z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ cone_2 Q ∧ K.matrixDetDef_42 (t • z) = K.matrixDetDef_42 z) ∧
    ∃ A, IsMatrixLinearEqZeroPred10 Q A ∧ K.matrixDetDef_42 z = (2 : ℝ) • K.rho ℝ A ∧ (∀ B, IsMatrixMatrixEqZeroPred4 Q z B ↔ B = A) ∧
      ∀ v, K.matrixDetDef_42 z * K.IsNormLePred22 ℝ v * K.matrixDetDef_42 z = -K.IsNormLePred22 ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.MatrixLinearProductsNs, K.sumDef_80 z ∈ absDef_314 g ∧ artinGaloisDef_132 (K.sumDef_80 z) = K.matrixDetDef_42 z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.sumDef_80 z).map im).det) ^ 2 = (-(matrix_linear_eq_lem_10708 Q z (star z)).re) ^ g ∧
    ∀ (δ : IsMultiplicativeSpectrumPoint g) (h : GL (Fin m) ℤ), K.Lift (combinatoricsGraphDef_32 δ.1) h.1 1 → matrix_linear_eq_lem_120 h z ∈ K.MatrixLinearProductsNs ∧ K.sumDef_80 (matrix_linear_eq_lem_120 h z) = arithmeticAction δ.1 (K.sumDef_80 z) ∧
      (K.lo (matrix_linear_eq_lem_120 h z)).det = (den δ.1 (K.sumDef_80 z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.CoreArithmeticStepNs2 σ
def IsPolynomialRingsEventuallyPred18 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g), ∃ C : ℝ, ∀ z ∈ cone_2 Q, matrix_linear_eq_lem_10708 Q z (star z) = -1 →
  1 + ((K.matrixDetDef_42 z)ᵀ * K.matrixDetDef_42 z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.matrixDetDef_42 z)ᵀ * K.matrixDetDef_42 z).trace)
def IsMatrixLinearMemPred14 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g), K.sumDef_80 '' K.MatrixLinearProductsNs = IsAbsExistsPred6 K.complexAnalyticDef_2 ∧
  ∀ z ∈ K.MatrixLinearProductsNs, connectedComponentIn (cone_2 Q) z = K.MatrixLinearProductsNs
def MatrixLinearNs1104 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : AbelianHeightsNs14 g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.matrixDetDef_42 (matrix_linear_eq_lem_120 h z) = toR x * K.matrixDetDef_42 z * (toR x)⁻¹) ∧ ∃ φ : K.complexAnalyticDef_2 ≃ₗ⁅ℚ⁆ K.complexAnalyticDef_2, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def TensorLiouvilleNs96 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g), K.MatrixLinearProductsNs.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, CoreArithmeticNs1370 Q K.MatrixLinearProductsNs h →
  ∃ h' ∈ F, CoreArithmeticNs1370 Q K.MatrixLinearProductsNs h' ∧ ∃ δ : IsMultiplicativeSpectrumPoint g, K.Lift (combinatoricsGraphDef_32 δ.1) (h * h'⁻¹).1 1
def IsCoreArithmeticExistsPred84 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g) (N : ℕ), 0 < N → ∀ z ∈ K.MatrixLinearProductsNs, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : IsMultiplicativeSpectrumPoint g,
  TensorLiouvilleNs68 N' δ.1 1 → arithmeticAction δ.1 (K.sumDef_80 z) ∈ K.sumDef_80 '' K.MatrixLinearProductsNs → ∃ h : GL (Fin m) ℤ, CoreArithmeticNs1370 Q K.MatrixLinearProductsNs h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (combinatoricsGraphDef_32 δ.1) h.1 1
def IsPolynomialRingsExistsPred442 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g) G, ConvexMeasureNs1588.CoreArithmeticNs122 Q K.MatrixLinearProductsNs G → ∀ z ∈ K.MatrixLinearProductsNs,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : IsMultiplicativeSpectrumPoint g, K.Lift (combinatoricsGraphDef_32 δ.1) γ.1.1 1) ∧
    ∀ δ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N δ.1 1 → arithmeticAction δ.1 (K.sumDef_80 z) ∈ K.sumDef_80 '' K.MatrixLinearProductsNs → ∃ γ ∈ G₀, K.Lift (combinatoricsGraphDef_32 δ.1) γ.1.1 1
def IsPolynomialRingsExistsPred314 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g) G σ, ConvexMeasureNs1588.CoreArithmeticNs122 Q K.MatrixLinearProductsNs G → K.MatrixLinearProductsNs.Nonempty → K.CoreArithmeticStepNs2 σ →
  SchemesCurvesNs262 K.complexAnalyticDef_2 (K.matrix_linear_eq_lem_2192 σ G) (K.combinatoricsGraphDef_306 σ G) 2
def PolynomialRingsStruct412 : Prop := ∀ m g (Q : MatrixLinearNs1734 m ℤ) (K : ArtinGaloisNs2300 Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, CoreArithmeticNs1370 Q K.MatrixLinearProductsNs γ) → K.CoreArithmeticStepNs2 σ →
  ZilberPinkHolds (IsAbsExistsPred6 K.complexAnalyticDef_2) (CoreArithmeticNs192.forms K.complexAnalyticDef_2 (K.matrix_linear_eq_lem_2192 σ G) (K.combinatoricsGraphDef_306 σ G) 2 Λ) (CoreArithmeticNs192.WittSubspaceNs904 K.complexAnalyticDef_2 (K.matrix_linear_eq_lem_2192 σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.matrix_linear_eq_lem_2192 σ G γ τ) n →
  ZilberPinkHolds K.MatrixLinearProductsNs (ConvexMeasureNs1588.forms Q K.MatrixLinearProductsNs (Λ.map G.subtype)) (ConvexMeasureNs1588.WittSubspaceNs904 Q K.MatrixLinearProductsNs (Λ.map G.subtype)) (ConvexMeasureNs1588.Eqv (Λ.map G.subtype)) n
def IsConvexMeasureEventuallyPred32 : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  ZilberPinkHolds Y 𝓖 T R' n → ZilberPinkHolds X 𝓕 S R n

end CoreArithmeticNs192.CoreArithmeticNs1442
