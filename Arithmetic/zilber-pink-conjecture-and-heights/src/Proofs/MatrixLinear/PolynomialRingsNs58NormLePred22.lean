import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearNs44

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def IsNormLePred22 {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def matrixLinearDef_900 (y : Fin n → ℂ) : ArtinGaloisNs1088 (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def sumDef_8 (p : matrixLinearDef_306 g n) : ArtinGaloisNs1088 (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (IsNormLePred22 n p.2.1) (IsNormLePred22 n p.2.1)ᵀ (matrixLinearDef_900 p.2.2))
def submoduleDef_44 (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def matrix_linear_eq_lem_14106 (𝔥 : Lie g) (B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)) (v₀ : artinGaloisDef_1040 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (matrixLinearDef_306 g n) := {p | p.1 ∈ IsAbsExistsPred6 𝔥 ∧
      (∃ v ∈ submoduleDef_192 ℝ (B : Set (artinGaloisDef_1040 g → ℚ)), p.2.1 = convex_measure_exists_lem_240 p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ submoduleDef_192 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => complexAnalyticDef_42 ((w₀ j : ℂ) + w j)}
def IsMatrixLinearIffPred72 : Prop := ∀ g n M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n),
  (∀ S', (S' ⊆ up (absDef_574 g (n + 1)) D.θ sumDef_8 (convex_measure_eq_lem g n) ∧ D.PolynomialRingsNs272 S') ↔ ∃ 𝔥 B v₀ L w₀, (IsAbsExistsPred6 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (absDef_574 g (n + 1)) D.θ sumDef_8 (matrix_linear_eq_lem_14106 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ subsetEqualIndicator g (submoduleDef_44 n) ≤ 𝔥 ∧ up (absDef_574 g (n + 1)) D.θ sumDef_8 (convex_measure_eq_lem g n) = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g (n + 1) M) (submoduleAbsDef 𝔥 T) ∧
    finrankDef_12 𝔥 T = g * (g + 1) / 2 + g + n + 1
def matrixLinearDef_44 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ convex_measure_exists_lem_240 τ v
def artinGaloisDef_1574 (m : ℕ) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) : ℂ := f τ (convex_measure_exists_lem_240 τ v) * complexAnalyticDef_42 (-(m * matrixLinearDef_44 τ v))
def IsMatrixDetNormExistsPred8 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (k m : ℕ) (u : ArtinGaloisNs1088 g → (artinGaloisDef_1040 g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ absDef_314 g, ∀ v, u (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ absDef_314 g, ∀ v, ∀ l : artinGaloisDef_1040 g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    complexAnalyticDef_42 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : IsMultiplicativeSpectrumPoint g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ absDef_314 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (arithmeticAction γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def IsDiffOnDiffMatrixIffPred : Prop := ∀ g, (∀ τ ∈ absDef_314 g, Function.Surjective (convex_measure_exists_lem_240 τ) ∧ ∀ (γ : IsMultiplicativeSpectrumPoint g) v,
    matrixLinearDef_470 γ.1 τ (convex_measure_exists_lem_240 τ v) = convex_measure_exists_lem_240 (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) k m f, DiffOnDiffStruct2 Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ absDef_314 g} ∧ IsMatrixDetNormExistsPred8 Γ k m (artinGaloisDef_1574 m f)

theorem matrix_linear_eq_lem_4654 {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (IsNormLePred22 n q)ᵀ * IsNormLePred22 n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [IsNormLePred22, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem matrix_lt_lem_50 {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * IsNormLePred22 n p = IsNormLePred22 n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [IsNormLePred22, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem matrix_linear_eq_zero_lem_1446 {R ι : Type} [AddZeroClass R] (p q : ι → R) : IsNormLePred22 n (p + q) = IsNormLePred22 n p + IsNormLePred22 n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [IsNormLePred22]
theorem matrix_linear_eq_lem_8064 {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (IsNormLePred22 n p).map f = IsNormLePred22 n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [IsNormLePred22, h]
theorem matrix_linear_eq_lem_1898 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) (y : Fin n → ℂ) :
    sumDef_8 (τ, convex_measure_exists_lem_240 τ v, y) = IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrixLinearDef_900 y + matrixLinearDef_44 τ v • single 0 0 1) := by
  have a : matrixDef_792 τ * matrixMatrixDef_14 (IsNormLePred22 n v) = IsNormLePred22 n (convex_measure_exists_lem_240 τ v) := by rw [matrixMatrixDef_14, matrix_linear_eq_lem_8064 _ ofReal_zero, matrix_lt_lem_50]; rfl
  have b : matrixMatrixDef_14 (IsNormLePred22 n v).toRows₂ = IsNormLePred22 n fun j => (v (.inr j) : ℂ) := matrix_linear_eq_lem_8064 _ ofReal_zero fun j => v (.inr j)
  rw [IsConvexMeasureExistsPred2, a, b, matrix_linear_eq_lem_4654, matrix_linear_eq_lem_4654, dotProduct_comm (convex_measure_exists_lem_240 τ v), sumDef_8, matrixLinearDef_44]
  congr 2
  module

end OptimalSubvarieties.PolynomialRingsNs58
