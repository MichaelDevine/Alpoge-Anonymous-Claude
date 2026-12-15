import Mathlib

noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def complexAnalyticDef_42 (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def artinGaloisDef_26 (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def matrixNormSumDef (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := artinGaloisDef_26 E (J *ᵥ x) x
def artinGaloisDef_98 (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def matrix_linear_exists_lem (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure MatrixLinearNs2040 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  mvpolyPolySumDef_28 : Eᵀ = -E
  threeSiteGhzOrWittVar : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, artinGaloisDef_26 E (J *ᵥ x) y = artinGaloisDef_26 E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < matrixNormSumDef E J x

def SchemesCurvesNs116 (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => complexAnalyticDef_42 (artinGaloisDef_26 E y p / 2) * f (p + y)
def core_arithmetic_le_lem (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure ComplexAnalyticNs154 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  artinGaloisDef_934 : ∀ q w, Differentiable ℂ fun t : ℂ =>
    SchemesCurvesNs116 E q f (core_arithmetic_le_lem J t w) * exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ)

structure CoreArithmeticNs1748 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 E J
  artin_galois_prop_lem_1672 : ComplexAnalyticNs154 E J θ
  convex_measure_exists_lem_240 : ∀ a : ι → ℤ, SchemesCurvesNs116 E (artinGaloisDef_98 a) θ = θ ∨ SchemesCurvesNs116 E (artinGaloisDef_98 a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def det_eq_lem_278 (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def IsSumMatrixExistsPred (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (SchemesCurvesNs116 E (det_eq_lem_278 c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * SchemesCurvesNs116 E (det_eq_lem_278 c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        SchemesCurvesNs116 E (det_eq_lem_278 c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * SchemesCurvesNs116 E (det_eq_lem_278 c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure CombinatoricsGraphNs12 (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (matrix_linear_exists_lem N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (matrix_linear_exists_lem N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (matrix_linear_exists_lem 2 a) ∈ k
  ne : ∃ a, θ (matrix_linear_exists_lem 2 a) ≠ 0

def ConvexMeasureNs92 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (matrix_linear_exists_lem N a)) = κ * SchemesCurvesNs116 E (matrix_linear_exists_lem 2 e) θ (matrix_linear_exists_lem N (u *ᵥ a))) ∧
  ∀ a b, σ (complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2)) = complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N (u *ᵥ a)) (matrix_linear_exists_lem N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = artinGaloisDef_98 a}
def ConvexMeasureNs1108 (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, artinGaloisDef_26 E y (artinGaloisDef_98 a) = z

def matrixMatrixDef_106 (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def submoduleMatrixMatrixDef_2 (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def submoduleMatrixMatrixDef (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (submoduleMatrixMatrixDef_2 '' U)
structure MatrixLinearNs80 (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  matrix_linear_eq_zero_lem_1342 : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def SchemesCurvesNs30 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, MatrixLinearNs80 U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (matrixMatrixDef_106 z) = matrixMatrixDef_106 z'
def ConvexMeasurePermNs (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = matrixMatrixDef_106 z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def IsMatrixMatrixEqZeroPred2 (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * matrixMatrixDef_106 E + matrixMatrixDef_106 E * x = 0
def IsMvpolyPolyExistsPred (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * submoduleMatrixMatrixDef_2 x - submoduleMatrixMatrixDef_2 x * J ∈ submoduleMatrixMatrixDef U
def IsMatrixMatrixMemPred2 (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ submoduleMatrixMatrixDef (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def IsSubmoduleMatrixAbsExistsPred (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure ConvexMeasureNs1540 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, IsMatrixMatrixEqZeroPred2 E x
  mem : J ∈ submoduleMatrixMatrixDef (𝔥 : Set (Matrix ι ι ℚ))
  deriv_sum_eq_of_coeff_lem : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, IsMatrixMatrixMemPred2 J (x * y - y * x)
def TensorLiouvilleNs68 (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def IsMatrixMatrixEqPred6 (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ψ) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ψ) * J → TensorLiouvilleNs68 N (u * ψ) (ψ * u)
def IsMatrixMatrixExistsPred4 (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, matrixMatrixDef_106 x ∈ U → ∃ x' : Matrix ι ι ℤ, matrixMatrixDef_106 x' ∈ U ∧ TensorLiouvilleNs68 N (u * x) (x' * u)
structure MatrixStruct40 (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  abs_eq_lem_542 : IsSubmoduleMatrixAbsExistsPred (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, IsMatrixMatrixMemPred2 J x
  matrix_linear_le_of_matrix_lem_2 : ∀ x y, IsMatrixMatrixMemPred2 J x → IsMatrixMatrixMemPred2 J y → x * y - y * x ∈ 𝔫

end MatrixLinearNs790
