import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubmoduleMatrixCardStruct12 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → ConvexMeasurePermNs (U : Set (Matrix ι ι ℚ)) X → ConvexMeasurePermNs (core_arithmetic_eq_of_tendsto_lem (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (IsMatrixMatrixEqZeroPred (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, CoreArithmeticNs3878 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def SubmoduleMatrixCardStruct14 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → ConvexMeasurePermNs U X → ConvexMeasurePermNs U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → ConvexMeasurePermNs {x | IsMatrixMatrixEqZeroPred2 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), ConvexMeasurePermNs (U : Set (Matrix ι ι ℚ)) X → ConvexMeasurePermNs (U' : Set (Matrix ι ι ℚ)) X →
    ConvexMeasurePermNs ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    ConvexMeasurePermNs ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ ConvexMeasurePermNs (matrixLinearDef_916 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def SubmoduleMatrixCardStruct4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), MatrixLinearNs2040 E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, submoduleMatrixMatrixDef_2 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, submoduleMatrixMatrixDef_2 P *ᵥ x = x) ∧
    (∀ x y, artinGaloisDef_26 E (submoduleMatrixMatrixDef_2 P *ᵥ x) y = artinGaloisDef_26 E x (submoduleMatrixMatrixDef_2 P *ᵥ y)) ∧ P ∈ InjTypeclass J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def MatrixCardAbsStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), CoreArithmeticNs1748 E J θ → CombinatoricsGraphNs12 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  ConvexMeasureNs1330 J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → CoreArithmeticNs92 E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * matrixMatrixDef_106 E * w').trace = z
def MatrixCardAbsStruct4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), MatrixLinearNs2040 E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → ConvexMeasureNs1330 J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * matrixMatrixDef_106 E * y).trace = (xᵀ * matrixMatrixDef_106 E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (matrixMatrixDef_106 z) = matrixMatrixDef_106 z') ∧
    ∀ (N : ℤ) u, IsMatrixMatrixEqPred6 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (matrixMatrixDef_106 u) = matrixMatrixDef_106 (u + N • m)
def MatrixCardAbsStruct2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), CoreArithmeticNs1748 E J θ → CombinatoricsGraphNs12 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  IsSubmoduleMatrixAbsExistsPred (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, IsMatrixMatrixMemPred2 J x) → CoreArithmeticNs3878 (𝔫 : Set (Matrix ι ι ℚ)) q →
  CoreArithmeticNs92 E θ k (fun N u => IsMatrixMatrixEqPred6 J N u ∧ IsMatrixMatrixExistsPred4 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  ConvexMeasurePermNs (InjTypeclass J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, CoreArithmeticNs3878 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end MatrixLinearNs790
