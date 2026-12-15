import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6

noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def CoreArithmeticNs3878 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, matrixMatrixDef_106 B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • matrixMatrixDef_106 A - matrixMatrixDef_106 B) * Y).trace = 0
def IsMatrixMatrixEqZeroPred (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def core_arithmetic_eq_of_tendsto_lem (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def matrixLinearDef_916 (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def InjTypeclass (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * submoduleMatrixMatrixDef_2 x = submoduleMatrixMatrixDef_2 x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def IsMvpolyPolyCardExistsPred10 {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def polynomialRingsDef_562 {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def tensorPower (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure ConvexMeasureNs1330 (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, IsMatrixMatrixMemPred2 J x → x ∈ C
  cen : InjTypeclass J = matrixLinearDef_916 C {0}
  nd : IsMatrixMatrixEqZeroPred (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (ConvexMeasureNs1108 (IsMvpolyPolyCardExistsPred10 J) (artinGaloisDef_98 (polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, polynomialRingsDef_562 x ∈ W ↔ x ∈ submoduleMatrixMatrixDef (C : Set (Matrix ι ι ℚ))

def CoreArithmeticNs646 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (CoreArithmeticNs1748 E J θ → CoreArithmeticNs1748 E J (s • θ)) ∧ (∀ g, IsSumMatrixExistsPred g E θ → IsSumMatrixExistsPred g E (s • θ)) ∧
  ∀ k Q, CoreArithmeticNs92 E θ k Q → CoreArithmeticNs92 E (s • θ) k Q

def MatrixLinearNs238 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (det_eq_lem_278 c) ∈ k ∧ IsIntegral ℤ (θ (det_eq_lem_278 c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (det_eq_lem_278 c))‖ ≤ Real.exp η) →
  CombinatoricsGraphNs12 k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def CoreArithmeticNs3312 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 E) (polynomialRingsDef_562 x) (polynomialRingsDef_562 y) = (xᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) * y).trace ∧ IsMvpolyPolyCardExistsPred10 x *ᵥ polynomialRingsDef_562 y = polynomialRingsDef_562 (x * y)) ∧
  (MatrixLinearNs2040 E J → MatrixLinearNs2040 (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J)) ∧ (Std E → Std (IsMvpolyPolyCardExistsPred10 E)) ∧ (CoreArithmeticNs1748 E J θ → CoreArithmeticNs1748 (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) (tensorPower θ)) ∧
  (∀ k η, CombinatoricsGraphNs12 k θ η → CombinatoricsGraphNs12 k (tensorPower θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, ConvexMeasureNs92 E θ N σ u → ConvexMeasureNs92 (IsMvpolyPolyCardExistsPred10 E) (tensorPower θ) N σ (IsMvpolyPolyCardExistsPred10 u)

def ArtinGaloisNs1956 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  core_arithmetic_eq_of_tendsto_lem (core_arithmetic_eq_of_tendsto_lem (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, submoduleMatrixMatrixDef_2 x ∈ submoduleMatrixMatrixDef (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ submoduleMatrixMatrixDef (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ core_arithmetic_eq_of_tendsto_lem (U : Set (Matrix ι ι ℚ)), (submoduleMatrixMatrixDef_2 B * Y).trace = 0

def MatrixLinearSysNs : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → ConvexMeasurePermNs (U : Set (Matrix ι ι ℚ)) X → ConvexMeasurePermNs (core_arithmetic_eq_of_tendsto_lem (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (IsMatrixMatrixEqZeroPred (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, CoreArithmeticNs3878 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def ArtinGaloisNs2428 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → ConvexMeasurePermNs U X → ConvexMeasurePermNs U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → ConvexMeasurePermNs {x | IsMatrixMatrixEqZeroPred2 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), ConvexMeasurePermNs (U : Set (Matrix ι ι ℚ)) X → ConvexMeasurePermNs (U' : Set (Matrix ι ι ℚ)) X →
    ConvexMeasurePermNs ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    ConvexMeasurePermNs ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ ConvexMeasurePermNs (matrixLinearDef_916 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def CoreArithmeticNs98 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ TensorLiouvilleNs68 N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, matrixMatrixDef_106 B ∈ U ∧ TensorLiouvilleNs68 N A B) → matrixMatrixDef_106 A ∈ U

def MatrixDetCoprimeStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), IsSubmoduleMatrixAbsExistsPred (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ IsMatrixMatrixExistsPred4 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, matrixMatrixDef_106 x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, matrixMatrixDef_106 x ∈ 𝔫 → (∀ y, matrixMatrixDef_106 y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def CoreArithmeticNs3744 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), MatrixLinearNs2040 E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, submoduleMatrixMatrixDef_2 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, submoduleMatrixMatrixDef_2 P *ᵥ x = x) ∧
    (∀ x y, artinGaloisDef_26 E (submoduleMatrixMatrixDef_2 P *ᵥ x) y = artinGaloisDef_26 E x (submoduleMatrixMatrixDef_2 P *ᵥ y)) ∧ P ∈ InjTypeclass J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def EuclideanPlaneR2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), MatrixLinearNs2040 E J → ∃ C, ConvexMeasureNs1330 J C

def PolynomialRingsNs606 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), CoreArithmeticNs1748 E J θ → CombinatoricsGraphNs12 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  ConvexMeasureNs1330 J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → CoreArithmeticNs92 E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * matrixMatrixDef_106 E * w').trace = z

def CoreArithmeticNs2568 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), MatrixLinearNs2040 E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → ConvexMeasureNs1330 J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * matrixMatrixDef_106 E * y).trace = (xᵀ * matrixMatrixDef_106 E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (matrixMatrixDef_106 z) = matrixMatrixDef_106 z') ∧
    ∀ (N : ℤ) u, IsMatrixMatrixEqPred6 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (matrixMatrixDef_106 u) = matrixMatrixDef_106 (u + N • m)

def ArtinGaloisNs896 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), CoreArithmeticNs1748 E J θ → CombinatoricsGraphNs12 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  IsSubmoduleMatrixAbsExistsPred (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, IsMatrixMatrixMemPred2 J x) → CoreArithmeticNs3878 (𝔫 : Set (Matrix ι ι ℚ)) q →
  CoreArithmeticNs92 E θ k (fun N u => IsMatrixMatrixEqPred6 J N u ∧ IsMatrixMatrixExistsPred4 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  ConvexMeasurePermNs (InjTypeclass J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, CoreArithmeticNs3878 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def artinGaloisDef_144 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def PolynomialRingsNs1186 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def MatrixLinearNs1124 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def PolynomialRingsNs2176 : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end MatrixLinearNs790
