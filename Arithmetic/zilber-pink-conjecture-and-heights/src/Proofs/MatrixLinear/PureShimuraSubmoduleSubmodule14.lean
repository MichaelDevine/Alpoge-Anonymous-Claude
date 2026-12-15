import Proofs.MatrixLinear.PureShimuraMatrixMatrixSum

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def submoduleSubmoduleDef_14 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def PolynomialRingsNs74 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ submoduleSubmoduleDef_14 U

def absDef_2 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, y' - J ∈ submoduleSubmoduleDef_14 U ∧ y = arithmeticAction γ y'}

def IsMatrixLinearExistsPred398 (S : Set (Fin n → ℝ)) : Prop := ∃ U J, PolynomialRingsNs74 L J₀ U J ∧ S = absDef_2 L J₀ Γ U J

def IsAbsExistsPred306 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, IsMatrixLinearExistsPred398 L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def IsMatrixLinearLtPred48 (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → IsAbsExistsPred306 L J₀ Γ W < IsAbsExistsPred306 L J₀ Γ W'

def IsFinrankAbsExistsPred2 : Prop :=
  (∀ U J, PolynomialRingsNs74 L J₀ U J → Subvariety L J₀ Γ (absDef_2 L J₀ Γ U J) ∧ dim L J₀ Γ (absDef_2 L J₀ Γ U J) =
    Module.finrank ℝ ↥(submoduleSubmoduleDef_14 U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | IsMatrixLinearExistsPred398 L J₀ Γ S ∧ W ⊆ S} S

def IsMvpolyPolyExistsPred314 {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def IsDiffOnDiffExistsPred6 : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → MatrixLinearNs718 L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, IsFrame L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, IsMatrixLinearExistsPred398 L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, Subvariety L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      IsMvpolyPolyExistsPred314 a (fun t (p : Fin n × Fin (matrixLinearDef_510 L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def IsSubmoduleAbsExistsPred88 : Prop :=
  ∀ V, Subvariety L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, IsMatrixLinearLtPred48 L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, PolynomialRingsNs74 L J₀ U J ∧ IsLeast {S | IsMatrixLinearExistsPred398 L J₀ Γ S ∧ W ⊆ S} (absDef_2 L J₀ Γ U J)

def MeasurableExpAbsStruct : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L → SchemesCurvesGaloisNs L J₀ Γ →
    WellDefined L J₀ Γ ∧ IsFinrankAbsExistsPred2 L J₀ Γ ∧ IsDiffOnDiffExistsPred6 L J₀ Γ ∧ IsSubmoduleAbsExistsPred88 L J₀ Γ

end PureShimura
