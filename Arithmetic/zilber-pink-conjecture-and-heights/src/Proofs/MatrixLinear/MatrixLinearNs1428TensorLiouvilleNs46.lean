import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428MvpolyPolyTot
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure TensorLiouvilleNs46 {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) (c : Γ → MatrixLinearNs1734 r ℚ) : Prop where
  IsMatrixSumEqPred2 : ∀ γ, (c γ).IsSymm
  deriv_eq_lem_116 : ∀ γ δ, b (γ * δ) = b γ + complexAnalyticDef_30 ℚ (π γ) * b δ
  matrix_det_eq_zero_lem_2 : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • matrixLinearDef_962 (b γ) (complexAnalyticDef_30 ℚ (π γ) * b δ)
def mvpolyPolyDef_1412 (H : AbelianHeightsNs14 g ℝ) (x y : MatrixLinearNs2262 g r ℝ) : ℝ := (xᵀ * H * y).trace
structure MvpolyPolyStruct104 (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (g r : ℕ) extends ConvexMeasureNs2114 S Γ g where
  v : complexAnalyticDef_90 G → MatrixLinearNs2262 g r ℝ
  s₁ : complexAnalyticDef_90 G → MatrixLinearNs1734 r ℝ
  s₂ : complexAnalyticDef_90 G → MatrixLinearNs1734 r ℝ
  b : Γ → MatrixLinearNs2262 g r ℚ
  c : Γ → MatrixLinearNs1734 r ℚ
  IsAbsPropPred42 : TensorLiouvilleNs46 π b c
  ran : ∀ p ∈ S, IsAnalyticMatrixMatrixEqPred ℝ v {p.2.1} ∧ IsAnalyticMatrixMatrixEqPred ℝ s₁ {p.2.1} ∧ IsAnalyticMatrixMatrixEqPred ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (complexAnalyticDef_36 γ.1 p.2.1) = complexAnalyticDef_30 ℝ (π γ) * v p.2.1 + submoduleMatrixMatrixDef_2 (b γ) ∧ s₂ (complexAnalyticDef_36 γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (complexAnalyticDef_36 γ.1 p.2.1) = s₁ p.2.1 + submoduleMatrixMatrixDef_2 (c γ) + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b γ)) (complexAnalyticDef_30 ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, convexMeasureDef_96 ℝ v p.2.1 (I • z) = -(IsAbsExistsPred380 (pr p.2.1) * convexMeasureDef_96 ℝ v p.2.1 z) ∧
    convexMeasureDef_96 ℝ s₂ p.2.1 (I • z) = convexMeasureDef_96 ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • matrixLinearDef_962 (v p.2.1) (convexMeasureDef_96 ℝ v p.2.1 z)
  submodule_mem_lem_284 : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, mvpolyPolyDef_1412 (PolynomialRingsNs216 (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * ackermannBound u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, complexAnalyticDef_30 ℚ (π γ) * x ∈ B
def IsSubmoduleSubmoduleEqZeroPred2 {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) : Prop :=
  ∀ μ : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ mvpoly_poly_tot_deg_exists_lem π → ∀ x ∈ B, μ x = 0
def IsSubmoduleSubmoduleEqZeroPred {Γ : Type} (b : Γ → MatrixLinearNs2262 g r ℚ) (c : Γ → MatrixLinearNs1734 r ℚ) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : MatrixLinearNs1734 r ℚ →ₗ[ℚ] ℚ) (μ : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (matrixLinearDef_962 x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure SubmoduleStruct46 {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) (c : Γ → MatrixLinearNs1734 r ℚ)
    (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Prop where
  IsAbsPropPred42 : TensorLiouvilleNs46 π b c
  mean : ArtinGaloisNs2264 π
  artin_galois_exists_of_submodule_lem : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  core_arithmetic_prop_of_abs_lem_28 : IsSubmoduleSubmoduleEqZeroPred2 π b B
  mvpoly_poly_deg_eq_lem_6 : IsSubmoduleSubmoduleEqZeroPred b c B L
variable {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
structure SubmoduleStruct20 (X : MvpolyPolyStruct104 h S Γ g r) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (y : MatrixLinearNs2262 g r ℝ) : Prop where
  artin_galois_exists_of_submodule_lem : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  core_arithmetic_prop_of_abs_lem_28 : IsSubmoduleSubmoduleEqZeroPred2 X.π X.b B
  inv : ∀ γ, complexAnalyticDef_30 ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ submoduleMatrixSubmoduleDef ℝ B ∧ ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, IsAbsExistsPred380 (X.pr p.2.1) * x ∈ submoduleMatrixSubmoduleDef ℝ B
def SchemesCurvesNs116 (X Y : MvpolyPolyStruct104 h S Γ g r) (v₀ : MatrixLinearNs2262 g r ℚ) : Prop := Y.toConvexMeasureNs2114 = X.toConvexMeasureNs2114 ∧ (∀ x, Y.v x = X.v x - submoduleMatrixMatrixDef_2 v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + complexAnalyticDef_30 ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • matrixLinearDef_962 (X.b γ) (complexAnalyticDef_30 ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • matrixLinearDef_962 v₀ (X.b γ + complexAnalyticDef_30 ℚ (X.π γ) * v₀)
structure MatrixLinearNs1280 (X : MvpolyPolyStruct104 h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Prop where
  mon : PolynomialRingsPolyNs ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  det_eq_lem_342 : CoreArithmeticNs1322 𝔫 B L
  complex_analytic_eq_lem_166 : SubmoduleStruct46 X.π X.b X.c B L
  abelian_heights_lt_lem_46 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ submoduleMatrixSubmoduleDef ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ submoduleMatrixSubmoduleDef ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ submoduleMatrixSubmoduleDef ℝ L
  matrix_linear_prop_lem_2132 : ∀ p ∈ S, (∀ x ∈ B, IsAbsExistsPred380 (X.pr p.2.1) * submoduleMatrixMatrixDef_2 x ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_962 (X.v p.2.1) (submoduleMatrixMatrixDef_2 x) ∈ submoduleMatrixSubmoduleDef ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ submoduleMatrixSubmoduleDef ℝ B
end
def IsPolynomialRingsPropPred60 (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)}
    {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}, MvpolyPolyStruct104 h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
    (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ X : MvpolyPolyStruct104 h S Γ g r, P X

def SubmoduleMatrixStruct : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ submoduleMatrixSubmoduleDef ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((submoduleMatrixMatrixDef_2 (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), submoduleMatrixSubmoduleDef ℝ K = N
def IsMatrixLinearExistsPred242 : Prop := IsPolynomialRingsPropPred60 fun X => ∀ v₀, ∃ Y, SchemesCurvesNs116 X Y v₀
def IsMatrixLinearEqPred188 : Prop := ConvexMeasureNs1344 → IsAnalyticNormAbsExistsPred2 → IsMatrixLinearExistsPred242
def IsMatrixLinearExistsPred408 : Prop := IsPolynomialRingsPropPred60 fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] MatrixLinearNs2262 g r ℝ,
  (∀ x, P x ∈ submoduleMatrixSubmoduleDef ℝ K) ∧ (∀ x ∈ submoduleMatrixSubmoduleDef ℝ K, P x = x) ∧ (∀ γ x, P (complexAnalyticDef_30 ℝ (X.π γ) * x) = complexAnalyticDef_30 ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p.2.1)) (P x) y = mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p.2.1)) x (P y)
def IsMatrixLinearEqPred556 : Prop := ArtinGaloisNs3144 → ComplexAnalyticNs108 → CoreArithmeticNs3092 → IsMatrixLinearExistsPred408
def IsMatrixLinearExistsPred496 : Prop := IsPolynomialRingsPropPred60 fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : MatrixLinearNs2262 g r ℝ, (∀ γ, complexAnalyticDef_30 ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ submoduleMatrixSubmoduleDef ℝ K
def IsMatrixLinearEqPred886 : Prop := PolynomialRingsNs994 → ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsComplexAnalyticMemPred12 → IsMvpolyPolyEventuallyPred14 → PolynomialRingsNs1400 → IsMvpolyPolyDerivEventuallyPred2 → IsMatrixLinearExistsPred408 → IsMatrixLinearExistsPred496
def IsSubmoduleExistsPred42 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) (K : Submodule ℚ (MatrixLinearNs2262 g r ℚ)),
  ArtinGaloisNs2264 π → (∀ γ δ, b (γ * δ) = b γ + complexAnalyticDef_30 ℚ (π γ) * b δ) →
    (∀ μ : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ mvpoly_poly_tot_deg_exists_lem π) →
    ∃ v₀ : MatrixLinearNs2262 g r ℚ, ∀ γ, b γ + complexAnalyticDef_30 ℚ (π γ) * v₀ - v₀ ∈ K
def CoreArithmeticNs646 : Prop := IsPolynomialRingsPropPred60 fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : MatrixLinearNs2262 g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ mvpoly_poly_tot_deg_exists_lem X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((submoduleMatrixMatrixDef_2 μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : MatrixLinearNs2262 g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ mvpoly_poly_tot_deg_exists_lem X.π
def IsMatrixLinearEqPred774 : Prop := TorsionPoints → IsMvpolyPolyEqPred84 → IsSubmoduleExistsPred42 → IsMatrixLinearExistsPred242 → IsMatrixLinearExistsPred496 → CoreArithmeticNs646
def IsSubmoduleAbsExistsPred48 : Prop := IsPolynomialRingsPropPred60 fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, complexAnalyticDef_30 ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, IsAbsExistsPred380 (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def IsMatrixLinearEqPred1934 : Prop := IsMvpolyPolyDerivEventuallyPred2 → IsSubmoduleIffPred6 → IsSubmoduleAbsExistsPred48
def CoreArithmeticNs1616 : Prop := IsPolynomialRingsPropPred60 fun X => ∃ v₀ Y B y, SchemesCurvesNs116 X Y v₀ ∧ SubmoduleStruct20 Y B y
def IsMatrixLinearEqPred1568 : Prop := IsMvpolyPolyEqPred84 → SubmoduleMatrixStruct → IsSubmoduleExistsPred42 → IsMatrixLinearExistsPred242 → IsMatrixLinearExistsPred496 → CoreArithmeticNs646 → IsSubmoduleAbsExistsPred48 → CoreArithmeticNs1616
def IsMatrixLinearExistsPred298 : Prop := IsPolynomialRingsPropPred60 fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, χ (complexAnalyticDef_30 ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, χ x ^ 2 ≤ C * mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p.2.1)) x x
def IsMatrixLinearEqPred552 : Prop := ConvexMeasureNs1344 → IsSubmoduleIffPred6 → IsMatrixLinearExistsPred408 → IsMatrixLinearExistsPred298
def IsDiffOnDiffEqPred4 : Prop := IsPolynomialRingsPropPred60 fun {_ g r _ _ _ _ _ S _} X => ∀ B y, SubmoduleStruct20 X B y → ∀ (l : MatrixLinearNs1734 r ℝ →ₗ[ℝ] ℝ) (χ : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, ∀ x' ∈ submoduleMatrixSubmoduleDef ℝ B, l (matrixLinearDef_962 x x') = 0) → (∀ γ, l (submoduleMatrixMatrixDef_2 (X.c γ) + matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (X.b γ)) y) = χ (submoduleMatrixMatrixDef_2 (X.b γ))) →
    (∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • matrixLinearDef_962 (X.v p.2.1 - X.v q.2.1) y) = 0
def IsMatrixLinearEqPred1382 : Prop := PolynomialRingsNs994 → ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsAnalyticNormAbsExistsPred2 → IsMvpolyPolyEventuallyPred14 → IsDiffOnDiffAbsExistsPred2 → IsMvpolyPolyDerivEventuallyPred2 → IsSubmoduleIffPred6 → IsMatrixLinearExistsPred298 → IsDiffOnDiffEqPred4
def CoreArithmeticNs3740 : Prop := IsPolynomialRingsPropPred60 fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, SubmoduleStruct20 X B y →
  ∀ 𝔫, PolynomialRingsPolyNs ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, SchemesCurvesNs116 X Y v₁ ∧ MatrixLinearNs1280 Y 𝔫 B L ∧ ∀ γ, complexAnalyticDef_30 ℚ (X.π γ) * v₁ = v₁
def IsMatrixLinearEqPred516 : Prop := IsMvpolyPolyEqPred84 → IsSubmoduleIffPred6 → SubmoduleMatrixStruct → IsMatrixLinearExistsPred242 → IsDiffOnDiffEqPred4 → CoreArithmeticNs3740
def IsArtinGaloisExistsPred578 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) c B L, SubmoduleStruct46 π b c B L →
  ∀ (l : Γ → MatrixLinearNs1734 r ℚ →ₗ[ℚ] ℚ) (q : Γ → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ mvpoly_poly_tot_deg_exists_lem π) → (∀ x y, (fun γ => q γ x y) ∈ mvpoly_poly_tot_deg_exists_lem π) → (∀ x, (fun γ => μ γ x) ∈ mvpoly_poly_tot_deg_exists_lem π) →
    m ∈ mvpoly_poly_tot_deg_exists_lem π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def matrix_linear_eq_lem_7916 : Prop := TorsionPoints → IsSubmoduleSumMemPred → IsArtinGaloisExistsPred578
def IsSubmoduleAbsProdEventuallyPred : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) c B L, SubmoduleStruct46 π b c B L →
  ∀ a, PolynomialRingsNs660 a → IsSumExistsPred90 π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : AbelianHeightsNs14 (g + r) ℚ, IsTensorLiouvilleExistsPred10 Y →
    linearRecurrenceDef 0 a x A * Y - Y * linearRecurrenceDef 0 a x A =
      ∑ γ ∈ s, t γ • (combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ (π γ)) (b γ) (c γ) * Y * (combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def IsPolynomialRingsEqPred556 : Prop := IsMatrixLinearIffPred110 → IsMatrixLinearIffPred122 → TorsionPoints → IsArtinGaloisExistsPred578 → IsSubmoduleAbsProdEventuallyPred

end OptimalSubvarieties.MatrixLinearNs1428
