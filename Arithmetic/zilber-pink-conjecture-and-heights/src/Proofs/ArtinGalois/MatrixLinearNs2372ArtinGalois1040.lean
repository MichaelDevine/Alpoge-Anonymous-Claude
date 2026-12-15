import Proofs.MatrixLinear.MatrixLinearNs2372ArtinGaloisNs1088

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev artinGaloisDef_1040 (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)
abbrev MatrixLinearNs1568 (g M : ℕ) := artinGaloisDef_1040 g → Fin M
abbrev PlacedSiteTensor (g : ℕ) (R : Type) := Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def mvpolyPolyDef_720 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : ℂ := mvpolyPolyDef_720 τ fun i => ((c i : ℕ) : ℚ) / M
def IsMvpolyPolyCoeffExistsPred6 (K : Set ℂ) (M : ℕ) : Set (ArtinGaloisNs1088 g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P}
def artinGaloisDef_872 (M : ℕ) : Set (ArtinGaloisNs1088 g → ℂ) := IsMvpolyPolyCoeffExistsPred6 Set.univ M
def ConvexMeasureNs1122 {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def artin_galois_exists_of_submodule_lem (g M : ℕ) : Subgroup (IsMultiplicativeSpectrumPoint g) :=
  Subgroup.closure {γ | ∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ))}
def abelian_heights_le_lem_94 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (X : Set (ArtinGaloisNs1088 g)) : Set (ArtinGaloisNs1088 g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = arithmeticAction γ.1 τ'}
def ConvexMeasureNs412 (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def artin_galois_eq_lem_56 (M : ℕ) (c₀ : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : ℂ := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀
def PolynomialRingsDegreesNs (F : Subfield ℂ) (M d : ℕ) (τ : ArtinGaloisNs1088 g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, artin_galois_eq_lem_56 M c₀ τ c ∈ L
def artinGaloisDef_1512 (α : AbelianHeightsNs14 g ℚ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def CombinatoricsGraphNs10 (c : ℝ) (τ : ArtinGaloisNs1088 g) : Prop :=
  τ ∈ absDef_314 g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def artinGaloisDef_132 (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : AbelianHeightsNs14 g ℚ) : AbelianHeightsNs14 g ℝ := A.map (Rat.cast : ℚ → ℝ)
def combinatoricsGraphDef_32 (A : AbelianHeightsNs14 g ℤ) : AbelianHeightsNs14 g ℚ := A.map (Int.cast : ℤ → ℚ)
def PolynomialRingsNs660 {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def IsMatrixMatrixEqZeroPred2 (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, PolynomialRingsNs660 A
abbrev matrixLinearDef_666 (𝔩 : Lie g) : Submodule ℝ (AbelianHeightsNs14 g ℝ) := submoduleDef_216 (𝔩 : Set (AbelianHeightsNs14 g ℚ))
def ArtinGaloisNs1668 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop :=
  τ ∈ absDef_314 g ∧ IsMatrixMatrixEqZeroPred2 𝔩 ∧ ∀ A ∈ 𝔩, artinGaloisDef_132 τ * toR A - toR A * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩
def norm_sum_le_lem (τ : ArtinGaloisNs1088 g) : Submodule ℝ (AbelianHeightsNs14 g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (artinGaloisDef_132 τ) + LinearMap.mulRight ℝ (artinGaloisDef_132 τ))
def submoduleAbsDef (𝔩 : Lie g) (τ₀ : ArtinGaloisNs1088 g) : Set (ArtinGaloisNs1088 g) := {τ ∈ absDef_314 g | artinGaloisDef_132 τ - artinGaloisDef_132 τ₀ ∈ matrixLinearDef_666 𝔩}
def finrankDef_12 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : ℕ := Module.finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) / 2
def CoreArithmeticNs236 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop := ArtinGaloisNs1668 𝔩 τ ∧ ∀ h_step_hyp_27536 : Lie g, matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 h_step_hyp_27536 → 𝔩 ≤ h_step_hyp_27536
def ConvexMeasureNs1540 (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop := τ ∈ absDef_314 g ∧ IsMatrixMatrixEqZeroPred2 𝔥 ∧ artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥
def submoduleDef_14 (τ : ArtinGaloisNs1088 g) : Lie g := sInf {𝔥 | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥}
def sd (τ : ArtinGaloisNs1088 g) : ℕ := finrankDef_12 (submoduleDef_14 τ) τ
def SchemesCurvesNs30 (U : Set (AbelianHeightsNs14 g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : AbelianHeightsNs14 g ℤ, ∃ B : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B) * Y).trace = 0
def CombinatoricsGraphNs366 (τ : ArtinGaloisNs1088 g) : Prop := τ ∈ absDef_314 g ∧ ∃ t : AbelianHeightsNs14 g ℚ, PolynomialRingsNs660 t ∧
  ∀ A : AbelianHeightsNs14 g ℚ, PolynomialRingsNs660 A → A * t = t * A → artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ

def TensorLiouvilleNs68 (N : ℕ) (A B : AbelianHeightsNs14 g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure SchemesCurvesNs244 (σ : ℂ ≃+* ℂ) (τ τ' : ArtinGaloisNs1088 g) (u : ℕ → AbelianHeightsNs14 g ℤ) : Prop where
  src : τ ∈ absDef_314 g
  tgt : τ' ∈ absDef_314 g
  core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    TensorLiouvilleNs68 N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : artinGaloisDef_1040 g → ℤ,
    σ (mvpolyPolyDef_720 τ fun i => (y i : ℚ) / N) = κ * mvpolyPolyDef_720 τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def CoreArithmeticNs2200 (u₁ tensorLiouvilleDef_56 : ℕ → AbelianHeightsNs14 g ℤ) (α β : AbelianHeightsNs14 g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : AbelianHeightsNs14 g ℤ), 0 < D ∧ combinatoricsGraphDef_32 A = (D : ℚ) • α ∧ combinatoricsGraphDef_32 B = (D : ℚ) • β ∧
    ∀ N, 0 < N → TensorLiouvilleNs68 N (tensorLiouvilleDef_56 N * A) (B * u₁ N)
def CombinatoricsGraphNs26 (u : ℕ → AbelianHeightsNs14 g ℤ) (U U' : Set (AbelianHeightsNs14 g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ U → ∃ B : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 B ∈ U' ∧ TensorLiouvilleNs68 N (u N * A) (B * u N)

def ComplexAnalyticNs154 {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def IsMvpolyPolyMatrixExistsPred142 {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def artinGaloisDef_934 {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def ArtinGaloisNs2220 (τ : ℂ → ArtinGaloisNs1088 g) : Prop :=
  ComplexAnalyticNs154 (artinGaloisDef_934 τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ absDef_314 g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def matrix_linear_exists_lem_20 {R : Type} [CommRing R] (v : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) : AbelianHeightsNs14 g R :=
  Matrix.of fun i j => ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, v (i, j) q * Y q.1 q.2
def matrixDef_792 (τ : ArtinGaloisNs1088 g) : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ := fromCols (1 : ArtinGaloisNs1088 g) (-τ)
def matrixDef_106 (τ : ArtinGaloisNs1088 g) : Matrix (artinGaloisDef_1040 g) (Fin g) ℂ := fromRows τ (1 : ArtinGaloisNs1088 g)
def WittSubspacePointsNs4 (v : PlacedSiteTensor g ℂ) (τ : ArtinGaloisNs1088 g) : Prop := ∀ Y : AbelianHeightsNs14 g ℂ,
  (matrixDef_792 τ * Y * matrixDef_106 τ = 0 → matrixDef_792 τ * matrix_linear_exists_lem_20 v Y * matrixDef_106 τ = 0) ∧
  (matrixDef_792 τ * Y = 0 ∧ Y * matrixDef_106 τ = 0 → matrixDef_792 τ * matrix_linear_exists_lem_20 v Y = 0 ∧ matrix_linear_exists_lem_20 v Y * matrixDef_106 τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) : Prop where
  artin_galois_prop_lem_1672 : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ absDef_314 g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : IsMultiplicativeSpectrumPoint g, ∃ (π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (ζ : MatrixLinearNs1568 g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ absDef_314 g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) (π i) = s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i
  polynomial_rings_prop_of_mvpoly_poly_lem_412 : ∀ τ ∈ absDef_314 g, ∃ T ∈ 𝒯, ∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, CombinatoricsGraphNs10 c τ → (∃ i, δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) ∧ (∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : MatrixLinearNs1568 g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ absDef_314 g, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P = 0) → eval x P = 0) → ∃ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) x
  sep : ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') → ∃ γ ∈ artin_galois_exists_of_submodule_lem g M, τ' = arithmeticAction γ.1 τ
  polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ γ ∈ artin_galois_exists_of_submodule_lem g M, TensorLiouvilleNs68 (2 * M) γ.1 1 ∨ TensorLiouvilleNs68 (2 * M) γ.1 (-1)
  core_arithmetic_eq_lem_19028 : ∀ τ ∈ absDef_314 g, ∀ (Δ : ArtinGaloisNs1088 g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ + t • Δ) i) 0 = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) → Δ = 0
def IsConvexMeasureEqPred2 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def IsArtinGaloisExistsPred504 : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)
def MvpolyPolyIdealStruct116 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def MatrixLinearNs1428 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (τ : ℂ → ArtinGaloisNs1088 g) (c₀ : MatrixLinearNs1568 g M), ArtinGaloisNs2220 τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ submoduleAbsDef 𝔩 (τ 0)) ∧
    ∀ a b, IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 τ) → IsMvpolyPolyMatrixExistsPred142 b (fun t => artin_galois_eq_lem_56 M c₀ (τ t)) → finrankDef_12 𝔩 (τ 0) + 1 ≤ a + b
def WittSubspaceNs26 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ W : Set (ArtinGaloisNs1088 g), Subvariety (artinGaloisDef_872 M) W →
  ∃ (B : Set (ArtinGaloisNs1088 g)) (h : ArtinGaloisNs1088 g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ artinGaloisDef_872 M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) B) ∧
    (∀ M', ∀ f ∈ artinGaloisDef_872 M', ∀ f' ∈ artinGaloisDef_872 M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, CoreArithmeticNs236 𝔩 τ ∧ B ⊆ submoduleAbsDef 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → IsMultiplicativeSpectrumPoint g),
      (∀ i, γ i ∈ artin_galois_exists_of_submodule_lem g M ∧ ∀ τ ∈ B, arithmeticAction (γ i).1 τ ∈ B) ∧ ∀ Y : AbelianHeightsNs14 g ℚ, PolynomialRingsNs660 Y →
        A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y)
def MvpolyPolyIdealStruct166 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (V : Set (ArtinGaloisNs1088 g)) (c ε : ℝ), Closed2 (artinGaloisDef_872 M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (ArtinGaloisNs1088 g)) (v : ArtinGaloisNs1088 g → PlacedSiteTensor g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ CombinatoricsGraphNs10 c p ∧ WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ),
      ArtinGaloisNs2220 τ ∧ ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ WittSubspacePointsNs4 (w t) (τ t)
def IsArtinGaloisExistsPred502 (F : Subfield ℂ) (M : ℕ) (V : Set (ArtinGaloisNs1088 g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, PolynomialRingsDegreesNs F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), ConvexMeasureNs1540 𝔥 τ ∧ finrankDef_12 𝔥 τ = sd τ ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ N ≤ c * d ^ κ
def IsArtinGaloisEqPred1432 : Prop := ∀ g, ConvexMeasureNs412 fun M => IsArtinGaloisExistsPred502 ⊥ M (absDef_314 g)

def IsArtinGaloisExistsPred268 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ absDef_314 g, ∃ τ' u, SchemesCurvesNs244 σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def IsArtinGaloisExistsPred196 : Prop := ∀ g σ (τ τ' τ'' : ArtinGaloisNs1088 g) u u'' (α : AbelianHeightsNs14 g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  SchemesCurvesNs244 σ τ τ' u → SchemesCurvesNs244 σ (artinGaloisDef_1512 α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, CoreArithmeticNs2200 u u'' α β ∧ τ'' = artinGaloisDef_1512 β τ'
def IsArtinGaloisExistsPred34 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u →
  (∃ u', SchemesCurvesNs244 σ.symm τ' τ u' ∧ ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1) ∧
  ∀ φ : AbelianHeightsNs14 g ℚ, artinGaloisDef_132 τ * toR φ = toR φ * artinGaloisDef_132 τ → ∃ φ', CoreArithmeticNs2200 u u φ φ' ∧ artinGaloisDef_132 τ' * toR φ' = toR φ' * artinGaloisDef_132 τ'
def IsArtinGaloisMemPred24 : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : ArtinGaloisNs1088 g) u u', SchemesCurvesNs244 σ τ τ' u → SchemesCurvesNs244 σ' τ' τ'' u' →
    SchemesCurvesNs244 (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : IsMultiplicativeSpectrumPoint g, ∀ τ ∈ absDef_314 g, TensorLiouvilleNs68 4 γ.1 1 ∨ TensorLiouvilleNs68 4 γ.1 (-1) → SchemesCurvesNs244 (RingEquiv.refl ℂ) τ (arithmeticAction γ.1 τ) fun _ => γ.1
def ArtinGaloisStruct436 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (𝔩 : Lie g) τ, ArtinGaloisNs1668 𝔩 τ →
  Subvariety (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) ∧ dim (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) = finrankDef_12 𝔩 τ
def IsFinrankExistsPred106 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, CoreArithmeticNs236 𝔩 τ → ∃ h_step_hyp_27536 : Lie g, CoreArithmeticNs236 h_step_hyp_27536 τ' ∧ CombinatoricsGraphNs26 u 𝔩 h_step_hyp_27536 ∧
    Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 ∧ finrankDef_12 h_step_hyp_27536 τ' = finrankDef_12 𝔩 τ ∧ (𝔩 ≤ submoduleDef_14 τ → h_step_hyp_27536 ≤ submoduleDef_14 τ') ∧
    ∀ τ₁ ∈ submoduleAbsDef 𝔩 τ, ∃ τ₁' ∈ submoduleAbsDef h_step_hyp_27536 τ', ∃ u₁, SchemesCurvesNs244 σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : IsMultiplicativeSpectrumPoint g,
      TensorLiouvilleNs68 4 γ.1 1 ∧ arithmeticAction γ.1 '' submoduleAbsDef h_step_hyp_27536 τ' = submoduleAbsDef h_step_hyp_27536 τ' ∧ TensorLiouvilleNs68 N (u₁ N) (γ.1 * u N)
def IsAbsExistsPred70 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔩 τ →
  SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N → ∃ v : PlacedSiteTensor g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A)) * Y).trace = 0
def IsArtinGaloisEqPred1498 : Prop := ∀ g, ConvexMeasureNs412 fun M => WellDefined (artinGaloisDef_872 M) (artin_galois_exists_of_submodule_lem g M) ∧ IsAbsEqPred30 (artinGaloisDef_872 M) (artin_galois_exists_of_submodule_lem g M)

end MatrixLinearNs2372
