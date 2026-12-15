import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyIdeal

noncomputable section

open MvPolynomial Metric Filter Topology Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace ProjectiveVarieties

def IsExpLePred14 : Prop := ∀ (p : ℕ) (w ψ : Space2 p → ℝ) (y v : Space2 p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  SmoothHypersurfaces.IsEuclidExpNormEventuallyPred (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ derivDef_60 ψ y v

def artin_galois_exists_lem_16 {n : ℕ} (l : ℝ) (y : Space2 n) (q : Space2 n × ℂ) : ℝ := l * Real.log (1 + matrixNormSumDef (q.1 - y))

open Classical in
def IsNormExistsPred16 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n), ∃ a : ℕ, ∀ (U : Set (Space2 n)) (t : Space2 n → ℂ) (y : Space2 n) (r : ℝ),
  Z.IsDiffOnDiffMemPred U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : Space2 n × ℂ → ℝ) (l : ℝ) (g : Space2 n → ℂ),
    Z.IsMatrixLinearEqPred802 w → 1 ≤ l → IsSuppSubsetPred4 (ball y r) g → ∃ h, Z.IsDiffOnDiffEqPred h ∧ ∀ U' t', Z.IsDiffOnDiffMemPred U' t' →
      mass_2 U' (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + artin_galois_exists_lem_16 l y (ξ, t' ξ)) ≤
        C * mass_2 (ball y r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j)) fun ξ => w (ξ, t ξ) + artin_galois_exists_lem_16 l y (ξ, t ξ)

def ConvexMeasureNs1540 {n : ℕ} (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) : Prop := (∀ q ∈ Z.matrix_linear_nonempty_lem_12, 0 ≤ W q) ∧ (∃ q ∈ Z.matrix_linear_nonempty_lem_12, 0 < W q) ∧
  (∀ U t, Z.IsDiffOnDiffMemPred U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.IsMatrixLinearEqPred802 fun q => Real.log (max (W q) ε)

def IsTendstoNormExistsPred2 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n) (h : ℕ → Space2 n × ℂ → ℂ), (∀ i, Z.IsDiffOnDiffEqPred (h i)) →
  (∀ U t, Z.IsDiffOnDiffMemPred U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, mass_2 (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : Space2 n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.IsDiffOnDiffEqPred f ∧
      ∀ q ∈ Z.matrix_linear_nonempty_lem_12, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def IsLogNormExistsPred4 : Prop := ∀ (n m : ℕ) (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ), ConvexMeasureNs1540 Z W → ∃ (a l : ℕ) (h : Space2 n × ℂ → ℂ)
  (B : NNReal), Z.IsDiffOnDiffEqPred h ∧ (∃ q ∈ Z.matrix_linear_nonempty_lem_12, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.IsDiffOnDiffMemPred U t →
    mass_2 U (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + matrixNormSumDef ξ)) ≤ B

def IsNormEventuallyPred6 : Prop := ∀ (n c : ℕ) (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) (π : Space2 n × ℂ → ℂ) (B : ℝ), ConvexMeasureNs1540 Z W →
  (∀ U t, Z.IsDiffOnDiffMemPred U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.matrix_linear_nonempty_lem_12, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.matrix_linear_eq_lem_10600‖ ^ c ≤ B * (1 + matrixNormSumDef q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 S q ≠ 0) ∧ (∀ q ∈ Z.matrix_linear_nonempty_lem_12, W q = 0 → abelianHeightsDef_36 S q = 0) ∧
      (Z.IsDiffOnDiffEqPred π → (∀ q ∈ Z.matrix_linear_nonempty_lem_12, 0 < W q) → ∃ S', ∀ q ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 S' q = abelianHeightsDef_36 S q * π q)

def IsNormExistsPred2 : Prop := IsMatrixLinearPropPred42 fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : CombinatoricsGraphNs30 p)
  (ev : Space2 p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.matrix_linear_nonempty_lem_12, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.matrix_linear_eq_lem_10600‖ ≤ B * (1 + matrixNormSumDef q.1) ^ c) ∧
    (∀ U t, Z.IsDiffOnDiffMemPred U t → IsDiffOnDiffMemPred τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.matrix_linear_nonempty_lem_12, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.matrix_linear_nonempty_lem_12, ev q f = ev q g * abelianHeightsDef_36 S q) ∧ (f = 0 → ∀ q ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 S q = 0)

structure IsAbelianHeightsExistsPred226 : Prop extends SmoothHypersurfaces.ExplicitBounds where
  val_fld_6448 : IsConvexMeasureIffPred16
  val_fld_4580 : TensorLiouvilleNs64
  val_fld_1618 : IsDiffOnDiffNormExistsPred4
  combinatorics_graph_exists_lem_10 : IsDiffOnDiffNormExistsPred2
  pointwise : IsDerivTotDegNormExistsPred
  val_fld_2710 : IsMvpolyPolyNatDegExistsPred2
  val_fld_898 : SmoothHypersurfaces.MvpolyPolyStruct206

structure PolynomialRingsStruct422 : Prop where
  resolve : IsAbelianHeightsExistsPred226 → IsPolynomialRingsExistsPred216
  val_fld_5226 : IsAbelianHeightsExistsPred226 → SmoothHypersurfaces.PolynomialRingsStruct350 → PolynomialRingsNs858
  val_fld_4428 : IsAbelianHeightsExistsPred226 → IsExpLePred14
  val_fld_5438 : IsAbelianHeightsExistsPred226 → ArtinGaloisNs1422 → IsExpLePred14 → IsMvpolyPolyContExistsPred2
  val_fld_754 : IsAbelianHeightsExistsPred226 → IsNormExistsPred16
  val_fld_5422 : IsAbelianHeightsExistsPred226 → IsTendstoNormExistsPred2
  IsAbsEqZeroPred18 : IsAbelianHeightsExistsPred226 → IsNormExistsPred16 → IsTendstoNormExistsPred2 → IsLogNormExistsPred4
  val_fld_518 : IsAbelianHeightsExistsPred226 → IsLogNormExistsPred4 → IsNormEventuallyPred6
  val_fld_4298 : IsAbelianHeightsExistsPred226 → IsNormExistsPred2
  val_fld_5654 : IsAbsExistsPred228 → IsMatrixLinearFrequentlyPred2 → IsExpLePred14 → IsNormEventuallyPred6 → IsNormExistsPred2 → IsContNormEventuallyPred

theorem polynomial_rings_eq_lem_210 (o : CoreArithmeticNs14) (u : CoreArithmeticStruct16) (q : CoreArithmeticStruct372) (core_arithmetic_eq_lem_15176 : ArtinGaloisNs3144) (z : IsAbelianHeightsExistsPred226) (y : PolynomialRingsStruct422) : IsMatrixLinearExistsPred146 ∧ IsMvpolyPolyIdealExistsPred182 :=
  core_arithmetic_prop_lem_3552 o u q core_arithmetic_eq_lem_15176 (y.resolve z) (y.val_fld_5438 z (q.null o) (y.val_fld_4428 z)) (y.val_fld_5654 (q.val_fld_6412 o) (q.val_fld_3758 o)
    (y.val_fld_4428 z) (y.val_fld_518 z (y.IsAbsEqZeroPred18 z (y.val_fld_754 z) (y.val_fld_5422 z))) (y.val_fld_4298 z))
    (y.val_fld_5226 z o.val_fld_4424)

end ProjectiveVarieties
