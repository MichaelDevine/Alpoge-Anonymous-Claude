import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.PolynomialRings.MixedShimuraSchemesCurves666

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial Filter Topology
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open OptimalSubvarieties (co absDef_574 matrixLinearDef_1370 tensorLiouvilleDef_74)
open CoreArithmeticNs1418 (PolynomialRingsNs232 E ContainsSpecialLinear)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)

def detDef_12 {g r : ℕ} (T : ArtinGaloisNs1088 (g + r)) : ℝ := ((OptimalSubvarieties.tau_2 T).map im).det
structure PolynomialRingsNs972 (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, OptimalSubvarieties.MatrixLinearNs1276 β ∧ ∀ T ∈ absDef_574 g r, ∃ s : ℂ, co M (MatrixLinearNs2372.arithmeticAction β.1 T) = s • co M T ∧
    s ^ (2 * a) = (MatrixLinearNs2372.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ absDef_574 g r, 1 ≤ C * (‖co M T‖ ^ 4 * detDef_12 T)
  submodule_mem_lem_284 : ∀ T₁ ∈ absDef_574 g r, ∃ k ≤ b, ∃ h : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ absDef_574 g r, ∀ i j, Real.exp |(matrixLinearDef_1370 T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  matrix_linear_le_of_mvpoly_poly_lem_2 : ∀ T₁ ∈ absDef_574 g r, ∃ U : Finset (MatrixLinearNs2372.MatrixLinearNs1568 g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ absDef_574 g r, (∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * detDef_12 T ^ (U.card + m) ≤ C
structure CoreArithmeticStepNs2 (D : PolynomialRingsNs280) {κ : Type} [Fintype κ] (t : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (Λ : Set (matrixLinearDef_768 D.n)) (a j b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  artin_galois_prop_lem_1672 : 0 < a ∧ 0 < j ∧ D.ComplexAnalyticNs154 𝒥 ∧ ∀ i, D.ComplexAnalyticNs154 (t · i)
  law : ∀ δ ∈ Λ, PureShimura.IsMatrixLinearEqPred634 D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (arithmeticAction δ y) = s • t y ∧ s ^ a * 𝒥 (arithmeticAction δ y) = D.detDef_26 (IsAbsPropPred2 D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ j))
  matrix_linear_le_of_mvpoly_poly_lem_2 : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
structure ArtinGaloisNs2462 (q : ℕ) (s : MvPolynomial (Fin n × Fin (matrixLinearDef_510 D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ), schemesCurvesDef_666 s (F * u) = u.det ^ q * schemesCurvesDef_666 s F
  ne : ∀ μ F, IsFrame D μ₀ μ F → schemesCurvesDef_666 s (of F) ≠ 0
  law : ∀ μ F, IsFrame D μ₀ μ F → ∀ (γ : matrixLinearDef_768 n) (β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), OptimalSubvarieties.MatrixLinearNs1276 β → PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x) →
    ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = matrix_linear_eq_lem_120 β δ (e.σ μ') ∧
      schemesCurvesDef_666 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (MatrixLinearNs2372.den β.1 (e.σ μ').1).det * B.D.detDef_26 (IsAbsPropPred2 B.D δ) (e.σ μ').2 ^ q = schemesCurvesDef_666 s (of F)
  idx : ∀ μ F, IsFrame D μ₀ μ F → ∀ t ∈ matrixLinearDef_1292 D.L D.w ℂ 2, schemesCurvesDef_666 s ((1 + ad D.L ℂ t)ᵀ * of F) = schemesCurvesDef_666 s (of F)
  nm : ∀ μ F, IsFrame D μ₀ μ F → ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖schemesCurvesDef_666 s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (detDef_12 (e.σ μ').1 * matrixMatrixDef_4 B.D (e.σ μ').2 ^ q) =
      ‖schemesCurvesDef_666 s (of F)‖ ^ 2 * (detDef_12 (e.σ μ).1 * matrixMatrixDef_4 B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (matrixLinearDef_768 B.D.n)) (Γ : Subgroup (matrixLinearDef_768 n)) : Prop := ∀ γ ∈ Γ, IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x
def MatrixLinearNs1250 (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', PureShimuraBounds.AbelianHeightsNs252 b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ matrixLinearDef_1292 D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def CombinatoricsGraphNs1064 (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => diff_deriv_eq_lem (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def CoreArithmeticNs2000 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def IsSubmoduleLtPred2 (Q : ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r) (_ : CoreArithmeticNs40 D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (matrixLinearDef_768 n) → ℕ → Prop) : Prop :=
  IsPolynomialRingsEqPred1054 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, ContainsSpecialLinear b → a ≤ b → a' ≤ b → j ≤ b → MatrixLinearNs1250 e b →
    PolynomialRingsNs972 g r M a b → CoreArithmeticStepNs2 B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (artin_galois_exists_lem_240 (co M) t) Γ b
def MatrixLinearNs2598 : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ _ _ _ _ e => ∃ q s, ArtinGaloisNs2462 e q s
def IsPolynomialRingsExistsPred64 : Prop := ∀ g M r R, ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R → ∃ a ≤ E 1 R, PolynomialRingsNs972 g r M a (E 1 R)
def IsMatrixEventuallyPred2 : Prop := IsPolynomialRingsEqPred1150 fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  CoreArithmeticStepNs2 B.D (fun y => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) {δ | ∃ δ' ∈ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g' M, PureShimuraBounds.B.IsFinrankEqPred22 τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ MatrixLinearNs2372.absDef_314 g'
def mvpolyPolyDef_184 : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ _ _ _ _ e => ∀ R, IsMatrixExistsPred86 e R → MatrixLinearNs1250 e (E 3 R)
def IsMvpolyPolyAbsEqZeroPred : Prop := IsSubmoduleLtPred2 fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), PolynomialRingsNs232 Set.univ δ P →
  CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ (E 2 (δ + b)) {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | eval (Θ (e.σ μ)) P = 0}
def DynamicalSetting : Prop := IsSubmoduleLtPred2 fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ConvexMeasureNs1122 (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ formsLe D.IsWittSubspaceLePred2 μ₀ Γ δ, ∀ μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ CombinatoricsGraphNs1064 (e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) u ∧
    CoreArithmeticNs2000 (e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, F μ = 0 → u (e.σ μ) = 0
def IsPolyCoeffNatDegNeZeroPred8 : Prop := ∀ g r M (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c h_step_hyp_5426 h_step_hyp_7054 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  OptimalSubvarieties.CoreArithmeticNs3170 g M c h_step_hyp_5426 → B.D.Base M θ h_step_hyp_7054 → MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒯 → ArtinGaloisNs1668 l x →
  MatrixLinearNs2372.F.Subvariety (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) → PureShimuraBounds.B.TensorLiouvilleUltraNs (submoduleAbsDef l x) (artin_galois_exists_lem_240 (co M) θ) Δ → 0 < k → CombinatoricsGraphNs1064 (submoduleAbsDef l x) u →
  CoreArithmeticNs2000 (submoduleAbsDef l x) (artin_galois_exists_lem_240 (co M) θ) k u → ∀ p ∈ submoduleAbsDef l x, u p ≠ 0 → ∃ P, PolynomialRingsNs232 Set.univ (Δ * k) P ∧ eval (artin_galois_exists_lem_240 (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ submoduleAbsDef l x, u z = 0 → eval (artin_galois_exists_lem_240 (co M) θ z) P = 0
def submoduleMatrixDef : Prop := IsPolynomialRingsEqPred1150 fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (sumDef_8 e τ μ₀) ∧ OptimalSubvarieties.MatrixLinearNs466 𝔥 (E 2 R) ∧ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀) = sumDef_8 e τ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀
def IsPolynomialRingsEqPred262 : Prop := IsPolynomialRingsExistsPred64 → IsMatrixEventuallyPred2 → mvpolyPolyDef_184 → IsMvpolyPolyAbsEqZeroPred → ∀ F, PureShimuraBounds.PolynomialRingsNs712 F → IsCoreArithmeticEqPred2584 F
def IsPolynomialRingsEqPred674 : Prop := IsPolynomialRingsExistsPred64 → IsMatrixEventuallyPred2 → mvpolyPolyDef_184 → DynamicalSetting → IsPolyCoeffNatDegNeZeroPred8 → submoduleMatrixDef → ∀ F, PureShimuraBounds.PolynomialRingsNs712 F → IsCoreArithmeticEqPred1296 F
end MixedShimuraBounds.ArtinGaloisNs78
