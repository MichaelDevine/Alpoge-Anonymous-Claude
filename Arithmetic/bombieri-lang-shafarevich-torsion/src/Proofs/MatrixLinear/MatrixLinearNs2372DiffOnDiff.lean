import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsDiffOnDiffMatrixMemPred (u : ArtinGaloisNs1088 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ absDef_314 g}
structure NormStruct20 (M b : ℕ) (u : ArtinGaloisNs1088 g → ℂ) : Prop where
  artin_galois_prop_lem_1672 : IsDiffOnDiffMatrixMemPred u
  inv : ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, ∀ s : ℂ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ absDef_314 g, ‖u τ‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ b
def polynomial_rings_prop_of_mvpoly_poly_lem_412 (M : ℕ) (T : Finset (MatrixLinearNs1568 g M)) (τ : ArtinGaloisNs1088 g) : ℂ := ∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i
def ConvexMeasureNs108 (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (AbelianHeightsNs14 g ℝ)) (J₀ : AbelianHeightsNs14 g ℝ), ∃ R : ℝ,
  ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ → artinGaloisDef_132 τ - J₀ ∈ U → R ≤ sumDef_590 τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    witt_subspace_exists_lem_2 S ∈ U ∧ η * sumDef_590 τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ CombinatoricsGraphNs10 c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def ConvexMeasureCellNs8 (g M : ℕ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) ∧ ConvexMeasureNs108 g c c' η ∧ Base g M c' 𝒯
def IsMatrixLinearExistsPred50 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ 𝒯, ConvexMeasureCellNs8 g M 𝒯
structure ComplexAnalyticNs64 (X : Set (ArtinGaloisNs1088 g)) (τ₀ : ArtinGaloisNs1088 g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → ArtinGaloisNs1088 g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  artin_galois_prop_lem_1672 : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  IsAbsExistsPred156 : Φ '' D = X
  inv : ∃ Ψ : ArtinGaloisNs1088 g → Fin m → ℂ, ContinuousOn Ψ (absDef_314 g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  core_arithmetic_eq_lem_19028 : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def cone_2 {κ : Type} (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (X : Set (ArtinGaloisNs1088 g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def IsDiffOnDiffEqPred4 : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def IsMatrixLinearEqPred172 : Prop := IsDiffOnDiffEqPred4 → MvpolyPolyIdealStruct116
def CombinatoricsGraphNs6 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ ConvexMeasureNs108 g c c' η
def IsMatrixLinearEqPred1440 : Prop := IsConvexMeasureEqPred2 → IsArtinGaloisExistsPred504 → CombinatoricsGraphNs6 → IsMatrixLinearExistsPred50
def MatrixLinearNs2 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 →
  (∀ γ : IsMultiplicativeSpectrumPoint g, γ ∈ artin_galois_exists_of_submodule_lem g M ↔ ∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ))) ∧
  (artin_galois_exists_of_submodule_lem g M).Normal ∧ (artin_galois_exists_of_submodule_lem g M).FiniteIndex ∧ (∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ≠ 0) ∧
  (∀ (γ : IsMultiplicativeSpectrumPoint g) W, Closed2 (artinGaloisDef_872 M) W → Closed2 (artinGaloisDef_872 M) (arithmeticAction γ.1 '' W)) ∧
  (∀ W, Closed2 (artinGaloisDef_872 M) W → abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) W = W) ∧
  (∀ (γ : IsMultiplicativeSpectrumPoint g), ∀ τ ∈ absDef_314 g, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), P.IsHomogeneous k → NormStruct20 M k fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P
def MatrixLinearNs2338 : Prop := ∀ g (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∃ D Φ, ComplexAnalyticNs64 (submoduleAbsDef 𝔩 τ₀) τ₀ (finrankDef_12 𝔩 τ₀) D Φ
def MatrixLinearNs224 : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def PolynomialRingsNs1828 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ submoduleAbsDef 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : ArtinGaloisNs1088 g → ℂ) (s : ℝ), NormStruct20 M k u → 0 ≤ s →
    (∀ τ ∈ submoduleAbsDef 𝔩 τ₀, ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, τ ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) K ∨
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k)
def IsDiffOnDiffNormLePred2 : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def ArtinGaloisNs1548 : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def IsCardExistsPred108 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (ArtinGaloisNs1088 g), ↑E ⊆ submoduleAbsDef 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ finrankDef_12 𝔩 τ₀ ∧
    ∀ u, NormStruct20 M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, u τ = 0
def PolynomialRingsNs2220 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → ArtinGaloisNs1088 g → ℂ), (∀ i, NormStruct20 M (b i) (u i)) → (vanishingIdeal ℂ (cone_2 b u (submoduleAbsDef 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (finrankDef_12 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (finrankDef_12 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (cone_2 b u (submoduleAbsDef 𝔩 τ₀))
def IsCompactNormExistsPred : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ absDef_314 g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ absDef_314 g, ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 ^ g ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ → τ ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) K
def MatrixLinearNs2604 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (X : Set (ArtinGaloisNs1088 g)) τ₀ m D Φ, X ⊆ absDef_314 g → ComplexAnalyticNs64 X τ₀ m D Φ →
  (∀ u, IsDiffOnDiffMatrixMemPred u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ (Fin.tail w))) 0)
def IsDiffAbsExistsPred : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → ArtinGaloisNs1088 g → ℂ), (∀ i, NormStruct20 M (b i) (u i)) →
  let A := cone_2 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) u) (submoduleAbsDef 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def MatrixLinearNs1014 : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end MatrixLinearNs2372
