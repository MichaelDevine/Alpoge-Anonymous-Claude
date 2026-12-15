import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 matrixDef_792 toR combinatoricsGraphDef_32 PolynomialRingsNs660 ConvexMeasureNs412)
open MvPolynomial

section
variable {g : ℕ}
def matrixDef_582 {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def AbelianHeightsNs490 {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def MatrixLinearNs1120 (N : ℕ) (τ τ' : ArtinGaloisNs1088 g) (φ : AbelianHeightsNs14 g ℚ) : Prop := φ.det ≠ 0 ∧ AbelianHeightsNs490 N φ ∧ matrixDef_582 φ ≤ N ∧ toR φ * artinGaloisDef_132 τ = artinGaloisDef_132 τ' * toR φ
variable (D : PolynomialRingsNs280) (l : CoreArithmeticNs1920 D.n ℚ) (r : Fin D.n → AbelianHeightsNs14 g ℚ) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g)
def core_arithmetic_le_lem_14 (x : IsPolynomialRingsEqPred490 D.n ℝ) : AbelianHeightsNs14 g ℝ := ∑ k, x k • toR (r k)
structure ConvexMeasureNs1758 (B : ℕ) (q : ℚ) : Prop where
  inv : D.MatrixLinearNs62 D l ∧ l * l = 1 ∧ IsMatrixMatrixExistsPred24 B l ∧ (∀ k, AbelianHeightsNs490 B (r k)) ∧ 0 < q
  lie : ∀ x x', coreArithmeticDef_224 l x = x → coreArithmeticDef_224 l x' = x' → PolynomialRingsNs660 (core_arithmetic_le_lem_14 D r x) ∧
    core_arithmetic_le_lem_14 D r x * core_arithmetic_le_lem_14 D r x' - core_arithmetic_le_lem_14 D r x' * core_arithmetic_le_lem_14 D r x = core_arithmetic_le_lem_14 D r (ad D.L ℝ x *ᵥ x')
  cen : ∃ (ζ : AbelianHeightsNs14 g ℝ) (Z : Set (AbelianHeightsNs14 g ℤ)), ζ ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' Z) ∧ (∀ A ∈ Z, matrixDef_582 A ≤ B ∧ PolynomialRingsNs660 A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, coreArithmeticDef_224 l x = x → MatrixLinearNs2372.matrixMatrixDef_80 A * core_arithmetic_le_lem_14 D r x = core_arithmetic_le_lem_14 D r x * MatrixLinearNs2372.matrixMatrixDef_80 A) ∧
      ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ y ∈ absDef_314 g ∧ artinGaloisDef_132 (τ y) = (2 : ℝ) • core_arithmetic_le_lem_14 D r y + ζ
  mvpoly_poly_tot_deg_le_lem_20 : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ v, coreArithmeticDef_224 l v = v → (v ∈ D.pp y → (core_arithmetic_le_lem_14 D r v ^ 2).trace = q * euclid_norm_eq_lem_8 D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(core_arithmetic_le_lem_14 D r v ^ 2).trace ≤ B * euclid_norm_eq_lem_8 D y v)
structure CoreArithmeticNs1748 (p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  artin_galois_prop_lem_1672 : D.ComplexAnalyticNs154 𝒥 ∧ ∀ i j, ∃ f, D.ComplexAnalyticNs154 f ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ y i j = f y
  norm_integral_eq_of_measurable_lem : ∃ C > 0, ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.TensorLiouvilleNs68 3 δ.1 1 → matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ (arithmeticAction γ y) = MatrixLinearNs2372.arithmeticAction δ.1 (τ y)) →
    ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), 𝒥 (arithmeticAction γ y) * (MatrixLinearNs2372.den δ.1 (τ y)).det ^ b = D.detDef_26 (IsAbsPropPred2 D γ) y ^ p * 𝒥 y
def core_arithmetic_ne_zero_lem_632 (B₀ : MatrixLinearNs718 D.L D.y₀) (y : IsPolynomialRingsEqPred490 D.n ℝ) (S : Matrix (Fin D.n) (Fin (deriv_eq_zero_lem D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * AbelianHeightsNs16.matrix_norm_sum_eq_lem D B₀ y :)
def mvpolyPolyIdealDef_138 (σ : ArtinGaloisNs1088 g) (S : Matrix (artinGaloisDef_1040 g) (Fin g) ℤ) : ℂ := Matrix.det (matrixDef_792 σ * S.map (Int.cast : ℤ → ℂ) :)
def coreArithmeticDef_2398 (B₀ : MatrixLinearNs718 D.L D.y₀) (p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := CoreArithmeticNs86 B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (deriv_eq_zero_lem D)) ℤ // ∀ j, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (Sᵀ j)) ≤ T} => 𝒥 y * core_arithmetic_ne_zero_lem_632 D B₀ y S ^ p)
  fun S : {S : Matrix (artinGaloisDef_1040 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    mvpolyPolyIdealDef_138 (τ y) S ^ b)
def CoreArithmeticNs82 (Γ : ℕ → Subgroup (matrixLinearDef_768 D.n)) (A : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.TensorLiouvilleNs68 (d * N) δ.1 1 → τ x' = MatrixLinearNs2372.arithmeticAction δ.1 (τ x) → ∃ γ ∈ Γ N, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ ∧ arithmeticAction γ '' A = A ∧
    arithmeticAction γ x = x' ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ (arithmeticAction γ y) = MatrixLinearNs2372.arithmeticAction δ.1 (τ y)
def absMeasurableDef (M b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (i : MatrixLinearNs2372.MatrixLinearNs1568 g M) : ℂ := 𝒥 y * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y) i ^ (2 * b)
end
def MatrixLinearNs2340 (g M b : ℕ) : Prop := ∀ (δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (s : ℂ), ∀ τ ∈ absDef_314 g, δ ∈ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction δ.1 τ) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ →
  s ^ (2 * b) = (MatrixLinearNs2372.den δ.1 τ).det ^ b
def ConvexMeasureStruct96 (P : ℕ → ℚ → ∀ (D : PolynomialRingsNs280) {g : ℕ}, CoreArithmeticNs1920 D.n ℚ → (Fin D.n → AbelianHeightsNs14 g ℚ) → (IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) l r τ B, D.n ≤ n → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B : ℕ) → ConvexMeasureNs1758 (g := g) D l r τ B q → P c q D l r τ B

def IsArtinGaloisIffPred26 : Prop := ∀ g, ConvexMeasureNs412 fun M => (∃ b > 0, MatrixLinearNs2340 g M b) ∧ ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) δ.1 1 → δ ∈ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M
def IsMatrixDetExistsPred58 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (MatrixLinearNs2372.MatrixLinearNs1568 g M) (MatrixLinearNs2372.MatrixLinearNs1568 g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ CombinatoricsGraphNs186 ((N + 2) ^ c) d ∧ (∀ i j, CombinatoricsGraphNs186 ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ absDef_314 g, ∀ i, d * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.artinGaloisDef_1512 α τ) i ^ 2 =
      ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det * (A *ᵥ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N ^ c) τ) i ^ 2
def IsMatrixLinearExistsPred290 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((N + 2) ^ c) d ∧
  ∀ i, CombinatoricsGraphNs12 (absDef_314 g) ((N + 2) ^ c) 1 (fun τ => d * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ i) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)
def IsMatrixLinearEqPred1802 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → IsMatrixDetExistsPred58 → IsMatrixLinearExistsPred290 → IsDetExistsPred2
def CardStruct2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : ArtinGaloisNs1088 g), 0 ≤ B → MatrixLinearNs1120 N τ τ' φ →
  matrixDef_792 τ' * polynomial_rings_eq_of_matrix_lem_166 φ = Λ * matrixDef_792 τ → CoreArithmeticNs86 B (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
    CoreArithmeticNs86 ((B + N + 2) ^ c) (Sum.elim (fun i => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2) fun i => Λ.det * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' i ^ 2)
def IsMatrixLinearEqPred1750 : Prop := IsDetExistsPred2 → IsPolyCoeffNatDegExistsPred10 → CardStruct2
def IsMvpolyPolyAbsExistsPred12 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : CoreArithmeticNs1920 m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → IsMatrixMatrixExistsPred24 B ψ → IsMatrixMatrixExistsPred24 B ψ⁻¹ → IsMatrixMatrixExistsPred24 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (artinGaloisDef_1040 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (artinGaloisDef_1040 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ AbelianHeightsNs490 ((B + 2) ^ c) σ ∧ AbelianHeightsNs490 ((B + 2) ^ c) σ'
def IsSubmoduleLogAbsExistsPred : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : CoreArithmeticNs1920 m ℝ) (U : Set (CoreArithmeticNs1920 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (MatrixLinearNs2372.matrixMatrixDef_80 u)ᵀ * Q = -(Q * MatrixLinearNs2372.matrixMatrixDef_80 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, CombinatoricsGraphNs186 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def IsSubmoduleDetAbsExistsPred : Prop := ConvexMeasureStruct96 fun c _ D g l r τ B => (∀ i j, ∃ f, D.ComplexAnalyticNs154 f ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ y i j = f y) ∧
  Set.InjOn τ (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), (∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∃ Λ : ArtinGaloisNs1088 g, Λ.det ≠ 0 ∧
    matrixDef_792 (τ x) * (1 + ∑ k, D.co y x k • polynomial_rings_eq_of_matrix_lem_166 (r k)) = Λ * matrixDef_792 (τ y)) ∧ ∀ Z, MatrixLinearReductionNs D Z y → (∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, ∀ i j,
      |artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (IsMultiplicativeSpectrumPoint D Z y → ∃ U : Set (AbelianHeightsNs14 g ℤ), artinGaloisDef_132 (τ y) ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U) ∧
        ∀ A ∈ U, PolynomialRingsNs660 A ∧ matrixDef_582 A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def IsMatrixLinearEqPred1974 : Prop := MatrixLinearNs2372.IsArtinGaloisExistsPred504 → CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → CardStruct10 → IsSubmoduleDetAbsExistsPred
def IsAnalyticEqPred : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : PolynomialRingsNs280) l r τ B, D.n ≤ n → IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D l r τ B q →
  ∃ 𝒥, D.ComplexAnalyticNs154 𝒥 ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = ((τ y).map im).det ^ b
def IsMatrixLinearExistsPred276 : Prop := ∀ p b, ConvexMeasureStruct96 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsFrame D.L D.y₀ D.y₀ B₀ → CoreArithmeticNs1748 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → ∀ T' ≥ (B + T + 2) ^ c, coreArithmeticDef_2398 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def IsMatrixLinearEqPred1080 : Prop := CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → CardStruct10 → IsMatrixLinearExistsPred208 → IsMatrixLinearExistsPred504 → IsSubmoduleLogAbsExistsPred → IsSubmoduleDetAbsExistsPred → IsMatrixLinearExistsPred276
def IsMatrixLinearExistsPred414 : Prop := ConvexMeasureStruct96 fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, ConvexMeasureCellNs8 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
  MatrixLinearNs2372.TensorLiouvilleNs68 N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction γ y) = MatrixLinearNs2372.arithmeticAction δ.1 (τ y)
def IsMatrixLinearEqPred1710 : Prop := CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → IsMatrixLinearExistsPred208 → IsSubmoduleDetAbsExistsPred → IsMatrixLinearExistsPred414
def MvpolyPolyTotDegStruct32 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (D : PolynomialRingsNs280) r τ B q p b 𝒥, IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) (τ y)) P) ∈ D.IsNormAbsExistsPred8) ∧
    ∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖absMeasurableDef D τ M b 𝒥 y‖ ^ k
def IsPolynomialRingsEqPred232 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → MatrixLinearNs2372.IsArtinGaloisExistsPred504 → IsCardExistsPred132 → IsSubmoduleLogSumExistsPred → IsFinrankLePred84 → IsSubmoduleDetAbsExistsPred → MvpolyPolyTotDegStruct32

def IsMvpolyPolyDerivExistsPred12 {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def IsValExistsPred110 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  CoreArithmeticNs3798 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → IsMvpolyPolyDerivExistsPred12 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, CombinatoricsGraphNs186 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def IsMatrixLinearEqPred1716 : Prop := FinrankSubmoduleAbsStruct2 → MvpolyPolyStruct108 → IsValExistsPred110
def IsPolynomialRingsEqPred730 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (D : PolynomialRingsNs280) r τ B q p b 𝒥 Γ Y d, IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 →
  MatrixLinearNs2340 g M b → ConvexMeasureCellNs8 D Γ Y → CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → let z := fun y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)
  IsMvpolyPolyDerivExistsPred12 D.X z (deriv_eq_zero_lem D) ∧ ∀ k f, CoreArithmeticStepNs2 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def IsMatrixLinearEqPred1662 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → IsArtinGaloisIffPred26 → MatrixLinearNs2372.ArtinGaloisStruct436 → MatrixLinearNs2372.IsCompactExistsPred → IsSubmoduleDetAbsExistsPred → IsMatrixLinearExistsPred414 → MvpolyPolyTotDegStruct32 → IsPolynomialRingsEventuallyPred20 → IsPolynomialRingsEqPred730
section
variable {g : ℕ} (D : PolynomialRingsNs280) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) (M p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B c : ℕ)
def MatrixLinearNs70 : Prop := ∀ γ ∈ Γ, ∀ T y, IsMultiplicativeSpectrumPoint D T y →
  CoreArithmeticNs86 ((B + T + 2) ^ c) (Sum.elim (absMeasurableDef D τ M b 𝒥 (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p • absMeasurableDef D τ M b 𝒥 y))
def PolynomialRingsNs852 (l : CoreArithmeticNs1920 D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ,
  Span D (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (CoreArithmeticStepNs2 D Γ l (p * k)) φ ∧ ∀ T y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y →
    CoreArithmeticNs86 ((B + T + k + 2) ^ c) (Sum.elim (fun i => absMeasurableDef D τ M b 𝒥 y i ^ k) (φ y))
end
def IsMatrixLinearExistsPred516 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ D₀ n q p b c₁, IsPolynomialRingsNeZeroPred D₀ → ContainsSpecialLinear D₀ → 0 < b → MatrixLinearNs2340 g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι B B → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → d ≤ B →
  CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
def IsMatrixLinearEqPred154 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → IsArtinGaloisIffPred26 → IsDetExistsPred2 → IsSubmoduleExistsPred60 → IsSubmoduleDetAbsExistsPred → IsMatrixLinearExistsPred414 → MvpolyPolyTotDegStruct32 → IsPolynomialRingsEqPred730 → IsValExistsPred110 → IsCardExistsPred108 → IsMatrixLinearExistsPred346 → IsMatrixLinearEqZeroPred4 → FinrankSubmoduleAbsStruct2 → IsMatrixLinearExistsPred516
def IsMatrixLinearLtPred50 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ q p b c₁, 0 < b → MatrixLinearNs2340 g M b → IsSubmodulePropPred4 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, SchemesCurvesNs922 D B' (t i) l → PolynomialRingsNs852 D τ M p b 𝒥 Γ (B + B') c₁ l k) → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k

end PureShimura.CoreArithmeticNs3740
