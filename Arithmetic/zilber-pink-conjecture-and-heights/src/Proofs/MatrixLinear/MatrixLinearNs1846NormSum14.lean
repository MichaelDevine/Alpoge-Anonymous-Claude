import Proofs.CombinatoricsGraph.MatrixLinearNs1846CombinatoricsGraphNs186
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.PolynomialRings.UMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1846
open Matrix Complex MvPolynomial
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs1676 (CoreArithmeticNs1898 ArtinGaloisMemNs)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 matrixDef_792 toR combinatoricsGraphDef_32 PolynomialRingsNs660 ConvexMeasureNs412)

def normSumDef_14 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ τ ∈ absDef_314 g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → MatrixLinearNs2372.ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (σ ∘ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) → ∀ i j,
    σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ i / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ j) ∈ T
def CombinatoricsGraphNs12 {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.CombinatoricsGraphNs12 X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, CombinatoricsGraphNs186 β (l * b y i)) → CombinatoricsGraphNs186 (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure CoreArithmeticNs3798 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  matrix_linear_nonempty_lem_12 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, CombinatoricsGraphNs186 B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def MvpolyPolyStruct108 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → CoreArithmeticNs3798 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, CoreArithmeticNs146 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    CombinatoricsGraphNs186 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ CombinatoricsGraphNs12 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def IsDetExistsPred2 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → CoreArithmeticNs86 B (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
  CoreArithmeticNs86 ((B + N + 2) ^ c) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    CoreArithmeticNs86 ((B + N + 2) ^ c) (Sum.elim (fun i => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.artinGaloisDef_1512 α τ) i ^ 2)
      fun i => ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det * MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2)
def IsSubmoduleExistsPred60 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ (N : ℕ) (U : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ MatrixLinearNs2372.artinGaloisDef_132 τ * A.map Int.cast = A.map Int.cast * MatrixLinearNs2372.artinGaloisDef_132 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  MatrixLinearNs2372.artinGaloisDef_132 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → CoreArithmeticNs86 ((N + 2) ^ c) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ)
def CardStruct2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : ArtinGaloisNs1088 g), 0 ≤ B → MatrixLinearNs1120 N τ τ' φ →
  matrixDef_792 τ' * polynomial_rings_eq_of_matrix_lem_166 φ = Λ * matrixDef_792 τ → CoreArithmeticNs86 B (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
    CoreArithmeticNs86 ((B + N + 2) ^ c) (Sum.elim (fun i => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2) fun i => Λ.det * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' i ^ 2)
def IsSubmoduleLogAbsExistsPred : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : CoreArithmeticNs1920 m ℝ) (U : Set (CoreArithmeticNs1920 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (MatrixLinearNs2372.matrixMatrixDef_80 u)ᵀ * Q = -(Q * MatrixLinearNs2372.matrixMatrixDef_80 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, CombinatoricsGraphNs186 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : PolynomialRingsNs280) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g)
def coreArithmeticDef_2398 (B₀ : MatrixLinearNs718 D.L D.y₀) (p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := CoreArithmeticNs86 B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (deriv_eq_zero_lem D)) ℤ // ∀ j, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (Sᵀ j)) ≤ T} => 𝒥 y * core_arithmetic_ne_zero_lem_632 D B₀ y S ^ p)
  fun S : {S : Matrix (artinGaloisDef_1040 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    mvpolyPolyIdealDef_138 (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B c : ℕ)
def MatrixLinearNs70 : Prop := ∀ γ ∈ Γ, ∀ T y, IsMultiplicativeSpectrumPoint D T y →
  CoreArithmeticNs86 ((B + T + 2) ^ c) (Sum.elim (absMeasurableDef D τ M b 𝒥 (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p • absMeasurableDef D τ M b 𝒥 y))
def PolynomialRingsNs852 (l : CoreArithmeticNs1920 D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ,
  Span D (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (CoreArithmeticStepNs2 D Γ l (p * k)) φ ∧ ∀ T y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y →
    CoreArithmeticNs86 ((B + T + k + 2) ^ c) (Sum.elim (fun i => absMeasurableDef D τ M b 𝒥 y i ^ k) (φ y))
end
def IsMatrixLinearExistsPred276 : Prop := ∀ p b, ConvexMeasureStruct96 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsFrame D.L D.y₀ D.y₀ B₀ → CoreArithmeticNs1748 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → ∀ T' ≥ (B + T + 2) ^ c, coreArithmeticDef_2398 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def IsValExistsPred110 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  CoreArithmeticNs3798 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → IsMvpolyPolyDerivExistsPred12 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, CombinatoricsGraphNs186 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def IsMatrixLinearLtPred50 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ q p b c₁, 0 < b → MatrixLinearNs2340 g M b → IsSubmodulePropPred4 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, SchemesCurvesNs922 D B' (t i) l → PolynomialRingsNs852 D τ M p b 𝒥 Γ (B + B') c₁ l k) → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
def IsMatrixLinearExistsPred270 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∀ D₀ n q p b c₁, IsPolynomialRingsNeZeroPred D₀ → ContainsSpecialLinear D₀ → 0 < b → 0 < p → MatrixLinearNs2340 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι B B → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → d ≤ B →
    CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
section
variable (D : PolynomialRingsNs280) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (η : ℝ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B T k : ℕ)
def ConvexMeasureNs1988 (β : ℝ) (F : CoreArithmeticNs1898 D) : Prop := (∀ l x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D y₀ t η T l x → CoreArithmeticNs86 β fun i => F i (l i) x) ∧
  ∀ i l, SchemesCurvesNs922 D B (t i) l → ∃ (m : ℕ) (φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (CoreArithmeticStepNs2 D Γ l k) φ ∧
    ∀ y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → F i l y ≠ 0 ∧ (CoreArithmeticNs86 β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, CoreArithmeticNs86 β ![F i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y), D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * F i l y]
end
def IsArtinGaloisExistsPred38 : Prop := ∀ η > 0, IsSubmodulePropPred4 fun c D X y₀ t => ∀ Γ Y B k β F, ConvexMeasureCellNs8 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  ConvexMeasureNs1988 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (CoreArithmeticStepNs2 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ ArtinGaloisMemNs D Γ w v ∧ ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → v y ≠ 0 →
      CoreArithmeticNs86 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def IsDetAbsExistsPred2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) l l' r r' τ τ' B B₀ 𝒥 h_step_hyp_55064 γ φ y, D.n ≤ n → IsPolynomialRingsNeZeroPred D →
  |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B : ℕ) → IsFrame D.L D.y₀ D.y₀ B₀ → ConvexMeasureNs1758 (g := g) D l r τ B q → ConvexMeasureNs1758 D l' r' τ' B q → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → coreArithmeticDef_224 l y = y →
  coreArithmeticDef_224 l' (arithmeticAction γ y) = arithmeticAction γ y → IsMultiplicativeSpectrumPoint D B y → MatrixLinearNs1120 B (τ y) (τ' (arithmeticAction γ y)) φ → 𝒥 y ≠ 0 → h_step_hyp_55064 (arithmeticAction γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    coreArithmeticDef_2398 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ coreArithmeticDef_2398 D τ' B₀ p b h_step_hyp_55064 (arithmeticAction γ y) T ((T + 2) ^ c₁)) →
  CoreArithmeticNs86 ((B + 2) ^ c) (Sum.elim (absMeasurableDef D τ' M b h_step_hyp_55064 (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p • absMeasurableDef D τ M b 𝒥 y))
def IsMatrixLinearExistsPred560 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisNs842 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, ConvexMeasureNs1988 D y₀ t τ.2 (D.core_arithmetic_eq_of_matrix_lem_476 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def IsLinIndepExistsPred22 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisNs842 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.ArtinGaloisNs1316 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 M) w' v ∧ ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → v y ≠ 0 → z y ≠ 0 →
      CoreArithmeticNs86 ((X + M + w + B + 2) ^ c) (z y)

end PureShimura.MatrixLinearNs1846
