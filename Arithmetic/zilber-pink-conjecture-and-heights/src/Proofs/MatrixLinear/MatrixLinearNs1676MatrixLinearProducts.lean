import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 ConvexMeasureNs412)

def MatrixLinearProductsNs {D : PolynomialRingsNs280} {m : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ : CoreArithmeticNs1920 m ℚ) (z : CoreArithmeticNs1920 m ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  (artin_galois_iff_lem_86 ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • artin_galois_iff_lem_86 (ρ k) + z))).PosDef
def MatrixStruct18 : Prop := ∀ D m ρ ψ a y z t e, ArtinGaloisNs2300 (D := D) (m := m) ρ ψ a y z t e → MatrixLinearProductsNs ρ ψ z y
def IsCoprimeMemPred4 : Prop := ∀ (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (q : ℕ), IsPolynomialRingsNeZeroPred D → D.MatrixLinearNs62 D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D
def MatrixLinearNs1840 : Prop := ∀ D, IsPolynomialRingsNeZeroPred D → ∃ (J : _) (m : ℕ) (A : CoreArithmeticNs1920 m ℤ) (e f : _), CoreArithmeticNs3620 D J A e f
def IsPolynomialRingsEqPred1274 : Prop := Lie.IsMatrixLinearExistsPred480 → MatrixLinearNs1840
def IsMatrixLinearEqPred1718 : Prop := MatrixLinearNs1840 → IsAbelianHeightsEqPred454 → IsNcardExistsPred28 → IsCoprimeMemPred4 ∧ CoreArithmeticNs3740.IsCoprimeMemPred4

section
variable (D : PolynomialRingsNs280) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (η : ℝ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B T k : ℕ)
abbrev CoreArithmeticNs1898 := Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ
def CoreArithmeticNs186 (P : Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → Prop) : Prop := ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), P i l y
def WittSubspaceNs580 (f : CoreArithmeticNs1898 D) : Prop := CoreArithmeticNs186 D t B (fun i l y => TensorLiouvilleNs16 D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def IsMatrixLinearLePred70 (f : CoreArithmeticNs1898 D) (C : ℝ) : Prop := CoreArithmeticNs186 D t B fun i l y => norm_integral_eq_of_measurable_lem D k (f i l) y ≤ C
def ArtinGaloisMemNs (v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := CoreArithmeticStepNs2 D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def ConvexMeasureNs1988 (β : ℝ) (F : CoreArithmeticNs1898 D) : Prop := (∀ l x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D y₀ t η T l x → CoreArithmeticNs86 β fun i => F i (l i) x) ∧
  ∀ i l, SchemesCurvesNs922 D B (t i) l → ∃ (m : ℕ) (φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (CoreArithmeticStepNs2 D Γ l k) φ ∧
    ∀ y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → F i l y ≠ 0 ∧ (CoreArithmeticNs86 β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, CoreArithmeticNs86 β ![F i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y), D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * F i l y]
end
def IsPolynomialRingsEqPred1054 (P : ℕ → ∀ D : PolynomialRingsNs280, ℕ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Subgroup (matrixLinearDef_768 D.n) → ℕ → (ℕ → CoreArithmeticNs1898 D → Prop) → Prop) : Prop :=
  ∀ η > 0, IsSubmodulePropPred4 fun c D X y₀ t => ∀ Γ Y B, ConvexMeasureCellNs8 D Γ Y → P c D (X + Y) t Γ B (WittSubspaceNs580 D y₀ t η Γ B (B ^ c))
def IsMatrixLinearExistsPred42 : Prop := IsPolynomialRingsEqPred1054 fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → IsMatrixLinearLePred70 D t B k f 1 → ∃ u, CoreArithmeticStepNs2 D Γ 1 k u ∧
  (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k u y ≤ c) ∧ CoreArithmeticNs186 D t B fun i l y => MatrixLinearReductionNs D Z y → norm_integral_eq_of_measurable_lem D k (u - f i l) y ≤ 1 / 2
def IsMatrixLinearEqPred218 : Prop := ArtinGaloisNs3102 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsArtinGaloisExistsPred328 → IsCoprimeMemPred4 → IsBijExistsPred2 → IsMatrixLinearExistsPred504 → IsArtinGaloisEqPred1606 → IsMatrixLinearExistsPred42
def IsExpExistsPred : Prop := IsPolynomialRingsEqPred1054 fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → IsMatrixLinearLePred70 D t B k f 1 →
  CoreArithmeticStepNs2 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k₀ u₀ y ≤ 1) → ∃ v, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) v ∧
    IsMatrixLinearLePred70 D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def IsMatrixLinearEqPred1150 : Prop := IsMatrixLinearExistsPred42 → IsMatrixExistsPred16 → IsExpExistsPred
def IsMatrixLinearExistsPred610 : Prop := IsSubmodulePropPred4 fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.ComplexAnalyticNs154 f → CoreArithmeticNs186 D t B fun _ l x => (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k f y ≤ 1) →
  MatrixLinearReductionNs D Z x → ∃ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D ((X + 2) ^ c) y ∧ norm_integral_eq_of_measurable_lem D k f x ≤ (X + Z + 2) ^ (c * k) * norm_integral_eq_of_measurable_lem D k f y
def IsMatrixLinearEqPred830 : Prop := ArtinGaloisNs3102 → IsArtinGaloisExistsPred328 → WittSubspaceNs386 → IsMatrixLinearExistsPred610
def IsMatrixLinearLePred112 : Prop := IsSubmodulePropPred4 fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 3) k₀ u₀ ∧ (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, ConvexMeasureCellNs8 D Γ Y → SchemesCurvesNs922 D B (t i) l → CoreArithmeticStepNs2 D Γ l k f → (∃ C', ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (norm_integral_eq_of_measurable_lem D k f '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) C → ∃ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f) y)
def IsMatrixLinearEqPred366 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → TensorLiouvilleNs22 → IsMatrixLinearExistsPred208 → IsMatrixExistsPred16 → IsMatrixLinearExistsPred610 → MatrixLinearSpanNs2 → IsDiffOnDiffNormExistsPred10 → IsMatrixLinearLePred112
def ArtinGaloisNs298 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def IsSumExistsPred116 : Prop := IsPolynomialRingsEqPred1054 fun c D X t Γ B T => ∀ k k₀ N (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → CoreArithmeticNs1898 D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (CoreArithmeticStepNs2 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ IsMatrixLinearLePred70 D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ CoreArithmeticNs186 D t B fun i l y => ∑ j, a j * f j i l y = 0
def IsMatrixLinearEqPred434 : Prop := IsCardExistsPred108 → IsExpExistsPred → IsMatrixLinearLePred112 → ArtinGaloisNs298 → IsSumExistsPred116
def IsDiffContNormExistsPred : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def IsMeasurableAbsEqZeroPred : Prop := IsPolynomialRingsEqPred1054 fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, CoreArithmeticStepNs2 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  ArtinGaloisMemNs D Γ w v ∧ CoreArithmeticNs186 D t B fun i l y => v y ≠ 0 → u y = f i l y
def IsMatrixLinearEqPred1696 : Prop := IsCoprimeMemPred4 → TensorLiouvilleNs22 → IsMatrixLinearExistsPred208 → IsTensorLiouvilleExistsPred30 → IsPolynomialRingsEventuallyPred20 → IsCardExistsPred108 → IsExpNormExistsPred6 → IsMatrixLinearLePred112 → IsSumExistsPred116 → ArtinGaloisStruct596 → IsDiffContNormExistsPred → IsMeasurableAbsEqZeroPred
def IsArtinGaloisExistsPred38 : Prop := ∀ η > 0, IsSubmodulePropPred4 fun c D X y₀ t => ∀ Γ Y B k β F, ConvexMeasureCellNs8 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  ConvexMeasureNs1988 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (CoreArithmeticStepNs2 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ ArtinGaloisMemNs D Γ w v ∧ ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → v y ≠ 0 →
      CoreArithmeticNs86 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def IsMatrixLinearEqPred1502 : Prop := IsCoprimeMemPred4 → TensorLiouvilleNs22 → IsMatrixLinearExistsPred208 → IsExpNormExistsPred6 → IsMeasurableAbsEqZeroPred → FinrankSubmoduleAbsStruct2 → IsArtinGaloisExistsPred38
def IsMatrixLinearEqPred636 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → IsArtinGaloisIffPred26 → IsSubmoduleExistsPred60 → IsSubmoduleDetAbsExistsPred → IsMatrixLinearExistsPred414 → MvpolyPolyTotDegStruct32 → IsPolynomialRingsEventuallyPred20 → IsCardExistsPred108 → IsExpNormExistsPred6 → IsArtinGaloisExistsPred38 → MvpolyPolyStruct108 → IsMatrixLinearLtPred50

structure CombinatoricsGraphNs618 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) where
  H : Fin 2 → PolynomialRingsNs280
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → IsPolynomialRingsEqPred490 D.n ℝ
  y : ∀ i, IsPolynomialRingsEqPred490 (H i).n ℝ
  s : ∀ i, Fin 2 → CoreArithmeticNs1920 (H i).n ℚ
  ok : ∀ i, MatrixStruct80 D (t i) (H i) (φ i) (c i) ∧ CutOutInWeight (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', MatrixStruct80 (H i) (s i j) H' φ' c'
def IsMatrixLinearExistsPred402 : Prop := ∀ D₀ y₀ t₀, ArtinGaloisNs842 D₀ y₀ t₀ → ∃ W : CombinatoricsGraphNs618 D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, IsPolynomialRingsNeZeroPred D → D.n ≤ n →
  IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℚ)
    (r : Fin 2 → CoreArithmeticNs1920 D.n ℚ → Fin D.n → AbelianHeightsNs14 g ℚ) (τ : Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g),
    (∀ l T x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D (coreArithmeticDef_224 ι y₀) t η T l x →
      ∃ φ, MatrixLinearNs1120 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, SchemesCurvesNs922 D B (t i) l → MatrixLinearNs974 D B (α i l) ∧
      l * α i l = α i l * t i ∧ ConvexMeasureNs1758 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ T y, coreArithmeticDef_224 l y = y → MatrixLinearReductionNs D T y →
        ∃ φ, MatrixLinearNs1120 ((X + B + T + 2) ^ c) (τ i l y) (τ i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        MatrixStruct80 D l H φ (coreArithmeticDef_224 (α i l * ι) (W.c i)) → IsMatrixMatrixExistsPred24 1 φ → φ * ι' = α i l * ι * W.φ i → IsMatrixPrimeNormExistsPred4 (W.H i) H ι' B' B' → WittSubspaceNs304 H ι' (W.s i) s →
        SchemesCurvesNs922 H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          CoreArithmeticNs82 D l (τ i l) D.core_arithmetic_eq_of_matrix_lem_476 ((fun x => coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α i l * ι) (W.c i)) '' SchemesCurvesNs450 H (artin_galois_iff_lem_86 l')) d
def IsDetAbsExistsPred2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) l l' r r' τ τ' B B₀ 𝒥 h_step_hyp_55064 γ φ y, D.n ≤ n → IsPolynomialRingsNeZeroPred D →
  |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B : ℕ) → IsFrame D.L D.y₀ D.y₀ B₀ → ConvexMeasureNs1758 (g := g) D l r τ B q → ConvexMeasureNs1758 D l' r' τ' B q → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → coreArithmeticDef_224 l y = y →
  coreArithmeticDef_224 l' (arithmeticAction γ y) = arithmeticAction γ y → IsMultiplicativeSpectrumPoint D B y → MatrixLinearNs1120 B (τ y) (τ' (arithmeticAction γ y)) φ → 𝒥 y ≠ 0 → h_step_hyp_55064 (arithmeticAction γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    coreArithmeticDef_2398 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ coreArithmeticDef_2398 D τ' B₀ p b h_step_hyp_55064 (arithmeticAction γ y) T ((T + 2) ^ c₁)) →
  CoreArithmeticNs86 ((B + 2) ^ c) (Sum.elim (absMeasurableDef D τ' M b h_step_hyp_55064 (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p • absMeasurableDef D τ M b 𝒥 y))
def IsMatrixLinearEqPred1038 : Prop := IsConvexMeasureExistsPred44 → IsSubmoduleDetAbsExistsPred → IsSubmoduleExistsPred60 → CardStruct2 → IsDetAbsExistsPred2
def IsMatrixLinearSubsetPred : Prop := ∀ q' : ℚ, ConvexMeasureStruct96 fun c q D g l r τ B => ∀ l' (H : PolynomialRingsNs280) φ z, SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → D.MatrixLinearNs62 D l' → l' * l' = 1 →
  IsMatrixMatrixExistsPred24 B l' → MatrixStruct80 D l' H φ z → IsMatrixMatrixExistsPred24 1 φ → φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q' • matrix_linear_mem_lem_2370 H.L ℚ →
    ConvexMeasureNs1758 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (coreArithmeticDef_224 φ x + z)) ((B + 2) ^ c) (q * q')
def IsDetNormExistsPred2 : Prop := ∀ n g, ∃ N > 0, ∀ (D : PolynomialRingsNs280) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D l r τ B q → D.ComplexAnalyticNs154 𝒥 →
  (∃ H φ z, MatrixStruct80 D l H φ z) → 0 < C → (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = C * ((τ y).map im).det ^ b) → CoreArithmeticNs1748 D l τ (N * p) (N * b) (𝒥 ^ N)
def IsMatrixLinearExistsPred356 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, IsPolynomialRingsNeZeroPred D₀ → D₀.MatrixLinearNs62 D₀ t₀ → t₀ * t₀ = 1 → MatrixStruct80 D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι (fun _ => t₀) (fun _ => t) → MatrixLinearNs974 D B α → l * α = α * t → ∃ H φ ι',
    MatrixStruct80 D l H φ (coreArithmeticDef_224 (α * ι) c₀) ∧ IsMatrixMatrixExistsPred24 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ IsMatrixPrimeNormExistsPred4 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q' • matrix_linear_mem_lem_2370 H.L ℚ ∧ D.MatrixLinearNs62 D l ∧ l * l = 1 ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, ConvexMeasureCellNs8 D Γ Y → ∃ Γ', ConvexMeasureCellNs8 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → ∃ γ', matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧
      arithmeticAction γ (coreArithmeticDef_224 (α * ι) c₀) = coreArithmeticDef_224 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧ matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) ∧
    ∀ y ∈ H.X, ∀ T, (IsMultiplicativeSpectrumPoint H T y → IsMultiplicativeSpectrumPoint D ((X + B + T + 2) ^ c) (coreArithmeticDef_224 φ y + coreArithmeticDef_224 (α * ι) c₀)) ∧
      (IsMultiplicativeSpectrumPoint D T (coreArithmeticDef_224 φ y + coreArithmeticDef_224 (α * ι) c₀) → IsMultiplicativeSpectrumPoint H ((X + B + T + 2) ^ c) y)
def IsNormIffPred2 : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : PolynomialRingsNs280) l φ z, D.n ≤ n → IsPolynomialRingsNeZeroPred D → D.MatrixLinearNs62 D l → l * l = 1 →
  MatrixStruct80 D l H φ z → φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q' • matrix_linear_mem_lem_2370 H.L ℚ → (∀ f', H.ComplexAnalyticNs154 f' ↔ ∃ f, D.ComplexAnalyticNs154 f ∧ ∀ y ∈ H.X, f' y = f (coreArithmeticDef_224 φ y + z)) ∧
    ∃ j ∈ H.IsNormAbsExistsPred8, (fun y => (j y)⁻¹) ∈ H.IsNormAbsExistsPred8 ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * matrixMatrixDef_4 H y ^ q = matrixMatrixDef_4 D (coreArithmeticDef_224 φ y + z) ^ p ∧
      ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ γ', matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ →
        j (arithmeticAction γ' y) * D.detDef_26 (IsAbsPropPred2 D γ) (coreArithmeticDef_224 φ y + z) ^ p = H.detDef_26 (IsAbsPropPred2 H γ') y ^ q * j y
def IsMatrixLinearEqPred1340 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → CardStruct10 → IsSubmoduleExistsPred28 → TensorLiouvilleNs22 → IsMatrixLinearExistsPred208 → IsCoprimeMemPred4 → IsMatrixLinearExistsPred356 ∧ IsNormIffPred2
def IsMatrixLinearExistsPred560 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisNs842 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, ConvexMeasureNs1988 D y₀ t τ.2 (D.core_arithmetic_eq_of_matrix_lem_476 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def IsMatrixLinearEqPred1860 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → IsArtinGaloisIffPred26 → IsCoprimeMemPred4 → IsMatrixLinearExistsPred402 → IsAnalyticEqPred → IsDetNormExistsPred2 → IsMatrixLinearExistsPred276 → IsSubmoduleExistsPred60 → IsSubmoduleDetAbsExistsPred → IsDetAbsExistsPred2 → IsMatrixLinearExistsPred356 → IsNormIffPred2 → IsMatrixLinearSubsetPred → IsMatrixLinearExistsPred516 → IsMatrixLinearLtPred50 → IsMatrixLinearExistsPred560
def IsLinIndepExistsPred22 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisNs842 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.ArtinGaloisNs1316 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 M) w' v ∧ ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → v y ≠ 0 → z y ≠ 0 →
      CoreArithmeticNs86 ((X + M + w + B + 2) ^ c) (z y)
def IsMatrixLinearEqPred1064 : Prop := IsMatrixLinearExistsPred560 → IsArtinGaloisExistsPred38 → IsLinIndepExistsPred22
def IdealSubmodulePrimeStruct2 : Prop := IsSubmodulePropPred4 fun c D X y₀ _ => ∀ Γ Y k v, ConvexMeasureCellNs8 D Γ Y → ArtinGaloisMemNs D Γ k v → ∃ α, MatrixLinearNs974 D ((X + Y + k + 2) ^ c) α ∧ v (coreArithmeticDef_224 α y₀) ≠ 0
def IsAbsExistsPred218 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : PolynomialRingsNs280) p (N : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D' D p N N → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.ComplexAnalyticNs154 j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.ArtinGaloisNs1316 M w f →
    D'.ArtinGaloisNs1316 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (coreArithmeticDef_224 p y)) ∧ ∀ M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ M' k f, CoreArithmeticNs40 D M w z Δ →
      0 < M' → D'.ArtinGaloisNs1316 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 p y)
def IsMatrixLinearEqPred862 : Prop := ∀ S, CoreArithmeticNs3740.ArtinGaloisStruct224 → IsExpNormExistsPred6 → IsLinIndepExistsPred22 → IsMatrixLinearEqZeroPred24 S → MvpolyPolyAnalyticStruct4 S → CoreArithmeticNs3740.MatrixLinearStruct282 → IsPolynomialRingsExistsPred70 → IsPolynomialRingsExistsPred436 → IsDetLogAbsExistsPred → CoreArithmeticNs1856 → CoreArithmeticNs3740.IsIdealPrimeExistsPred32 → IdealSubmodulePrimeStruct2 → IsAbsExistsPred218 → CoreArithmeticNs3740.IsLogCardExistsPred10 S

end PureShimura.MatrixLinearNs1676
