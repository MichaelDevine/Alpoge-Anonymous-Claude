import Proofs.MatrixLinear.MatrixLinearNs1676CombinatoricsGraph26

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open scoped Classical

def MeasurableSubmoduleStruct : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def IsLogExpExistsPred4 : Prop := IsSubmodulePropPred4 fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 3) k₀ u₀ ∧ (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, ConvexMeasureCellNs8 D Γ Y → SchemesCurvesNs922 D B (t i) l → CoreArithmeticStepNs2 D Γ l k f → (∃ C', ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (norm_integral_eq_of_measurable_lem D k f '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) C → ∃ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f) y)
def IsMvpolyPolyFinrankExistsPred116 : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def IsSubmoduleMatrixSumExistsPred : Prop := ∀ D₀ D ι N X, IsPolynomialRingsNeZeroPred D₀ → IsPolynomialRingsNeZeroPred D → IsMatrixPrimeNormExistsPred4 D₀ D ι N X → (∀ h_step_hyp_41136 ∈ IsMvpolyPolyExistsPred54 D₀, ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ι * h_step_hyp_41136 = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → CoreArithmeticNs1920 D.n ℝ) (P : Fin d → CoreArithmeticNs1920 D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * submoduleMatrixMatrixDef_2 ι = P v ∧ ε v * submoduleMatrixMatrixDef_2 ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * submoduleMatrixMatrixDef_2 ι)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 ι = (P v)ᵀ * matrix_linear_mem_lem_2370 D₀.L ℝ
def IsMatrixLinearExistsPred526 : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ), IsPolynomialRingsNeZeroPred D₀ → IsPolynomialRingsNeZeroPred D → IsMatrixPrimeNormExistsPred4 D₀ D ι N X →
  (∀ i, ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * t₀ i = t₀ i * ω) → ∃ t, WittSubspaceNs304 D ι t₀ t
def IsSubmoduleExistsPred8 : Prop := IsSubmodulePropPred4 fun c D X y t => ContainsSpecialLinear D ∧ MatrixLinearReductionNs D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0) ∧
  ∀ i, D.MatrixLinearNs62 D (t i) ∧ t i * t i = 1 ∧ coreArithmeticDef_224 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, SchemesCurvesNs922 D B (t i) l → D.MatrixLinearNs62 D l ∧ l * l = 1 ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) l
def IsMatrixLinearEqPred678 : Prop := ComplexAnalyticNs36 fun c D X => ∀ B α y T, D.MatrixLinearNs62 D α → IsMatrixMatrixExistsPred24 B α → CoreArithmeticNs1730 D (artin_galois_iff_lem_86 α) ∧ D.MatrixLinearNs62 D α⁻¹ ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) α⁻¹ ∧
  (MatrixLinearReductionNs D T y → MatrixLinearReductionNs D ((X + B + T + 2) ^ c) (coreArithmeticDef_224 α y)) ∧ (IsMultiplicativeSpectrumPoint D T y → IsMultiplicativeSpectrumPoint D ((X + B + T + 2) ^ c) (coreArithmeticDef_224 α y)) ∧
    (B = 1 → IsMatrixMatrixExistsPred24 1 α⁻¹ → (MatrixLinearReductionNs D T y → MatrixLinearReductionNs D T (coreArithmeticDef_224 α y)) ∧ (IsMultiplicativeSpectrumPoint D T y → IsMultiplicativeSpectrumPoint D T (coreArithmeticDef_224 α y)))
def IsNormExistsPred60 : Prop := ∀ (D : PolynomialRingsNs280) Γ Y w (κ : Type) [Fintype κ] (z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ), IsPolynomialRingsNeZeroPred D → ConvexMeasureCellNs8 D Γ Y → 0 < w →
  (∀ i, CoreArithmeticStepNs2 D Γ 1 w (z · i)) → (∀ k f, D.ArtinGaloisNs1316 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (deriv_eq_zero_lem D + 1) → κ, CoreArithmeticNs146 D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, ConvexMeasureCellNs8 D Γ' Y' → CoreArithmeticStepNs2 D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def IsMatrixNormExistsPred : Prop := ∀ (D : PolynomialRingsNs280) M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.ArtinGaloisNs1316 M w (z · i)) →
  (∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (deriv_eq_zero_lem D + 1)) (Fin r) ℂ,
    CoreArithmeticNs146 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end PureShimura.MatrixLinearNs1676
