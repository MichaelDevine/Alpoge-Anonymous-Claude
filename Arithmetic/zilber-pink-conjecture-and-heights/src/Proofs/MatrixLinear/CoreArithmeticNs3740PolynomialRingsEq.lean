import Proofs.ArtinGalois.WInt
import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.ArtinGalois.EPolynomialRingsMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex MvPolynomial
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2)

def polynomial_rings_eq_of_matrix_lem_166 {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def matrixMatrixDef_106 {n : ℕ} (γ : matrixLinearDef_768 n) : CoreArithmeticNs1920 n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : PolynomialRingsNs280)
def euclid_norm_eq_lem_8 (y v : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := v ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ v
def ContainsSpecialLinear : Prop := ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ∀ q : ℚ, ω ≠ q • 1
def ArtinGaloisNs1596 : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.MatrixLinearNs946 D.L J E A ⊤),
  Lie.CombinatoricsGraphNs366 E ∧ P.Full ∧ Aᵀ = A ∧ 2 ≤ r
structure CutOutInWeight (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : Prop where
  matrix_linear_eq_lem_14106 : IsPolynomialRingsNeZeroPred D ∧ ContainsSpecialLinear D ∧ ArtinGaloisNs1596 D ∧ y ∈ D.X
  inv : ∀ i, D.MatrixLinearNs62 D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t i = t i * ω) ∧ coreArithmeticDef_224 (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure MatrixStruct80 (t : CoreArithmeticNs1920 D.n ℚ) (H : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  hom : IsPolynomialRingsNeZeroPred H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ matrix_linear_prop_of_prime_lem_26 (φ *ᵥ x) = 0
  IsAbsExistsPred156 : (fun x => coreArithmeticDef_224 φ x + c) '' H.X = SchemesCurvesNs450 D (artin_galois_iff_lem_86 t)
  cen : (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∃ ω' ∈ IsMvpolyPolyExistsPred54 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ IsMvpolyPolyExistsPred54 H, ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ω * φ = φ * ω'
  matrix_linear_mem_lem_2370 : ∃ q : ℚ, 0 < q ∧ φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ)
def matrix_linear_eq_lem_5424 (x : IsPolynomialRingsEqPred490 D.n ℂ) : CoreArithmeticNs1920 m ℂ := ∑ i, x i • polynomial_rings_eq_of_matrix_lem_166 (ρ i)
def ConvexMeasureCellNs6 (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (CoreArithmeticNs1920 m ℂ) :=
  {c | c * polynomial_rings_eq_of_matrix_lem_166 a = polynomial_rings_eq_of_matrix_lem_166 a * c ∧ ∀ x, c * matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) = matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) * c}
structure CoreArithmeticNs466 (y : IsPolynomialRingsEqPred490 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : CoreArithmeticNs1920 m ℚ) : Prop where
  ideal_mem_of_mvpoly_poly_lem_26 : e * e = e ∧ eᵀ * ψ = ψ * e ∧ polynomial_rings_eq_of_matrix_lem_166 e ∈ ConvexMeasureCellNs6 ρ a φ ∧ ∀ x, matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) * polynomial_rings_eq_of_matrix_lem_166 e = 0 → x = 0
  iso : ∀ c ∈ ConvexMeasureCellNs6 ρ a φ, polynomial_rings_eq_of_matrix_lem_166 e * c * polynomial_rings_eq_of_matrix_lem_166 e * matrix_linear_eq_lem_5424 ρ (mvpoly_poly_eq_lem_10 y) = matrix_linear_eq_lem_5424 ρ (mvpoly_poly_eq_lem_10 y) * (polynomial_rings_eq_of_matrix_lem_166 e * c * polynomial_rings_eq_of_matrix_lem_166 e)
  ext : ∃ Ψ : CoreArithmeticNs1920 m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : CoreArithmeticNs1920 m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * g = polynomial_rings_eq_of_matrix_lem_166 ψ → g * (1 - polynomial_rings_eq_of_matrix_lem_166 e) = 1 - polynomial_rings_eq_of_matrix_lem_166 e → (∀ c ∈ ConvexMeasureCellNs6 ρ a φ, polynomial_rings_eq_of_matrix_lem_166 e * c * polynomial_rings_eq_of_matrix_lem_166 e * g = g * (polynomial_rings_eq_of_matrix_lem_166 e * c * polynomial_rings_eq_of_matrix_lem_166 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * polynomial_rings_eq_of_matrix_lem_166 e = g * polynomial_rings_eq_of_matrix_lem_166 e ∧
      Gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * G = polynomial_rings_eq_of_matrix_lem_166 ψ ∧ (∀ c ∈ ConvexMeasureCellNs6 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * matrix_linear_eq_lem_5424 ρ x = matrix_linear_eq_lem_5424 ρ x' * G) ∧
      ∀ x, ∃ x', G * matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) = matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x') * G
structure ArtinGaloisNs2300 (y : IsPolynomialRingsEqPred490 D.n ℝ) (z : CoreArithmeticNs1920 m ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) : Prop where
  cut : CutOutInWeight D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  convex_measure_eq_lem_564 : ∀ c : CoreArithmeticNs1920 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  cen : ∀ i (c : CoreArithmeticNs1920 m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (A : Fin 2 → CoreArithmeticNs1920 m ℝ),
    (∀ i, h i ∈ CoreArithmeticNs4008 D ∧ h i * artin_galois_iff_lem_86 (t i) = artin_galois_iff_lem_86 (t i) * h i ∧ IsUnit (A i) ∧ A i * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A i ∧
      ∀ j, A i * artin_galois_iff_lem_86 (ρ j) = (∑ l, h i l j • artin_galois_iff_lem_86 (ρ l)) * A i) →
    (artin_galois_iff_lem_86 (e 0) * p).rank ≤ (artin_galois_iff_lem_86 (e 1) * (A 1)⁻¹ * A 0 * artin_galois_iff_lem_86 (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', MatrixStruct80 D (t i) H φ c ∧ CutOutInWeight H y' t' ∧ ∀ j, ∃ H' φ' c' e', MatrixStruct80 H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ ConvexMeasureCellNs6 ρ a φ, b * polynomial_rings_eq_of_matrix_lem_166 e' = polynomial_rings_eq_of_matrix_lem_166 e' * b) ∧ CoreArithmeticNs466 ρ ψ a (coreArithmeticDef_224 φ y' + c) (φ * φ') e'
end
def ArtinGaloisNs842 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ m ρ ψ a z e, ArtinGaloisNs2300 (m := m) ρ ψ a y z t e
def ArtinGaloisNs72 (D : PolynomialRingsNs280) : Prop := ∃ y t, ArtinGaloisNs842 D y t
def IsMatrixLinearExistsPred224 : Prop := ∀ D, IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear D → ArtinGaloisNs1596 D → ArtinGaloisNs72 D

section
variable (D : PolynomialRingsNs280)
def ConvexMeasureCellNs8 (Γ : Subgroup (matrixLinearDef_768 D.n)) (Y : ℕ) : Prop := Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ 0 < Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ∧ Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ≤ Y
def TensorLiouvilleNs16 (l : CoreArithmeticNs1920 D.n ℚ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := D.ComplexAnalyticNs154 f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def CoreArithmeticStepNs2 (Γ : Subgroup (matrixLinearDef_768 D.n)) (l : CoreArithmeticNs1920 D.n ℚ) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := TensorLiouvilleNs16 D l f ∧
  ∀ γ ∈ Γ, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y
def MatrixLinearNs974 (B : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := D.MatrixLinearNs62 D α ∧ artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D ∧ IsMatrixMatrixExistsPred24 B α
def SchemesCurvesNs922 (B : ℕ) (t l : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ α, MatrixLinearNs974 D B α ∧ l * α = α * t
def IsMatrixLinearExistsPred494 (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := IsMultiplicativeSpectrumPoint D B x ∧
  (∀ i, coreArithmeticDef_224 (l i) x = x) ∧ ∃ h ∈ CoreArithmeticNs4008 D, ∀ i v, euclid_norm_eq_lem_8 D (h *ᵥ y) ((artin_galois_iff_lem_86 (l i) * h - h * artin_galois_iff_lem_86 (t i)) *ᵥ v) ≤ η * euclid_norm_eq_lem_8 D y v
def Span {r : ℕ} (A : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (P : (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) → Prop) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def IsPolynomialRingsEqPred1150 (R : ∀ D : PolynomialRingsNs280, IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : PolynomialRingsNs280, ℕ → IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → P c τ D X (coreArithmeticDef_224 ι y₀) t
abbrev IsSubmodulePropPred4 (P : ℕ → ∀ D : PolynomialRingsNs280, ℕ → IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Prop) : Prop :=
  IsPolynomialRingsEqPred1150 CutOutInWeight (fun _ : Unit => True) fun c _ => P c
def ComplexAnalyticNs36 (P : ℕ → PolynomialRingsNs280 → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) (X : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X → P c D X

def IsCoprimeMemPred4 : Prop := ∀ (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (q : ℕ), IsPolynomialRingsNeZeroPred D → ArtinGaloisNs1596 D ∨ (∃ D₀ ι X, IsPolynomialRingsNeZeroPred D₀ ∧ ArtinGaloisNs1596 D₀ ∧ IsMatrixPrimeNormExistsPred4 D₀ D ι X X) →
  D.MatrixLinearNs62 D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D
def IsFinrankSubmoduleMatrixEqZeroPred : Prop := IsSubmodulePropPred4 fun c D X y₀ _ => ∀ Z y, MatrixLinearReductionNs D Z y → ∃ α, MatrixLinearNs974 D ((X + Z + 2) ^ c) α ∧ ConvexMeasureGenNs D 1 (coreArithmeticDef_224 α y₀) y
def IsBijExistsPred2 : Prop := IsSubmodulePropPred4 fun c D X y₀ _ => ∀ Z, ∀ h ∈ CoreArithmeticNs4008 D, MatrixLinearReductionNs D Z (h *ᵥ y₀) → ∃ α, MatrixLinearNs974 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * euclid_norm_eq_lem_8 D (h *ᵥ y₀) ((artin_galois_iff_lem_86 α - h) *ᵥ v) ≤ euclid_norm_eq_lem_8 D y₀ v
def IsMatrixLinearExistsPred504 : Prop := ComplexAnalyticNs36 fun c D X => ∀ (B : ℕ) (l : Fin 2 → CoreArithmeticNs1920 D.n ℚ) x, 0 < B → (∀ i, D.MatrixLinearNs62 D (l i) ∧ IsMatrixMatrixExistsPred24 B (l i) ∧
  coreArithmeticDef_224 (l i) x = x) → MatrixLinearReductionNs D B x → ∃ x', IsMultiplicativeSpectrumPoint D ((X + B + 2) ^ c) x' ∧ ConvexMeasureGenNs D (1 / B) x' x ∧ ∀ i, coreArithmeticDef_224 (l i) x' = x'
def TensorLiouvilleNs22 : Prop := ComplexAnalyticNs36 fun c D X => ∀ Γ Y B, ConvexMeasureCellNs8 D Γ Y → ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 B l → coreArithmeticDef_224 l x = x → MatrixLinearReductionNs D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * l ∧ coreArithmeticDef_224 p.1 p.2 = p.2 ∧
    ConvexMeasureGenNs D (1 / B) p.2 (arithmeticAction γ x)
def convexMeasureDef_686 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, ComplexAnalyticNs36 fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, MatrixLinearReductionNs D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → IsPolynomialRingsEqPred490 D.n ℝ) (h : IsPolynomialRingsEqPred490 D.n ℝ),
    Lie.ArtinGaloisNs1316 D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artin_galois_iff_lem_86 t) → IsMatrixMatrixExistsPred24 T t → coreArithmeticDef_224 t y = y → coreArithmeticDef_224 t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (IsPolynomialRingsEqPred490 D.n ℤ),
      (∀ v ∈ S, euclid_norm_eq_lem_8 D y₁ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v)) '' S)
def IsMatrixExistsPred16 : Prop := ComplexAnalyticNs36 fun c D X => ∀ Γ Y l (B k κ : ℕ) f, ConvexMeasureCellNs8 D Γ Y → D.MatrixLinearNs62 D l → l * l = 1 → IsMatrixMatrixExistsPred24 B l → 0 < k → CoreArithmeticStepNs2 D Γ l k f →
  (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k f y ≤ 1) → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ¬ MatrixLinearReductionNs D ((X + Y + B + k + κ + 2) ^ c) y → norm_integral_eq_of_measurable_lem D k f y ≤ Real.exp (-κ)
def MatrixLinearSpanNs2 : Prop := ComplexAnalyticNs36 fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] ℂ), MatrixLinearReductionNs D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ v‖) → ∃ f, D.ArtinGaloisNs1316 3 k f ∧ (∀ x ∈ D.X, norm_integral_eq_of_measurable_lem D k f x ≤ c) ∧
    ∀ x, ConvexMeasureGenNs D (1 / k) x y → ‖f x * D.detDef_26 (CombinatoricsGraphNs1064.tensorKronecker D y) x ^ k / √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def IsTensorLiouvilleExistsPred30 : Prop := ComplexAnalyticNs36 fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ,
  (∀ i, D.ArtinGaloisNs1316 M w (z · i)) ∧ ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def IsMvpolyPolyAbsExistsPred4 : Prop := ComplexAnalyticNs36 fun c D _ => ∀ M w (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.ArtinGaloisNs1316 M w (s · i)) →
  (∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.ComplexAnalyticNs154 g → ∃ f, D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs314 D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → matrix_eq_lem_36 D v f y = matrix_eq_lem_36 D v g y) ∧
    ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x = arithmeticAction γ y
def IsMatrixLinearExistsPred346 : Prop := ∀ D Γ Y k k' f g φ, IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear D → ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (k + k') f → CoreArithmeticStepNs2 D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.ComplexAnalyticNs154 φ → (∀ y ∈ D.X, f y = φ y * g y) → CoreArithmeticStepNs2 D Γ 1 k φ
def IsCardExistsPred108 : Prop := ∀ D₀, IsPolynomialRingsNeZeroPred D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
  ConvexMeasureCellNs8 D Γ Y → (∀ i, CoreArithmeticStepNs2 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ deriv_eq_zero_lem D
def ArtinGaloisStruct224 : Prop := ∀ w₀, 0 < w₀ → IsSubmodulePropPred4 fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.ArtinGaloisNs1316 M w) z → CoreArithmeticNs40 D M w z ((X + M + 2) ^ c)
def IsDiffOnDiffNormExistsPred10 : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def ArtinGaloisStruct596 : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.ConvexMeasureNs1494 j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def IsExpNormExistsPred6 : Prop := IsSubmodulePropPred4 fun c D X _ t => ∀ Γ Y k B f, ConvexMeasureCellNs8 D Γ Y → (X + Y + k + 2) ^ c ≤ B → CoreArithmeticStepNs2 D Γ 1 k f →
  (∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def IsMatrixLinearEqZeroPred4 : Prop := ComplexAnalyticNs36 fun c D X => ∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 k f → (∀ y, IsMultiplicativeSpectrumPoint D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def IsMeasurableAbsEqZeroPred : Prop := ∀ η > 0, IsSubmodulePropPred4 fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), ConvexMeasureCellNs8 D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, SchemesCurvesNs922 D B (t i) l → TensorLiouvilleNs16 D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
    f i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, CoreArithmeticStepNs2 D Γ 1 k u ∧ ∀ i l, SchemesCurvesNs922 D B (t i) l → Set.EqOn u (f i l) (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l))
def IsDetExistsPred2 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → CoreArithmeticNs86 B (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
  CoreArithmeticNs86 ((B + N + 2) ^ c) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    CoreArithmeticNs86 ((B + N + 2) ^ c) (Sum.elim (fun i => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.artinGaloisDef_1512 α τ) i ^ 2)
      fun i => ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det * MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2)
def IsSubmoduleExistsPred60 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ (N : ℕ) (U : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ MatrixLinearNs2372.artinGaloisDef_132 τ * A.map Int.cast = A.map Int.cast * MatrixLinearNs2372.artinGaloisDef_132 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  MatrixLinearNs2372.artinGaloisDef_132 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → CoreArithmeticNs86 ((N + 2) ^ c) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ)
def IsPolyCoeffNatDegExistsPred10 : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : CoreArithmeticNs1920 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : CoreArithmeticNs1920 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def IsMatrixLinearExistsPred36 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, IsPolynomialRingsNeZeroPred D₀ → ArtinGaloisNs1596 D₀ → D₀.MatrixLinearNs62 D₀ t₀ → t₀ * t₀ = 1 →
  MatrixStruct80 D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, IsPolynomialRingsNeZeroPred D →
  D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι (fun _ => t₀) (fun _ => t) → ConvexMeasureCellNs8 D Γ Y → MatrixLinearNs974 D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : IsPolynomialRingsEqPred490 H.n ℝ → ℂ,
    MatrixStruct80 D l H φ (coreArithmeticDef_224 (α * ι) c₀) ∧ IsMatrixMatrixExistsPred24 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ IsMatrixPrimeNormExistsPred4 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    ConvexMeasureCellNs8 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧ matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (IsMultiplicativeSpectrumPoint H B' y → IsMultiplicativeSpectrumPoint D ((X + B + B' + 2) ^ c) (coreArithmeticDef_224 φ y + coreArithmeticDef_224 (α * ι) c₀)) ∧
      (IsMultiplicativeSpectrumPoint D B' (coreArithmeticDef_224 φ y + coreArithmeticDef_224 (α * ι) c₀) → IsMultiplicativeSpectrumPoint H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', CoreArithmeticStepNs2 H Γ' 1 (q * k) f' ↔
        H.ComplexAnalyticNs154 f' ∧ ∃ f, CoreArithmeticStepNs2 D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (coreArithmeticDef_224 φ y + coreArithmeticDef_224 (α * ι) c₀)
def IsMatrixLinearExistsPred560 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisNs842 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
  (∀ B l x, (∀ i, SchemesCurvesNs922 D B (t i) (l i)) → IsMatrixLinearExistsPred494 D y₀ t τ.2 B l x → CoreArithmeticNs86 ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, SchemesCurvesNs922 D B (t i) l → (∀ y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs86 ((X + B + 2) ^ c)
      ![fr i (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) (arithmeticAction γ y), D.detDef_26 (IsAbsPropPred2 D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ,
      Span D (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B' y →
        CoreArithmeticNs86 ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def IsLinIndepExistsPred22 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisNs842 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.ArtinGaloisNs1316 M w) z ∧
    ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → z y ≠ 0 → CoreArithmeticNs86 ((X + M + w + B + 2) ^ c) (z y)
def IsMatrixLinearEqZeroPred24 (S : WittSubspaceNs1120) : Prop := ∀ (D : PolynomialRingsNs280) M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ A B, ContainsSpecialLinear D → CoreArithmeticNs40 D M w z Δ →
  Span D D.X (D.ArtinGaloisNs1316 M w) z → CoreArithmeticNs1166 D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ CoreArithmeticNs86 B (z y)) → PolynomialRingsNs988 D M w ((S.C D).θ M) z
def MatrixLinearStruct282 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → CombinatoricsGraphNs12 X B k a b → ((∀ i, CombinatoricsGraphNs12 X B' k' (b · i) c) → CombinatoricsGraphNs12 X (B + k * B') (k * k') a c) ∧
    CombinatoricsGraphNs12 X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ CombinatoricsGraphNs12 X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, CombinatoricsGraphNs186 B' d → CombinatoricsGraphNs12 X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, CombinatoricsGraphNs12 X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def ArtinGaloisNs2080 : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def IsIdealPrimeExistsPred32 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : PolynomialRingsNs280) (X : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : PolynomialRingsNs280, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.MatrixLinearNs62 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, IsPolynomialRingsNeZeroPred p.1 ∧ p.1.n = D.n ∧ IsMatrixPrimeNormExistsPred4 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, WittSubspaceNs304 p.1 p.2 t' t → SchemesCurvesNs922 D' B (t' 0) l' →
      coreArithmeticDef_224 l' y = y → IsMultiplicativeSpectrumPoint D' B y → ∃ l, SchemesCurvesNs922 p.1 ((X + B + 2) ^ c) (t 0) l ∧ coreArithmeticDef_224 l (coreArithmeticDef_224 p.2 y) = coreArithmeticDef_224 p.2 y ∧
        IsMultiplicativeSpectrumPoint p.1 ((X + B + 2) ^ c) (coreArithmeticDef_224 p.2 y)) ∧ ∃ j, D'.ComplexAnalyticNs154 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, CoreArithmeticNs40 p.1 M w z Δ →
        (∀ i, D'.ArtinGaloisNs1316 M (e * w) fun y => j y ^ w * z (coreArithmeticDef_224 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.ArtinGaloisNs1316 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 p.2 y)
def IsLogCardExistsPred10 (S : WittSubspaceNs1120) : Prop := ∀ D₀, ArtinGaloisNs72 D₀ → ∀ n, ∃ (c : ℕ) (r : PolynomialRingsNs280 → ℕ → ℕ)
  (z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, CoreArithmeticNs40 D M w (z D M) ((X + 2) ^ c) ∧ PolynomialRingsNs988 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (coreArithmeticDef_224 α y)) (z D' M')
def IsMatrixLinearEqPred1718 : Prop := MatrixLinearNs1452.IsDetExistsPred16 → MatrixLinearNs1452.MvpolyPolyStruct108 → MatrixLinearNs1452.IsFinrankExistsPred134 → MatrixLinearNs1452.IsArtinGaloisExistsPred448 → MatrixLinearNs1452.IsMatrixLinearExistsPred482 → MatrixLinearNs1452.IsMatrixLinearExistsPred628 → IsCoprimeMemPred4
def IsMatrixLinearEqPred1138 : Prop := E.PolynomialRingsMapsNs → MatrixLinearNs1452.IsDetExistsPred16 → MatrixLinearNs1452.MvpolyPolyStruct108 → MatrixLinearNs1452.CurveReduction → MatrixLinearNs1452.matrix_linear_exists_lem_1118 → MatrixLinearNs1452.IsPrimeCoprimeNormExistsPred → IsCoprimeMemPred4 → TensorLiouvilleNs22 → IsFinrankSubmoduleMatrixEqZeroPred
def IsArtinGaloisEqPred338 : Prop := E.PolynomialRingsMapsNs → MatrixLinearNs1452.IsDetExistsPred16 → MatrixLinearNs1452.IsPrimeCoprimeNormExistsPred → IsCoprimeMemPred4 → IsFinrankSubmoduleMatrixEqZeroPred → IsBijExistsPred2
def IsMatrixLinearEqPred1330 : Prop := convexMeasureDef_686 → IsMatrixExistsPred16
def IsMatrixLinearEqPred754 : Prop := convexMeasureDef_686 → TensorLiouvilleNs22 → IsTensorLiouvilleExistsPred30
def IsMatrixLinearEqPred1044 : Prop := MatrixLinearNs1452.IsAbsLePred72 → IsMatrixLinearExistsPred346
def IsPolynomialRingsEqPred1700 : Prop := convexMeasureDef_686 → IsTensorLiouvilleExistsPred30 → IsMvpolyPolyAbsExistsPred4 → IsMatrixExistsPred16 → WittSubspaceNs386 → MatrixLinearSpanNs2 → TensorLiouvilleNs22 → E.CardStruct → IsCardExistsPred108
def IsMatrixLinearEqPred974 : Prop := convexMeasureDef_686 → IsTensorLiouvilleExistsPred30 → IsMvpolyPolyAbsExistsPred4 → IsMatrixLinearExistsPred346 → IsCardExistsPred108 → ArtinGaloisStruct224
def IsMatrixLinearEqPred350 : Prop := convexMeasureDef_686 → IsMatrixLinearExistsPred504 → TensorLiouvilleNs22 → IsMatrixExistsPred16 → IsAnalyticNormLePred → MatrixLinearSpanNs2 → IsMatrixLinearEqZeroPred4 ∧ (IsBijExistsPred2 → IsExpNormExistsPred6)
def IsMatrixLinearEqPred1696 : Prop := IsCoprimeMemPred4 → IsBijExistsPred2 → IsMatrixLinearExistsPred504 → TensorLiouvilleNs22 → IsArtinGaloisEqPred1606 → IsAnalyticNormLePred → convexMeasureDef_686 → IsMatrixExistsPred16 → WittSubspaceNs386 → MatrixLinearSpanNs2 → IsCardExistsPred108 → ArtinGaloisStruct224 → IsDiffOnDiffNormExistsPred10 → ArtinGaloisStruct596 → IsMeasurableAbsEqZeroPred
def IsMatrixLinearEqPred260 : Prop := IsCoprimeMemPred4 → TensorLiouvilleNs22 → convexMeasureDef_686 → IsMatrixLinearExistsPred36
def IsMatrixLinearEqPred1860 : Prop := IsCoprimeMemPred4 → IsDetExistsPred2 → IsSubmoduleExistsPred60 → IsPolyCoeffNatDegExistsPred10 → IsMatrixLinearExistsPred36 → IsMatrixLinearExistsPred504 → TensorLiouvilleNs22 → convexMeasureDef_686 → IsCardExistsPred108 → IsMatrixLinearExistsPred346 → IsMatrixLinearEqZeroPred4 → IsExpNormExistsPred6 → IsMeasurableAbsEqZeroPred → FinrankSubmoduleAbsStruct2 → MvpolyPolyStruct108 → IsMatrixLinearExistsPred560
def IsMatrixLinearEqPred1064 : Prop := IsCoprimeMemPred4 → TensorLiouvilleNs22 → convexMeasureDef_686 → IsExpNormExistsPred6 → IsMeasurableAbsEqZeroPred → IsMatrixLinearExistsPred560 → FinrankSubmoduleAbsStruct2 → IsLinIndepExistsPred22
def IsMatrixLinearEqPred948 : Prop := IsFinrankExistsPred106 → InjStruct50 → IsMatrixLinearExistsPred346 → ∀ S, IsMatrixLinearEqZeroPred24 S
def IsMatrixLinearEqPred1408 : Prop := ArtinGaloisNs2080 → IsMvpolyPolyIdealExistsPred158
def IsMatrixLinearEqPred862 : Prop := ∀ S, ArtinGaloisStruct224 → IsExpNormExistsPred6 → IsLinIndepExistsPred22 → IsMatrixLinearEqZeroPred24 S → MvpolyPolyAnalyticStruct4 S → MatrixLinearStruct282 → IsPolynomialRingsExistsPred70 → IsPolynomialRingsExistsPred436 → IsDetLogAbsExistsPred → CoreArithmeticNs1856 → IsIdealPrimeExistsPred32 → IsLogCardExistsPred10 S

end PureShimura.CoreArithmeticNs3740
