import Proofs.PolynomialRings.WCombinatoricsGraphNs186
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2

set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex Filter Topology
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
variable (D : PolynomialRingsNs280)

def CoreArithmeticNs4008 : Set (CoreArithmeticNs1920 D.n ℝ) := connectedComponentIn {g | CoreArithmeticNs1730 D g} 1
def norm_integral_eq_of_measurable_lem (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := ‖f y‖ * √(matrixMatrixDef_4 D y ^ k)
def ConvexMeasureGenNs (r : ℝ) (x y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (x - y) ≤ r ^ 2
def SchemesCurvesNs450 (t : CoreArithmeticNs1920 D.n ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def ArtinGaloisNs2082 (r : ℝ) (h t t' : CoreArithmeticNs1920 D.n ℝ) : Prop := ∃ u ∈ CoreArithmeticNs4008 D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure MvpolyPolyAbsStruct20 (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (Ω : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → CoreArithmeticNs1920 D.n ℝ)
    (K : ι → ι → Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ SchemesCurvesNs450 D (l a), ∃ h ∈ CoreArithmeticNs4008 D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ CoreArithmeticNs4008 D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ArtinGaloisNs2082 D r h (t i) (l a)
  core_arithmetic_eq_lem_11764 : ∀ h ∈ CoreArithmeticNs4008 D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → ArtinGaloisNs2082 D η h (t 0) (l a) → ArtinGaloisNs2082 D η h (t 1) (l b) →
    ∀ x ∈ SchemesCurvesNs450 D (l a) ∩ SchemesCurvesNs450 D (l b), ConvexMeasureGenNs D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, ConvexMeasureGenNs D r x' x
  sub : ∀ a b, K a b ⊆ SchemesCurvesNs450 D (l a) ∩ SchemesCurvesNs450 D (l b)
def IsArtinGaloisEqPred1606 : Prop := ∀ (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (η : ℝ), (∀ i, CoreArithmeticNs1730 D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), MvpolyPolyAbsStruct20 D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ CoreArithmeticNs4008 D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | ConvexMeasureGenNs D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ SchemesCurvesNs450 D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.detDef_26 (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.ComplexAnalyticNs154 (f a) ∧ ∀ y ∈ SchemesCurvesNs450 D (l a), norm_integral_eq_of_measurable_lem D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.ComplexAnalyticNs154 u ∧ (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.detDef_26 (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ SchemesCurvesNs450 D (l a), (∀ x, ConvexMeasureGenNs D 1 x y → x ∈ Ω) → norm_integral_eq_of_measurable_lem D k (u - f a) y ≤ 1 / 2
def IsAnalyticNormLePred : Prop := ∀ n, ∃ c : ℕ, ∀ D : PolynomialRingsNs280, D.n ≤ n → ∀ t k f (r : ℝ), CoreArithmeticNs1730 D t → t * t = 1 → D.ComplexAnalyticNs154 f → 0 < k → 0 ≤ r →
  (∀ y ∈ SchemesCurvesNs450 D t, norm_integral_eq_of_measurable_lem D k f y ≤ 1) → ∀ x ∈ SchemesCurvesNs450 D t, ∀ y ∈ SchemesCurvesNs450 D t, ConvexMeasureGenNs D r x y → |norm_integral_eq_of_measurable_lem D k f x - norm_integral_eq_of_measurable_lem D k f y| ≤ c * k * r
def IsMvpolyPolyIdealMemPred8 (D' : PolynomialRingsNs280) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def IsBijExistsPred2 : Prop := ∀ D₀ m ρ ψ a z t₀ e, IsPolynomialRingsNeZeroPred D₀ → Pair D₀ m ρ ψ a z t₀ e → IsFinrankSubmoduleMatrixEqZeroPred D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : PolynomialRingsNs280, Fin 2 → CoreArithmeticNs1920 D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, CoreArithmeticNs1730 p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ), IsMvpolyPolyIdealMemPred8 p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t i = t i * ω) ∧ artin_galois_iff_lem_86 (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × CoreArithmeticNs1920 D.n ℚ // IsMatrixMatrixExistsPred24 ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.MatrixLinearNs62 D α ∧ artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, artin_galois_iff_lem_86 q.1.2 * g = g * l q) ∧ MvpolyPolyAbsStruct20 p.1 p.2 {y ∈ p.1.X | MatrixLinearReductionNs D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ SchemesCurvesNs450 p.1 (l q) ∩ SchemesCurvesNs450 p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.CoreArithmeticNs2664 (g *ᵥ y) N}
def IsMatrixExistsPred16 : Prop := ∀ n, ∃ c : ℕ, ∀ D : PolynomialRingsNs280, D.n ≤ n → IsPolynomialRingsNeZeroPred D → ∀ (t : CoreArithmeticNs1920 D.n ℚ) (B k κ : ℕ) f, D.MatrixLinearNs62 D t → t * t = 1 →
  IsMatrixMatrixExistsPred24 B t → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ B → 0 < k → D.ComplexAnalyticNs154 f → (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 t), norm_integral_eq_of_measurable_lem D k f y ≤ 1 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (arithmeticAction γ y) = D.detDef_26 (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 t), ¬ MatrixLinearReductionNs D ((B + k + κ + 2) ^ c) y → norm_integral_eq_of_measurable_lem D k f y ≤ Real.exp (-κ)
def WittSubspaceNs386 : Prop := ∀ (D₁ : PolynomialRingsNs280) (t₁ : CoreArithmeticNs1920 D₁.n ℝ) (P : CoreArithmeticNs1920 D₁.n ℝ), CoreArithmeticNs1730 D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) g (X Z k : ℕ) f, IsPolynomialRingsNeZeroPred D → IsMvpolyPolyIdealMemPred8 D₁ D g →
    (∀ ω : CoreArithmeticNs1920 D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D)) → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X → 0 < k → D₁.ComplexAnalyticNs154 f →
    (∀ y ∈ SchemesCurvesNs450 D₁ t₁, norm_integral_eq_of_measurable_lem D₁ k f y ≤ 1) → ∀ x ∈ SchemesCurvesNs450 D₁ t₁, MatrixLinearReductionNs D Z (g *ᵥ x) →
      ∃ y ∈ SchemesCurvesNs450 D₁ t₁, MatrixLinearReductionNs D ((X + 2) ^ c) (g *ᵥ y) ∧ norm_integral_eq_of_measurable_lem D₁ k f x ≤ (X + Z + 2) ^ (c * k) * norm_integral_eq_of_measurable_lem D₁ k f y
def CoreArithmeticNs86 {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, CombinatoricsGraphNs186 B (s * x i)
def SchemesCurvesNs922 (B : ℕ) (t l : CoreArithmeticNs1920 D.n ℚ) : Prop := IsMatrixMatrixExistsPred24 B l ∧ ∃ α, D.MatrixLinearNs62 D α ∧ artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D ∧ l * α = α * t
def IsMultiplicativeSpectrumPoint (B : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := MatrixLinearReductionNs D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.CoreArithmeticNs2664 y N
def WittSubspaceNs304 {D₀ : PolynomialRingsNs280} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t i = t i * ω
def IsMatrixLinearExistsPred560 : Prop := ∀ D₀ m ρ ψ a z t₀ e, IsPolynomialRingsNeZeroPred D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n ≤ n →
  IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → ∃ fr : Fin 2 → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
    (∀ (D₁ : PolynomialRingsNs280) g (t₁ : Fin 2 → CoreArithmeticNs1920 D₁.n ℝ), IsMvpolyPolyIdealMemPred8 D₁ D g → (∀ i, artin_galois_iff_lem_86 (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = coreArithmeticDef_224 ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (l₁ : Fin 2 → CoreArithmeticNs1920 D₁.n ℝ) y,
      h ∈ CoreArithmeticNs4008 D₁ → (∀ i, SchemesCurvesNs922 D B (t i) (l i) ∧ artin_galois_iff_lem_86 (l i) * g = g * l₁ i ∧ ArtinGaloisNs2082 D₁ η h (t₁ i) (l₁ i) ∧ coreArithmeticDef_224 (l i) y = y) → IsMultiplicativeSpectrumPoint D B y →
        CoreArithmeticNs86 ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, SchemesCurvesNs922 D B (t i) l → (∀ y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs86 ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (arithmeticAction γ y), D.detDef_26 (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
        (∀ f, (D.ComplexAnalyticNs154 f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
            f (arithmeticAction γ y) = D.detDef_26 (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.ComplexAnalyticNs154 f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l))) ∧
        ∀ B', B ≤ B' → ∀ y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B' y →
          CoreArithmeticNs86 ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def IsCardSumExistsPred8 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) (X M : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ,
    (∀ f, D.ArtinGaloisNs1316 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (z y) (z y') → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y) ∧
    (∀ y, D.ArtinGaloisNs2220 y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ArtinGaloisNs1316 M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ matrixLinearDef_510 D.L D.y₀
def IsLinIndepExistsPred22 (S : WittSubspaceNs1120) : Prop := ∀ D₀ m ρ ψ a z t₀ e, IsPolynomialRingsNeZeroPred D₀ → Pair D₀ m ρ ψ a z t₀ e → IsFinrankSubmoduleMatrixEqZeroPred D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.ArtinGaloisNs1316 M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), PolynomialRingsNs988 D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → z y ≠ 0 → CoreArithmeticNs86 ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.ArtinGaloisNs1316 M k f → (∀ l y, SchemesCurvesNs922 D ((X + M + k + 2) ^ c) (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end PureShimura.W
