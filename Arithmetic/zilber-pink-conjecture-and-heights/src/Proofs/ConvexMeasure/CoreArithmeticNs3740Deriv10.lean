import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric

section
variable (D : PolynomialRingsNs280)
def derivDef_10 (y x : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := euclid_norm_eq_lem_8 D y (x - y)
def rho (x y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := matrixMatrixDef_4 D x * matrixMatrixDef_4 D y / ‖D.detDef_26 (tensorKronecker D y) x‖ ^ 2
def IsNormLePred22 (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := f x * D.detDef_26 (tensorKronecker D y) x ^ k / √(matrixMatrixDef_4 D y ^ k)
def IsCardProdExistsPred12 (g : CoreArithmeticNs1920 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := D.detDef_26 (g.map ofReal) x
def MatrixLinearNs92 (t : CoreArithmeticNs1920 D.n ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := CoreArithmeticNs1730 D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def IsDiffOnDiffMatrixMemPred2 (y : IsPolynomialRingsEqPred490 D.n ℝ) (A : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def IsMatrixLinearPropPred94 (P : ℕ → PolynomialRingsNs280 → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : PolynomialRingsNs280, D.n ≤ n → P c D

def ArtinGaloisNs3102 : Prop := ∀ (D₁ D : PolynomialRingsNs280) g, IsMvpolyPolyIdealMemPred8 D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, euclid_norm_eq_lem_8 D (g *ᵥ y) (g *ᵥ v) = euclid_norm_eq_lem_8 D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.ComplexAnalyticNs154 f ↔ D₁.ComplexAnalyticNs154 fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.IsNormAbsExistsPred8, (fun x => (j x)⁻¹) ∈ D₁.IsNormAbsExistsPred8 ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * matrixMatrixDef_4 D (g *ᵥ x) = matrixMatrixDef_4 D₁ x ∧ ∀ y ∈ D₁.X,
    D.detDef_26 (tensorKronecker D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.detDef_26 (tensorKronecker D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (CoreArithmeticNs1730 D h ↔ CoreArithmeticNs1730 D₁ h₁) ∧
      (h ∈ CoreArithmeticNs4008 D ↔ h₁ ∈ CoreArithmeticNs4008 D₁) ∧ (CoreArithmeticNs1730 D h → ∀ x ∈ D₁.X, IsCardProdExistsPred12 D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * IsCardProdExistsPred12 D₁ h₁ x)
def ArtinGaloisStruct496 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, (∀ f, D.ComplexAnalyticNs154 f ↔ IsDiffOnDiffMatrixMemPred2 D y D.X f) ∧ D.detDef_26 (tensorKronecker D y) y = matrixMatrixDef_4 D y ∧ (∀ x ∈ D.X,
  D.detDef_26 (tensorKronecker D y) x = star (D.detDef_26 (tensorKronecker D x) y) ∧ D.detDef_26 (tensorKronecker D y) x ≠ 0 ∧ derivDef_10 D y x = derivDef_10 D x y ∧ ∀ g, CoreArithmeticNs1730 D g →
    D.detDef_26 (tensorKronecker D (g *ᵥ y)) (g *ᵥ x) * IsCardProdExistsPred12 D g x * star (IsCardProdExistsPred12 D g y) = D.detDef_26 (tensorKronecker D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def IsPolynomialRingsIffPred : Prop := ∀ D : PolynomialRingsNs280, IsClosed (CoreArithmeticNs4008 D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ CoreArithmeticNs4008 D) ∧
  (∀ g ∈ CoreArithmeticNs4008 D, CoreArithmeticNs1730 D g ∧ g⁻¹ ∈ CoreArithmeticNs4008 D ∧ ∀ h ∈ CoreArithmeticNs4008 D, g * h ∈ CoreArithmeticNs4008 D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.MatrixLinearNs34 D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ CoreArithmeticNs4008 D | derivDef_10 D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ CoreArithmeticNs4008 D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, CoreArithmeticNs1730 D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, MatrixLinearNs92 D t y → ∀ O ∈ nhds (1 : CoreArithmeticNs1920 D.n ℝ), ∀ᶠ l in nhds t, N.MatrixLinearNs34 D l → l * l = 1 → ∃ u ∈ CoreArithmeticNs4008 D ∩ O, l * u = u * t
def CoreArithmeticNs938 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c) ≤ 1 ∧
  1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ c ∧ (∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ c * euclid_norm_eq_lem_8 D y v) ∧
  (∀ T : ℝ, (∀ v, euclid_norm_eq_lem_8 D x v ≤ T * euclid_norm_eq_lem_8 D y v) → 0 ≤ T → derivDef_10 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (derivDef_10 D y x) ∧ euclid_norm_eq_lem_8 D y y ≤ c ∧
  ∀ v w, euclid_norm_eq_lem_8 D y (ad D.L ℝ v *ᵥ w) ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w ∧ (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w) ^ 2 ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w
structure CoreArithmeticNs812 (c : ℕ) (D : PolynomialRingsNs280) (t : CoreArithmeticNs1920 D.n ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ)
    (χ : (Fin d → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  IsMatrixLinearLePred72 : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ SchemesCurvesNs450 D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * derivDef_10 D (χ a) (χ b) ∧
    derivDef_10 D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  combinatorics_graph_eq_lem_462 : χ 0 = y ∧ ∀ x ∈ SchemesCurvesNs450 D t, c * derivDef_10 D y x < 1 → x ∈ χ '' ball 0 1
  matrix_linear_eq_lem_3368 : ∀ a ∈ ball 0 1, χ (-a) = N.mvpolyPolyDef_720 D y *ᵥ χ a
def IsPolynomialRingsNeZeroPred40 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ t y, MatrixLinearNs92 D t y → ∃ d ≤ deriv_eq_zero_lem D, (t = 1 → d = deriv_eq_zero_lem D) ∧ ∃ β χ, CoreArithmeticNs812 c D t y (d := d) β χ
def IsCardNePred2 : Prop := ∀ n (Q : CoreArithmeticNs1920 n ℝ) (R : ℝ) (s : Finset (IsPolynomialRingsEqPred490 n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def IsConvexMeasureEqPred82 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → IsAnalyticNormLePred
def artinGaloisDef_846 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ derivDef_10 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivDef_10 D y y') →
    ∑ y ∈ s, √(rho D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def IsConvexMeasureEqPred104 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → IsCardNePred2 → artinGaloisDef_846
def IsConvexMeasureExistsPred44 : Prop := ComplexAnalyticNs36 fun c D X => ∀ (M Z : ℕ) y, MatrixLinearReductionNs D Z y → (∃ P : matrixLinearDef_768 D.n, ∀ i, euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * derivDef_10 D y (arithmeticAction γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + derivDef_10 D y (arithmeticAction γ y)) ^ c
def IsConvexMeasureEqPred58 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → artinGaloisDef_846 → IsConvexMeasureExistsPred44 → MatrixLinearSpanNs2

abbrev CoreArithmeticNs2252 (n : ℕ) := Fin n → Fin n → ℝ
def IsAbsEqZeroPred (D : PolynomialRingsNs280) (ν : Measure (CoreArithmeticNs2252 D.n)) : Prop := ν (CoreArithmeticNs4008 D)ᶜ = 0 ∧ (∀ h ∈ CoreArithmeticNs4008 D, ν.map (fun g => (h * of g : CoreArithmeticNs1920 D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | derivDef_10 D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | derivDef_10 D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def SubmoduleStruct32 : Prop := IsPolynomialRingsIffPred → ∀ D, ∃ ν, IsAbsEqZeroPred D ν
def IsFinrankLePred12 : Prop := ∀ D ν, IsAbsEqZeroPred D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : CoreArithmeticNs2252 D.n => matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * derivDef_10 D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def IsConvexMeasureEqPred216 : Prop := ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsCardNePred2 → IsFinrankLePred12
def CoreArithmeticNs1770 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def zmodDef_386 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) : Prop := (∀ i, MatrixLinearNs92 D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def IsSumEventuallyPred12 : Prop := ∀ D t, zmodDef_386 D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → CoreArithmeticNs1920 D.n ℝ), (∀ i, u i ∈ CoreArithmeticNs4008 D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' SchemesCurvesNs450 D (t i)) ∧ derivDef_10 D D.y₀ x ≤ C * ∑ i, derivDef_10 D D.y₀ (u i *ᵥ D.y₀)
def IsSubmoduleLtPred2 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → CoreArithmeticNs1920 D.n ℝ) → (ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), MvpolyPolyAbsStruct20 D t Ω η (1 / k) s l K →
    (∀ a, D.ComplexAnalyticNs154 (f a) ∧ ∀ y ∈ SchemesCurvesNs450 D (l a), norm_integral_eq_of_measurable_lem D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, ConvexMeasureGenNs D r x y → x ∈ Ω) → P l f y
def IsNormExistsPred100 : Prop := ∀ D t η, zmodDef_386 D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, IsSubmoduleLtPred2 D t η k (fun l f y => ∀ a b,
  ∀ x ∈ SchemesCurvesNs450 D (l a), ∀ x' ∈ SchemesCurvesNs450 D (l b), k ^ 2 * derivDef_10 D y x ≤ C → k ^ 2 * derivDef_10 D y x' ≤ C →
    ‖IsNormLePred22 D k (f a) y x - IsNormLePred22 D k (f b) y x'‖ ≤ ε) 0
def IsConvexMeasureEqPred232 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → IsSumEventuallyPred12 → IsNormExistsPred100
def IsIdealPrimeValExistsPred : Prop := ∀ D t η, zmodDef_386 D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, IsSubmoduleLtPred2 D t η k (fun l f y => ∃ φ,
  IsDiffOnDiffMatrixMemPred2 D y {x ∈ D.X | k * derivDef_10 D y x < R} φ ∧ ∀ x ∈ D.X, k * derivDef_10 D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ SchemesCurvesNs450 D (l a) → ‖IsNormLePred22 D k (f a) y x - φ x‖ ≤ ε) 1
def IsConvexMeasureEqPred112 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → CoreArithmeticNs1770 → IsNormExistsPred100 → IsIdealPrimeValExistsPred
def FinrankMeasurableSubmoduleStruct : Prop := ∀ D : PolynomialRingsNs280, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : CoreArithmeticNs2252 D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.ComplexAnalyticNs154 u ∧ ∀ h ∈ CoreArithmeticNs4008 D, norm_integral_eq_of_measurable_lem D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ CoreArithmeticNs4008 D, Φ (h * g : CoreArithmeticNs1920 D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = IsCardProdExistsPred12 D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      IsDiffOnDiffMatrixMemPred2 D D.y₀ {x ∈ D.X | k * derivDef_10 D D.y₀ x < R} φ → (∀ g ∈ CoreArithmeticNs4008 D, k * derivDef_10 D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : CoreArithmeticNs1920 D.n ℝ) * IsCardProdExistsPred12 D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / IsCardProdExistsPred12 D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def IsConvexMeasureEqPred68 : Prop := ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → SubmoduleStruct32 → IsFinrankLePred12 → FinrankMeasurableSubmoduleStruct
def IsPolynomialRingsEqPred16 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → IsIdealPrimeValExistsPred → FinrankMeasurableSubmoduleStruct → IsArtinGaloisEqPred1606

def tac_step_4 {n j : ℕ} (Q : CoreArithmeticNs1920 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def IsMatrixLinearEventuallyPred6 : Prop := ∀ n j (Q S : CoreArithmeticNs1920 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  tac_step_4 Q B ^ 2 ≤ tac_step_4 (Q * S) B * tac_step_4 (Q * S⁻¹) B ∧ (tac_step_4 (Q * S) B * tac_step_4 (Q * S⁻¹) B ≤ tac_step_4 Q B ^ 2 → ∃ A : CoreArithmeticNs1920 j ℝ, S * B = B * A)
def coreArithmeticDef_2634 {n : ℕ} (Q : CoreArithmeticNs1920 n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, tac_step_4 Q (B.1.map Int.cast)
def MatrixLinearNs1060 : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : CoreArithmeticNs1920 n ℝ, Q.PosDef → ∃ (P : matrixLinearDef_768 n) (χ : Fin n → ℝ), Monotone χ ∧
  MatrixLinearNs2372.ConvexMeasureNs1494 c⁻¹ ((MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * coreArithmeticDef_2634 Q j ∧
    coreArithmeticDef_2634 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : CoreArithmeticNs1920 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → coreArithmeticDef_2634 Q' j ≤ T ^ j * coreArithmeticDef_2634 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        coreArithmeticDef_2634 Q' j = tac_step_4 Q' ((MatrixLinearNs2372.matrixMatrixDef_80 P.1).submatrix id (Fin.castLE h)))
def IsDerivNormExistsPred6 : Prop := ∀ (D : PolynomialRingsNs280) (t P : CoreArithmeticNs1920 D.n ℝ), MatrixLinearNs92 D t D.y₀ → (∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, CoreArithmeticNs812 c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * matrix_linear_mem_lem_2370 D.L ℝ * B = 0 → (∃ A : CoreArithmeticNs1920 j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, tac_step_4 (D.exp_norm_exists_lem_6 (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * tac_step_4 (D.exp_norm_exists_lem_6 D.y₀) B ^ (-s : ℝ)
def IsConvexMeasureEqPred200 : Prop := IsPolynomialRingsIffPred → IsMatrixLinearEventuallyPred6 → IsDerivNormExistsPred6
def IsSubmoduleExistsPred28 : Prop := ComplexAnalyticNs36 fun c D X => IsField (Algebra.adjoin ℚ (IsMvpolyPolyExistsPred54 D)) ∧ ∃ S : Set (CoreArithmeticNs1920 D.n ℤ),
  (Submodule.span ℚ (PolynomialRingsNs1684.matrixMatrixDef_106 '' S) : Set (CoreArithmeticNs1920 D.n ℚ)) = IsMvpolyPolyExistsPred54 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    euclid_norm_eq_lem_8 D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * euclid_norm_eq_lem_8 D y v
def IsConvexMeasureEqPred164 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → MatrixLinearNs1060 → IsDerivNormExistsPred6 → IsSubmoduleExistsPred28 → WittSubspaceNs386

end PureShimura.CoreArithmeticNs3740
