import Proofs.MatrixLinear.StdNormExists238
import Proofs.MatrixLinear.MatrixLinearNs1370ContMatrixMem
import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310
open Matrix Complex MeasureTheory Metric PureShimura PureShimura.CoreArithmeticNs3740
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs SchemesCurvesNs450 CoreArithmeticNs4008 IsMvpolyPolyIdealMemPred8 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 WittSubspaceNs304 IsMvpolyPolyExistsPred54 deriv_eq_zero_lem)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4)
open MatrixLinearNs1676 (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def ArtinGaloisStruct252 (c : ℕ) (D : PolynomialRingsNs280) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c) ≤ 1 ∧
  1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ c ∧ (∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ c * euclid_norm_eq_lem_8 D y v) ∧
  (∀ T : ℝ, (∀ v, euclid_norm_eq_lem_8 D x v ≤ T * euclid_norm_eq_lem_8 D y v) → 0 ≤ T → derivDef_10 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (derivDef_10 D y x) ∧ euclid_norm_eq_lem_8 D y y ≤ c ∧
  ∀ v w, euclid_norm_eq_lem_8 D y (ad D.L ℝ v *ᵥ w) ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w ∧ (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w) ^ 2 ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w
def IsMatrixLinearExistsPred476 (c : ℕ) (D : PolynomialRingsNs280) : Prop := ∀ t y, MatrixLinearNs92 D t y → ∃ d ≤ deriv_eq_zero_lem D, (t = 1 → d = deriv_eq_zero_lem D) ∧ ∃ β χ, CoreArithmeticNs812 c D t y (d := d) β χ
theorem abs_sum_eq_lem_12 : CoreArithmeticNs938 = IsMatrixLinearPropPred94 ArtinGaloisStruct252 := rfl
theorem matrix_linear_eq_lem_10442 : IsPolynomialRingsNeZeroPred40 = IsMatrixLinearPropPred94 IsMatrixLinearExistsPred476 := rfl
def ArtinGaloisNs452 (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : PolynomialRingsNs280, D.n ≤ n → ArtinGaloisStruct252 c D ∧ IsMatrixLinearExistsPred476 c' D
def zmodDef_58 : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → ArtinGaloisNs452 R n
def CoreArithmeticNs1770 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def CoreArithmeticNs112 {n : ℕ} (Q A : CoreArithmeticNs1920 n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def FinrankSubmoduleStruct2 : Prop := ∀ n (Q : CoreArithmeticNs1920 n ℝ) (K : Set (CoreArithmeticNs1920 n ℝ)) (ρ ε : ℝ) (v : CoreArithmeticNs1920 n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, CoreArithmeticNs112 Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, CoreArithmeticNs112 Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def IsFinrankLePred12 : Prop := ∀ (D : PolynomialRingsNs280) ν (R : ℕ), IsAbsEqZeroPred D ν → ArtinGaloisNs452 R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : CoreArithmeticNs2252 D.n => matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * derivDef_10 D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def MatrixLinearNs298 {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : CoreArithmeticNs1920 n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def AnalyticZeroFree : Prop := ∀ (D : PolynomialRingsNs280) y (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (η : ℝ) (R c : ℕ), ArtinGaloisNs452 R D.n → (∀ i, MatrixLinearNs92 D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → MatrixLinearNs298 R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → MatrixLinearNs1676.Std.complexAnalyticDef_106 c η D y t
def IsPolynomialRingsEqPred56 : Prop := CombinatoricsGraphNs1064.IsDiffAbsExistsPred → ComplexAnalyticNs6.IsDiffExistsPred10 → ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → SubmoduleStruct32 → CoreArithmeticNs1770 → FinrankSubmoduleStruct2 → IsFinrankLePred12 → AnalyticZeroFree
def IsAbsLePred160 : Prop := ∀ n R (T : CoreArithmeticNs1920 n ℚ), ContainsSpecialLinear R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → MatrixLinearNs298 (A 1 R) T
def IsSubmoduleAbsExistsPred50 : Prop := ∀ D₀ D ι N Y R (s : CoreArithmeticNs1920 _ ℚ) (T : CoreArithmeticNs1920 _ ℚ), IsMatrixPrimeNormExistsPred4 D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * T = T * ω) → MatrixLinearNs298 R s →
  MatrixLinearNs298 R (artin_galois_iff_lem_86 T)

section
variable (b : ℝ) (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (t P : CoreArithmeticNs1920 D.n ℝ)
def CoreArithmeticNs2696 : Prop := ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ euclid_norm_eq_lem_8 D y v ≤ 1 ∧ ∃ x ∈ W, euclid_norm_eq_lem_8 D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * euclid_norm_eq_lem_8 D y (ad D.L ℝ v *ᵥ x - z)
def CoreArithmeticNs90 : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def PolynomialRingsNs1906 (R : ℕ) (D : PolynomialRingsNs280) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def MatrixLinearStruct284 (F : ℕ → ℕ) : Prop := ∀ (D : PolynomialRingsNs280) y t P R, ContainsSpecialLinear R → PolynomialRingsNs1906 R D → IsArtinGaloisEqPred1018 ℝ R y → IsArtinGaloisEqPred1018 ℝ R t → y ∈ D.X → CoreArithmeticNs90 D P →
  (∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', CoreArithmeticNs90 D P' ∧ CoreArithmeticNs2696 (F R) D y t P'
def IsMvpolyPolyIdealIffPred24 : Prop := ∀ D₀ D ι N Y b y (s : CoreArithmeticNs1920 _ ℚ) (t : CoreArithmeticNs1920 _ ℚ) P, IsPolynomialRingsNeZeroPred D₀ → IsPolynomialRingsNeZeroPred D → IsMatrixPrimeNormExistsPred4 D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * s = s * ω) → (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) → CoreArithmeticNs90 D₀ P → CoreArithmeticNs2696 b D₀ y (artin_galois_iff_lem_86 s) P →
    ∃ P', CoreArithmeticNs90 D P' ∧ CoreArithmeticNs2696 b D (coreArithmeticDef_224 ι y) (artin_galois_iff_lem_86 t) P'
def IsMatrixLePred32 : Prop := ∀ n j (Q S : CoreArithmeticNs1920 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : IsPolynomialRingsEqPred490 j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * tac_step_4 Q B ^ 2 ≤ tac_step_4 (Q * S) B * tac_step_4 (Q * S⁻¹) B
def IsDerivNormExistsPred6 : Prop := ∀ (D : PolynomialRingsNs280) (t P : CoreArithmeticNs1920 D.n ℝ) (R c : ℕ) d β χ, ArtinGaloisNs452 R D.n → MatrixLinearNs92 D t D.y₀ → CoreArithmeticNs90 D P → CoreArithmeticNs2696 R D D.y₀ t P → c ≤ R → d ≤ R →
  CoreArithmeticNs812 c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * matrix_linear_mem_lem_2370 D.L ℝ * B = 0 → (∃ A : CoreArithmeticNs1920 j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, tac_step_4 (D.exp_norm_exists_lem_6 (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * tac_step_4 (D.exp_norm_exists_lem_6 D.y₀) B ^ (-s : ℝ)
def IsConvexMeasureEqPred200 : Prop := IsMatrixLinearEventuallyPred6 → IsMatrixLePred32 → IsDerivNormExistsPred6
def MatrixLinearNs1858 (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : CoreArithmeticNs1920 n ℝ, Q.PosDef → ∃ (P : matrixLinearDef_768 n) (χ : Fin n → ℝ), Monotone χ ∧
  MatrixLinearNs2372.ConvexMeasureNs1494 c⁻¹ ((MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * coreArithmeticDef_2634 Q j ∧
    coreArithmeticDef_2634 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : CoreArithmeticNs1920 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → coreArithmeticDef_2634 Q' j ≤ T ^ j * coreArithmeticDef_2634 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        coreArithmeticDef_2634 Q' j = tac_step_4 Q' ((MatrixLinearNs2372.matrixMatrixDef_80 P.1).submatrix id (Fin.castLE h)))
def MatrixLinearNs942 (c : ℕ) (D : PolynomialRingsNs280) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (IsMvpolyPolyExistsPred54 D)) ∧ ∃ S : Set (CoreArithmeticNs1920 D.n ℤ),
  (Submodule.span ℚ (PolynomialRingsNs1684.matrixMatrixDef_106 '' S) : Set (CoreArithmeticNs1920 D.n ℚ)) = IsMvpolyPolyExistsPred54 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    euclid_norm_eq_lem_8 D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * euclid_norm_eq_lem_8 D y v
theorem matrix_linear_exists_lem_1442 : MatrixLinearNs1060 = ∀ n, ∃ c, MatrixLinearNs1858 c n := rfl
theorem matrix_linear_eq_lem_6768 : IsSubmoduleExistsPred28 = ComplexAnalyticNs36 MatrixLinearNs942 := rfl
def WittSubspaceNs386 : Prop := ∀ (D : PolynomialRingsNs280) y (l P : CoreArithmeticNs1920 D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, ArtinGaloisNs452 R D.n → m ≤ R → MatrixLinearNs1858 m D.n → c' ≤ R → MatrixLinearNs942 c' D Y →
  IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ Y → MatrixLinearNs92 D l y → CoreArithmeticNs90 D P → CoreArithmeticNs2696 R D y l P → X 4 R ≤ c → 0 < k → D.ComplexAnalyticNs154 f →
  (∀ x ∈ SchemesCurvesNs450 D l, norm_integral_eq_of_measurable_lem D k f x ≤ 1) → ∀ x ∈ SchemesCurvesNs450 D l, MatrixLinearReductionNs D Z x →
    ∃ x' ∈ SchemesCurvesNs450 D l, MatrixLinearReductionNs D ((Y + 2) ^ c) x' ∧ norm_integral_eq_of_measurable_lem D k f x ≤ (Y + Z + 2) ^ (c * k) * norm_integral_eq_of_measurable_lem D k f x'
def IsConvexMeasureEqPred164 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → MatrixLinearNs1060 → IsDerivNormExistsPred6 → WittSubspaceNs386
def IsMatrixLinearEqPred190 : Prop := ∀ (D : PolynomialRingsNs280) b y t l P α, N.MatrixLinearNs34 D α → l * α = α * t → CoreArithmeticNs90 D P → CoreArithmeticNs2696 b D y t P →
  CoreArithmeticNs90 D (α * P * α⁻¹) ∧ CoreArithmeticNs2696 b D (α *ᵥ y) l (α * P * α⁻¹)
def IsComplexAnalyticEventuallyPred2 : Prop := ∀ (D : PolynomialRingsNs280) y (g g' : CoreArithmeticNs1920 D.n ℝ), y ∈ D.X → N.MatrixLinearNs34 D g → gᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ g *ᵥ v) → g ∈ CoreArithmeticNs4008 D
def IsPolyEqPred8 (F : ℕ → ℕ) : Prop := ∀ (D : PolynomialRingsNs280) m (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) ψ a y z t e R, ContainsSpecialLinear R → PolynomialRingsNs1906 R D → m ≤ R → IsArtinGaloisEqPred1018 ℝ R y →
  IsArtinGaloisEqPred1018 ℝ R (fun i => artin_galois_iff_lem_86 (ρ i), artin_galois_iff_lem_86 ψ, artin_galois_iff_lem_86 a, fun i => artin_galois_iff_lem_86 (t i), fun i => artin_galois_iff_lem_86 (e i)) → ArtinGaloisNs2300 ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → CoreArithmeticNs1920 m ℝ), (∀ i, g i ∈ CoreArithmeticNs4008 D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * euclid_norm_eq_lem_8 D y ((g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹ - artin_galois_iff_lem_86 (t i)) *ᵥ u) ≤ euclid_norm_eq_lem_8 D y u) →
    (A 0 * artin_galois_iff_lem_86 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * artin_galois_iff_lem_86 (e 1) * (A 1)⁻¹ * (A 0 * artin_galois_iff_lem_86 (e 0) * (A 0)⁻¹ * p)).rank + 2

end PureShimuraBounds.MatrixLinearNs310
