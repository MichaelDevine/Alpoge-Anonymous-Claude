import Proofs.ConvexMeasure.CoreArithmeticNs3740CoreArithmeticNs42
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open Metric Filter Topology

def card_iff_lem_18 {n : ℕ} (v : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n ℝ := matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v)
def CardStruct10 : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (IsPolynomialRingsEqPred490 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → IsPolynomialRingsEqPred490 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : IsPolynomialRingsEqPred490 n ℝ, (∀ r ∈ R, card_iff_lem_18 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => card_iff_lem_18 (v j))) ∧ ∀ K : CoreArithmeticNs1920 n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : IsPolynomialRingsEqPred490 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def MvpolyPolyCoeffStruct26 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ x ∈ D.X, ∀ v, c * derivDef_10 D x v ≤ 1 → ∃ x' ∈ D.X, derivDef_10 D x x' ≤ c * derivDef_10 D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def IsMatrixLinearEqPred1740 : Prop := CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → CardStruct10 → MvpolyPolyCoeffStruct26 → IsMatrixLinearExistsPred504
def IsMatrixLinearEqPred1772 : Prop := CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → TensorLiouvilleNs22

def AbsSumStruct12 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def CoreArithmeticNs2910 {n : ℕ} (P : matrixLinearDef_768 n) (a : Fin n → ℤ) (b : ℤ) : MatrixLinearNs1520 n := Submodule.span ℚ ((fun i => submoduleDef_248 (P.1ᵀ i)) '' {i | b ≤ a i})
structure MatrixLinearNs1282 (D : PolynomialRingsNs280) (T C : ℕ) (y y₁ h : IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ MatrixLinearReductionNs D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  convexMeasureDef_370 : ∃ (P : matrixLinearDef_768 D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.FilteredRingGrading D (CoreArithmeticNs2910 P a) ∧ (∀ i, euclid_norm_eq_lem_8 D y₁ (card_iff_lem_18 (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ card_iff_lem_18 (P.1ᵀ i) - ψ (a i) • card_iff_lem_18 (P.1ᵀ i) ∈ matrixLinearDef_666 (CoreArithmeticNs2910 P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def IsCardExistsPred132 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, ComplexAnalyticNs36 fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, MatrixLinearNs1282 D T C y y₁ h
def IsMatrixLinearEqPred344 : Prop := CoreArithmeticNs938 → AbsSumStruct12 → IsCardExistsPred132
def IsMatrixLinearLePred136 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ T C y y₁ h t, c ≤ C → MatrixLinearNs1282 D T C y y₁ h → CoreArithmeticNs1730 D (artin_galois_iff_lem_86 t) → IsMatrixMatrixExistsPred24 T t → coreArithmeticDef_224 t y = y → coreArithmeticDef_224 t h = h
def IsSubmoduleLogSumExistsPred : Prop := IsMatrixLinearPropPred94 fun c D => ∀ T C y y₁ h s τ κ, 0 < C → MatrixLinearNs1282 D T C y y₁ h → Lie.ArtinGaloisNs1316 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (IsPolynomialRingsEqPred490 D.n ℤ), (∀ v ∈ S, euclid_norm_eq_lem_8 D y₁ (card_iff_lem_18 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (card_iff_lem_18 '' S)) ∧
  (∃ b : D.MatrixLinearNs1498, CombinatoricsGraphNs1064.SubmoduleStruct68 b y₁ (∑ j, κ j) ∧ ∀ j, euclid_norm_eq_lem_8 D y₁ (card_iff_lem_18 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → CoreArithmeticNs1730 D (artin_galois_iff_lem_86 t) → t * t = 1 → IsMatrixMatrixExistsPred24 T t →
    coreArithmeticDef_224 t y₁ = y₁ → coreArithmeticDef_224 t h = h → ∃ (a : D.MatrixLinearNs1498) (j : Fin a.m), coreArithmeticDef_224 t (card_iff_lem_18 (a.N j)) = card_iff_lem_18 (a.N j) ∧ T ^ C * euclid_norm_eq_lem_8 D y (card_iff_lem_18 (a.N j)) ≤ T ^ c
def IsMatrixLinearEqPred962 : Prop := CoreArithmeticNs938 → CardStruct10 → IsSubmoduleLogSumExistsPred
def IsMatrixLinearEqPred354 : Prop := IsCardExistsPred132 → IsMatrixLinearLePred136 → IsSubmoduleLogSumExistsPred → convexMeasureDef_686
def IsConvexMeasureEqPred236 : Prop := CoreArithmeticNs938 → IsCardNePred2 → IsCardExistsPred132 → IsConvexMeasureExistsPred56
def IsMatrixLinearExistsPred208 : Prop := ComplexAnalyticNs36 fun c D X => ∀ B l y, D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 B l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → ∃ y₁ ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
  MatrixLinearReductionNs D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, MatrixLinearReductionNs D Z y → derivDef_10 D y₁ y ≤ (X + B + Z + 2) ^ c
def IsMatrixLinearEqPred1640 : Prop := CoreArithmeticNs938 → IsCardExistsPred132 → IsMatrixLinearLePred136 → IsMatrixLinearExistsPred208

def IsDiffOnDiffTendstoLePred : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def IsPolynomialRingsFrequentlyPred : Prop := IsMatrixLinearPropPred94 fun c D => ∀ (a : D.MatrixLinearNs1498) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * euclid_norm_eq_lem_8 D y (card_iff_lem_18 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.ComplexAnalyticNs154 f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.SchemesCurvesNs116 (a.sumDef_266 (Pi.single j z)) y (β z) ∧ matrixMatrixDef_4 D (β z) * ‖D.detDef_26 (D.e2 (a.sumDef_266 (Pi.single j z))) y‖ ^ 2 = p z.im * matrixMatrixDef_4 D y
def IsMatrixLinearEqPred1992 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → IsPolynomialRingsFrequentlyPred
def IsMatrixLinearEqPred1276 : Prop := ArtinGaloisNs3102 → IsCardExistsPred132 → IsMatrixLinearLePred136 → IsSubmoduleLogSumExistsPred → IsDiffOnDiffTendstoLePred → IsPolynomialRingsFrequentlyPred → IsMatrixExistsPred16

def IsMatrixLinearExistsPred574 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ T y y₁ h M, MatrixLinearNs1282 D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.ArtinGaloisNs1316 M c E ∧
  1 ≤ norm_integral_eq_of_measurable_lem D c E y * √(rho D y y₁ ^ c) ∧ ∀ Z x, MatrixLinearReductionNs D Z x → norm_integral_eq_of_measurable_lem D c E x ≤ (T + Z) ^ c ^ 2
def IsSubmoduleMemPred8 : Prop := ∀ (D : PolynomialRingsNs280) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.ArtinGaloisNs1316 D.L y h (s := s) τ κ → (∀ w ∈ W, CombinatoricsGraphNs1064.G.matrixDef_424 (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → CombinatoricsGraphNs1064.G.matrixDef_424 (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ v ∈ V, CombinatoricsGraphNs1064.G.rho (Fin m) (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ CombinatoricsGraphNs1064.G.rho (Fin m) (D.exp_norm_exists_lem_6 y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ CombinatoricsGraphNs1064.G.rho (Fin m) (D.exp_norm_exists_lem_6 (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def IsMatrixLinearEqPred1508 : Prop := IsPolynomialRingsIffPred → IsAbelianHeightsEqPred454 → IsSubmoduleMemPred8
def IsMatrixLinearEqPred1914 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → IsCardNePred2 → CardStruct10 → IsSubmoduleLogSumExistsPred → IsSubmoduleMemPred8 → IsMatrixLinearExistsPred574
def IsFinrankLePred84 : Prop := ∀ (D : PolynomialRingsNs280) (T M k : ℕ) f, 0 < M → D.ArtinGaloisNs1316 M k f → ∃ C : ℝ, ∀ y y₁ h, MatrixLinearNs1282 D T 1 y y₁ h →
  norm_integral_eq_of_measurable_lem D k f y * √(rho D y y₁ ^ k) ≤ C
def IsDetCardNormExistsPred : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → CoreArithmeticNs1920 r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (IsPolynomialRingsEqPred490 r ℂ)) (C : ℝ),
  ∀ x : IsPolynomialRingsEqPred490 r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def IsMatrixLinearEqPred418 : Prop := CoreArithmeticNs938 → IsCardExistsPred132 → IsMatrixLinearExistsPred574 → IsFinrankLePred84 → IsDetCardNormExistsPred → IsTensorLiouvilleExistsPred30

def PolynomialRingsNs712 {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def IsConvexSumExistsPred : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → PolynomialRingsNs712 Ω a f →
  ∃ g : Fin e → _, (∀ j, PolynomialRingsNs712 Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def IsConvexSumEventuallyPred : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, PolynomialRingsNs712 Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, PolynomialRingsNs712 Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def IsMatrixLinearEqPred1460 : Prop := IsConvexSumExistsPred → IsConvexSumEventuallyPred
def IsMatrixExistsPred44 : Prop := IsMatrixLinearPropPred94 fun c D => (∀ M k f, 0 < M → D.ArtinGaloisNs1316 M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, ComplexAnalyticNs18 D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (deriv_eq_zero_lem D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < deriv_eq_zero_lem D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def IsHasSumNormLePred2 : Prop := IsMatrixLinearPropPred94 fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.ComplexAnalyticNs154 h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.ArtinGaloisNs1316 M k (AbelianHeightsNs16.sumDef_340 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k h) ∧ AbelianHeightsNs314 D k (AbelianHeightsNs16.sumDef_340 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => matrix_eq_lem_36 D v (CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h) y) (matrix_eq_lem_36 D v (AbelianHeightsNs16.sumDef_340 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k h) y)
def IsMatrixLinearEqPred1034 : Prop := ArtinGaloisStruct496 → CoreArithmeticNs938 → artinGaloisDef_846 → IsHasSumNormLePred2
def IsMatrixLinearEqPred1536 : Prop := IsConvexMeasureEqPred2 → IsConvexSumEventuallyPred → IsMatrixExistsPred44 → IsHasSumNormLePred2 → IsMvpolyPolyAbsExistsPred4

def IsMatrixLinearExistsPred102 : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498) (j : Fin a.m), IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear D → ∀ φ : CoreArithmeticNs1920 D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ ε ∈ IsMvpolyPolyExistsPred54 D, φ ε < m ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D, matrixMatrixDef_106 γ *ᵥ ω *ᵥ submoduleDef_248 (a.N j) = (ε * ω) *ᵥ submoduleDef_248 (a.N j)
def IsMatrixLinearEqPred352 : Prop := MatrixLinearNs1452.IsAbsLePred72 → IsSubmoduleExistsPred28 → IsMatrixLinearExistsPred102
def IsMatrixLinearEqPred1996 : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498) (j : Fin a.m) k φ (m : ℕ), IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear D → D.ComplexAnalyticNs154 φ → AbelianHeightsNs16.CoreArithmeticNs1810 D (D.core_arithmetic_eq_of_matrix_lem_476 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, MatrixLinearNs2372.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • card_iff_lem_18 (a.N j))) *ᵥ x) /
    IsCardProdExistsPred12 D (NormedSpace.exp (ad D.L ℝ ((6 * t) • card_iff_lem_18 (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def IsMatrixLinearEqPred1366 : Prop := ArtinGaloisNs3102 → IsSubmoduleExistsPred28 → IsMatrixLinearExistsPred102 → IsMatrixLinearEqPred1996
def IsMatrixLinearEqPred1238 : Prop := IsMatrixLinearEqPred1996 → IsMatrixLinearExistsPred346
def IsArtinGaloisExistsPred328 : Prop := ∀ D₀ D ι D' ι' N X N' X', IsPolynomialRingsNeZeroPred D₀ → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D ι N X → IsMatrixPrimeNormExistsPred4 D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, IsMvpolyPolyIdealMemPred8 D D' g ∧ g * submoduleMatrixMatrixDef_2 ι = submoduleMatrixMatrixDef_2 ι' ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∃ ω' ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D'), g * artin_galois_iff_lem_86 ω = ω' * g
def IsLinIndepExistsPred12 : Prop := ∀ D₀, IsPolynomialRingsNeZeroPred D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
  (∀ i, D.ArtinGaloisNs1316 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * deriv_eq_zero_lem D + 1)
def IsMatrixLinearEqPred1068 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsPolynomialRingsNeZeroPred40 → IsArtinGaloisExistsPred328 → IsMatrixLinearExistsPred208 → IsMatrixExistsPred16 → WittSubspaceNs386 → MatrixLinearSpanNs2 → TensorLiouvilleNs22 → IsLinIndepExistsPred12
def IsPolynomialRingsEventuallyPred20 : Prop := ∀ (D : PolynomialRingsNs280) M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.ArtinGaloisNs1316 M w (z · i)) →
  (∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (deriv_eq_zero_lem D + 1)) (Fin r) ℂ |
    CoreArithmeticNs146 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def IsMatrixLinearEqPred954 : Prop := IsConvexMeasureEqPred2 → IsTensorLiouvilleExistsPred30 → IsPolynomialRingsEventuallyPred20 → IsMvpolyPolyAbsExistsPred4 → IsLinIndepExistsPred12 → E.CardStruct → IsCardExistsPred108
def IsCompactEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.ArtinGaloisNs1316 M w (z · i)) → ComplexAnalyticNs18 D β →
  D.ArtinGaloisNs1316 M (w * (deriv_eq_zero_lem D + 1) + 1) (deriv_dvd_lem D β fun x => z x ∘ J) ∧ AbelianHeightsNs314 D (w * (deriv_eq_zero_lem D + 1) + 1) (deriv_dvd_lem D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K, C ≤ ‖z y‖ * √(matrixMatrixDef_4 D y ^ w)
def IsMatrixLinearEqPred864 : Prop := IsTensorLiouvilleExistsPred30 → IsPolynomialRingsEventuallyPred20 → IsMvpolyPolyAbsExistsPred4 → IsMatrixLinearExistsPred346 → IsCardExistsPred108 → IsCompactEventuallyPred → ArtinGaloisStruct224

end PureShimura.CoreArithmeticNs3740
