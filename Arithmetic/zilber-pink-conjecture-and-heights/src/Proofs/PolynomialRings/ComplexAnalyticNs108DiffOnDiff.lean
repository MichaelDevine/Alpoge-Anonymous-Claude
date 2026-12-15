import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearExists
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsDiffOnDiffCardEqZeroPred : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def IsDiffCardNormEqZeroPred : Prop := ∀ (g k n : ℕ) (a b : MatrixLinearNs2678 g) (f : complexAnalyticDef_90 g → ℂ) (M : ℝ) (Z : Finset ℂ), a.IsAnalyticLtPred → Differentiable ℂ f →
  CoreArithmeticNs908 MatrixLinearNs42 k a b → (∀ w ∈ ArtinGaloisNs2080 g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def IsPolynomialRingsEqPred10 : Prop := IsNormMemPred2 → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs → IsDiffOnDiffCardEqZeroPred → IsDiffCardNormEqZeroPred
def polynomialRingsDef_288 {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def IsPolynomialRingsExistsPred312 : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → polynomialRingsDef_288 a = polynomialRingsDef_288 a * (r₀ • 1 + r₁ • b) * polynomialRingsDef_288 b
def IsDiffExistsPred6 : Prop := ∀ g, ∃ c : ℕ, ∀ y : PlacedSiteTensor g ℝ, ∃ F : complexAnalyticDef_90 g → PlacedSiteTensor g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ ArtinGaloisNs2080 g, (complexAnalyticDef_62 (IsAbsExistsPred380 w) (IsAbsExistsPred380 w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → AbelianHeightsNs314 B (IsAbsExistsPred380 w) →
    (AbelianHeightsNs314 μ y → AbelianHeightsNs314 (B ^ c * μ) (F w)) ∧ (AbelianHeightsNs314 μ (F w) → AbelianHeightsNs314 (B ^ c * μ) ((complexAnalyticDef_62 (IsAbsExistsPred380 w) (IsAbsExistsPred380 w) ^ 2) y))
def IsPolynomialRingsEqPred764 : Prop := coefficientNorm → IsComplexAnalyticExistsPred14 → IsMatrixLinearEqPred1402 → IsPolynomialRingsExistsPred312 → IsDiffExistsPred6
def IsExpCardExistsPred : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y Z : ℝ),
  ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (τ₀ false)) → Y ≤ Z → ∃ (v : PlacedSiteTensor g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ AbelianHeightsNs314 (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, IsComplexAnalyticMemPred8 𝔥 (τ false) ∧ MatrixLinearNs80 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def IsPolynomialRingsEqPred496 : Prop := MatrixLinearNs992 → ArtinGaloisNs2432 → IsNormMemPred2 → IsComplexAnalyticExistsPred14 → IsMatrixLinearExistsPred254 → IsExpCardExistsPred
def IsPolynomialRingsExistsPred428 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 (A : Set G) (B η : ℝ) (v : PlacedSiteTensor g ℤ),
  ConvexMeasureNs1988 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → PolynomialRingsNs1658 (ρ false) A B → AbelianHeightsNs314 B v → ∀ τ ∈ 𝒯, AbelianHeightsNs314 B (artinGaloisDef_132 (τ false)) →
  complexAnalyticDef_62 (artinGaloisDef_132 (τ false)) (artinGaloisDef_132 (τ false)) (submoduleDef_244 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, ConvexMeasureNs104 A c γ →
    AbelianHeightsNs314 η ((complexAnalyticDef_62 (artinGaloisDef_132 (arithmeticAction (ρ false γ).1 (τ false))) (artinGaloisDef_132 (arithmeticAction (ρ false γ).1 (τ false))) ^ 2) (submoduleDef_244 v))) →
  ∀ τ' ∈ 𝒯, complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false)) (submoduleDef_244 v) = 0
def IsPolynomialRingsEqPred280 : Prop := coefficientNorm → ArtinGaloisNs94 → LinIndepSubmoduleAbsStruct → IsMatrixLinearEqPred1402 → IsLinIndepExistsPred20 → IsAbsMemPred32 → IsPolynomialRingsExistsPred428
def MatrixLinearNs1840 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ),
  ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), IsComplexAnalyticMemPred8 𝔥 (τ false) ∧
    SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, ArtinGaloisNs1668 𝔥 (τ' false)
def IsPolynomialRingsEqPred1274 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → ConvexMeasureNs386 → ArtinGaloisNs2432 → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs → IsMatrixLinearExistsPred254 → IsDiffCardNormEqZeroPred → IsDiffExistsPred6 → IsExpCardExistsPred → IsPolynomialRingsExistsPred428 → MatrixLinearNs1840
def matrix_linear_eq_lem_120 (α : Bool → IsMultiplicativeSpectrumPoint g) (τ : Bool → ArtinGaloisNs1088 g) : Bool → ArtinGaloisNs1088 g := fun j => arithmeticAction (α j).1 (τ j)
def IsPolynomialRingsExistsPred58 : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → IsMultiplicativeSpectrumPoint g),
    ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → ArtinGaloisNs636 c₀ (fun j => complexAnalyticDef_72 (α j) (ρ j)) (matrix_linear_eq_lem_120 α '' 𝒯) A (a.map (complexAnalyticDef_36 (α false))) (matrix_linear_eq_lem_120 α τ₀) (Y + 1)) ∧
  ∀ (α : IsMultiplicativeSpectrumPoint g), ∀ τ ∈ absDef_314 g, (∀ Y, ConvexMeasurePermNs (arithmeticAction α.1 τ) Y → ConvexMeasurePermNs τ Y) ∧
    ∀ 𝔥, IsComplexAnalyticMemPred8 𝔥 τ → ∃ h_step_hyp_41076, CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔥 h_step_hyp_41076 ∧ IsComplexAnalyticMemPred8 h_step_hyp_41076 (arithmeticAction α.1 τ)
def IsPolynomialRingsEqPred202 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → ArtinGaloisNs94 → PolynomialRingsNs2336 → AnalyticZeroFree → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs → IsMatrixLinearEqPred1402 → IsPolynomialRingsExistsPred58
def IsExpExistsPred8 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ) (α κ : IsMultiplicativeSpectrumPoint g) b 𝔥 N v
  (K : ℕ), ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (arithmeticAction α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsComplexAnalyticMemPred8 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ absDef_314 g → (fun j => cond j (arithmeticAction κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (arithmeticAction κ.1 b) → s true ≠ arithmeticAction κ.1 (s false) →
  ConvexMeasurePermNs (s false) (Y ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 →
    ∀ v' : PlacedSiteTensor g ℤ, ArtinGaloisClosureNs K c fun γ =>
      CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹))
def IsPolynomialRingsEqPred258 : Prop := ArtinGaloisNs94 → ArtinGaloisNs2432 → IsComplexAnalyticExistsPred14 → IsMatrixLinearEqPred1402 → IsLinIndepExistsPred20 → IsMatrixLinearExistsPred254 → IsPolynomialRingsIffPred → IsAbsMemPred32 → ArtinGaloisNs1956 → IsPolynomialRingsEqPred1350 → MatrixLinearNs1840 → IsPolynomialRingsExistsPred58 → IsExpExistsPred8
def IsExpExistsPred2 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ) (α : IsMultiplicativeSpectrumPoint g) (T : G) 𝔥 N v
  (K : ℕ), ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (arithmeticAction α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsComplexAnalyticMemPred8 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (arithmeticAction (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PolynomialRingsNs660 ((ρ false T).1 - 1) →
  ConvexMeasurePermNs (s false) (Y ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 →
    ArtinGaloisClosureNs K c fun γ => CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1))
def IsPolynomialRingsEqPred598 : Prop := ArtinGaloisNs94 → ArtinGaloisNs2432 → IsComplexAnalyticExistsPred14 → IsMatrixLinearEqPred1402 → IsLinIndepExistsPred20 → IsMatrixLinearExistsPred254 → IsPolynomialRingsIffPred → ArtinGaloisNs2232 → IsPolynomialRingsEqPred1350 → MatrixLinearNs1840 → IsPolynomialRingsExistsPred58 → IsExpExistsPred2
def IsPolynomialRingsEqPred1378 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → IsComplexAnalyticExistsPred12 → IsMvpolyPolyExistsPred34 → IsExpExistsPred8 → IsExpExistsPred2 → IsMvpolyPolyIdealExistsPred162

theorem polynomial_rings_prop_lem_704 (mvpolyPolyDef_950 : MatrixLinearNs1428.ConvexMeasureNs1344) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (val_fld_4472 : MatrixLinearNs1428.MvpolyPolyAbsStruct10) (core_arithmetic_eq_lem_7086 : MatrixLinearNs1428.MatrixZmodStruct) (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (analytic_eq_lem_38 : MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2)
    (h_step_hyp_45246 : IsComplexAnalyticExistsPred12) (lin_indep_exists_lem : IsMvpolyPolyMemPred) (abs_sum_eq_lem_10 : AnalyticZeroFree) (matrix_linear_eq_lem_2406 : IsNormMemPred2) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (ch : PolynomialRingsMapsNs)
    (uniq : IsMvpolyPolyContMemPred) (lift : IsPolynomialRingsEqPred164) (hl : CombinatoricsGraphNs332) (push : IsDerivBijExistsPred2) (move : IsComplexAnalyticEqPred108) (matrix_linear_eq_lem_10600 : IsMatrixLinearEqPred1560) (root : IsPolyDiffExistsPred)
    (h_step_hyp_28986 : IsComplexAnalyticEqPred142) (h_step_hyp_27110 : MvpolyPolyAbsStruct36) (h_step_hyp_16652 : IsComplexAnalyticEqPred282) (matrixLinearDef_1552 : IsComplexAnalyticEqPred56) (artin_galois_exists_lem_240 : IsLogNcardNormLePred) (two : IsComplexAnalyticEqPred66) (matrix_linear_le_lem_2338 : IsPolynomialRingsEqPred986) (complex_analytic_mem_lem_96 : IsComplexAnalyticEqPred154)
    (short : IsComplexAnalyticEqPred296) (polynomial_rings_eq_lem_5864 : IsComplexAnalyticEqPred138) (threeSiteGhzOrWittVar : MatrixStruct62) (convex_measure_exists_lem_240 : IsComplexAnalyticEqPred306) (prod_eq_lem_506 : IsComplexAnalyticEqPred128) (matrix_linear_le_of_matrix_lem_2 : IsComplexAnalyticEqPred74) (sum_ne_zero_of_abs_lem : IsComplexAnalyticEqPred26)
    (sep : IsPolyCoeffNatDegNeZeroPred8) (res : CoreArithmeticNs1856) (mvpoly_poly_exp_ne_zero_lem : MvpolyPolyExpStruct8) (ind : ComplexAnalyticStruct) (bp : IsComplexAnalyticEqPred118) (complex_analytic_eq_lem_560 : IsComplexAnalyticEqPred32) : IsMvpolyPolyExistsPred34 :=
  have _ := mvpolyPolyDef_950
  have mvpolyPolyDef_182 := move hl push
  complex_analytic_eq_lem_560 core_arithmetic_eq_lem_9840 prop_fld_68 core_arithmetic_eq_lem_7086 abs_sum_eq_lem_10 (matrixLinearDef_1552 prop_fld_68 complex_analytic_eq_lem_944 (h_step_hyp_28986 val_fld_4472 matrix_linear_eq_lem_10600 root mvpolyPolyDef_182) h_step_hyp_27110 (h_step_hyp_16652 hl matrix_linear_eq_lem_10600))
    (short core_arithmetic_eq_lem_9840 complex_analytic_eq_lem_944 abs_sum_eq_lem_10 mvpolyPolyDef_182 (two abs_sum_eq_lem_10 artin_galois_exists_lem_240) (matrix_linear_le_lem_2338 abs_sum_eq_lem_10) (complex_analytic_mem_lem_96 core_arithmetic_eq_lem_9840 prop_fld_68 uniq (lift analytic_eq_lem_38))) matrix_linear_le_lem_506 ch
    (prod_eq_lem_506 core_arithmetic_eq_lem_9840 prop_fld_68 matrix_linear_le_lem_506 (polynomial_rings_eq_lem_5864 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506) threeSiteGhzOrWittVar (convex_measure_exists_lem_240 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506)) (matrix_linear_le_of_matrix_lem_2 core_arithmetic_eq_lem_9840 prop_fld_68 analytic_eq_lem_38 uniq) (sum_ne_zero_of_abs_lem core_arithmetic_eq_lem_9840 prop_fld_68 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506) ind
    (bp matrix_linear_eq_lem_10600 sep res mvpoly_poly_exp_ne_zero_lem) h_step_hyp_45246 lin_indep_exists_lem

theorem polynomial_rings_prop_lem_1722 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (polyIdealPrimeDef : CardStruct106)
    (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (h_step_hyp_45246 : IsComplexAnalyticExistsPred12) (complex_analytic_eq_lem_560 : IsMvpolyPolyExistsPred34) (abs_sum_eq_lem_10 : AnalyticZeroFree) (matrix_linear_eq_lem_2406 : IsNormMemPred2) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (ch : PolynomialRingsMapsNs)
    (mvpoly_poly_eq_lem_1530 : MvpolyPolyCardStruct44) (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : MatrixLinearStruct284) (pos : IsMatrixLinearEqPred420) (gram : LinIndepSubmoduleAbsStruct) (gp : IsMatrixLinearEqPred1732) (t1 : IsMatrixLinearEqPred1402) (artin_galois_le_of_submodule_sum_lem : IsMatrixLinearEqPred576) (polynomial_rings_prop_of_mvpoly_poly_lem_702 : LinIndepSubmoduleMatrixStruct4)
    (t2 : IsMatrixLinearEqPred1796) (matrix_linear_le_lem_2088 : IsMatrixLinearEqPred812) (matrix_linear_eq_lem_8946 : IsMatrixLinearEqPred1386) (cont_abs_mem_lem_2 : IsMatrixLinearEqPred902) (r1 : IsMatrixLinearEqPred698) (r2 : IsMatrixLinearEqPred1678) (en : IsMatrixLinearEqPred136) (prod_eq_of_matrix_sum_lem : IsDiffOnDiffCardEqZeroPred)
    (prop : IsPolynomialRingsEqPred10) (ops : IsPolynomialRingsExistsPred312) (sum_exists_lem_330 : IsPolynomialRingsEqPred764) (polynomial_rings_eq_lem_410 : IsPolynomialRingsEqPred496) (matrix_linear_eq_lem_6368 : IsPolynomialRingsEqPred280) (mvpolyPolySuppDef_90 : IsPolynomialRingsEqPred1274) (complex_analytic_eq_lem_318 : IsPolynomialRingsEqPred202)
    (core_arithmetic_eq_lem_7168 : IsPolynomialRingsEqPred258) (core_arithmetic_eq_lem_18438 : IsPolynomialRingsEqPred598) (polynomial_rings_eq_lem_2166 : IsPolynomialRingsEqPred1378) : IsMvpolyPolyIdealExistsPred162 :=
  have s := artin_galois_le_of_submodule_sum_lem t1
  have h_eq_hyp_7284 := t2 l1 t1
  have h_eq_hyp_6612 := matrix_linear_le_lem_2088 l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 t1 h_eq_hyp_7284
  have cg := matrix_linear_eq_lem_8946 polynomial_rings_prop_of_mvpoly_poly_lem_702 h_eq_hyp_7284 h_eq_hyp_6612
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := cont_abs_mem_lem_2 l1 sqrtNormIntegralDef t1
  have core_arithmetic_exists_lem_404 := gp (pos mvpoly_poly_eq_lem_1530 complex_analytic_eq_zero_of_mvpoly_poly_lem_12) gram
  have e := en l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 val_fld_5530 complex_analytic_eq_lem_634 polyIdealPrimeDef
  have n := mvpolyPolySuppDef_90 core_arithmetic_eq_lem_9840 core_arithmetic_le_lem_2090 val_fld_5530 matrix_linear_le_lem_506 ch h_eq_hyp_6612 (prop matrix_linear_eq_lem_2406 matrix_linear_le_lem_506 ch prod_eq_of_matrix_sum_lem) (sum_exists_lem_330 l1 matrix_linear_le_lem_506 t1 ops) (polynomial_rings_eq_lem_410 core_arithmetic_le_lem_6338 val_fld_5530 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506 h_eq_hyp_6612)
    (matrix_linear_eq_lem_6368 l1 sqrtNormIntegralDef gram t1 s linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
  have m := complex_analytic_eq_lem_318 core_arithmetic_eq_lem_9840 prop_fld_68 sqrtNormIntegralDef complex_analytic_eq_lem_634 abs_sum_eq_lem_10 matrix_linear_le_lem_506 ch t1
  polynomial_rings_eq_lem_2166 core_arithmetic_eq_lem_9840 h_step_hyp_45246 complex_analytic_eq_lem_560 (core_arithmetic_eq_lem_7168 sqrtNormIntegralDef val_fld_5530 matrix_linear_le_lem_506 t1 s h_eq_hyp_6612 core_arithmetic_exists_lem_404 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (r1 l1 t1 s h_eq_hyp_6612 cg linear_recurrence_eq_zero_of_submodule_matrix_lem_4) e n m)
    (core_arithmetic_eq_lem_18438 sqrtNormIntegralDef val_fld_5530 matrix_linear_le_lem_506 t1 s h_eq_hyp_6612 core_arithmetic_exists_lem_404 (r2 l1 t1 s h_eq_hyp_6612 cg) e n m)
end MatrixLinearNs2372.ComplexAnalyticNs108
