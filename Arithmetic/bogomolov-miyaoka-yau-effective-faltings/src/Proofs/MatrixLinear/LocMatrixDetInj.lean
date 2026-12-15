import Proofs.MatrixLinear.LocPolynomialRingsNs54

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def MatrixDetInjStruct : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def CoreArithmeticNs110 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, convex_measure_le_lem_54 b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, convex_measure_le_lem_54 b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r - artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1)

def SubmoduleStruct56 : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), AbelianHeightsNs22 b ν W →
    AbelianHeightsNs22 b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def MatrixDetSumStruct6 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def SubmoduleMatrixDetStruct4 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), AbelianHeightsNs22 b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def MvpolyPolyCoeffStruct46 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def WittSubspaceNormsNs4 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ core_arithmetic_mem_lem_4 X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.CoreArithmeticNs16 β) ∧ AbelianHeightsNs22 b (IsAbsExistsPred188 X n b) (X.R n 0) ∧
  polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (core_arithmetic_mem_lem_4 X b n) ⊆ core_arithmetic_mem_lem_4 X b n ∧ ∀ n', prods_2 (core_arithmetic_mem_lem_4 X b n) (core_arithmetic_mem_lem_4 X b n') ⊆ core_arithmetic_mem_lem_4 X b (n + n')

def ArtinGaloisNs6 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, IsMatrixLinearExistsPred226 M (S.matrix_linear_eq_lem_3368 β) a ↔ IsMatrixLinearExistsPred226 M β a) ∧ IsMatrixLinearExistsPred226 M β 0 ∧
  (∀ a a', IsMatrixLinearExistsPred226 M β a → IsMatrixLinearExistsPred226 M β a' → IsMatrixLinearExistsPred226 M β (a + a')) ∧ (∀ a ∈ M.CoreArithmeticNs16 β, ∀ a', IsMatrixLinearExistsPred226 M β a' → IsMatrixLinearExistsPred226 M β (a * a')) ∧
  (∀ a, IsMatrixLinearExistsPred226 M β a → a ∈ M.CoreArithmeticNs16 β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.CoreArithmeticNs16 β, c • a ∈ M.CoreArithmeticNs16 β) ∧
  (∀ a ∈ M.CoreArithmeticNs16 β, ∀ a' ∈ M.CoreArithmeticNs16 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.convexMeasureDef_14 → ∀ a ∈ M.CoreArithmeticNs16 β, ∀ a' ∈ M.CoreArithmeticNs16 β, M.red β.1 (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def ArtinGaloisNs2264 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.convexMeasureDef_14, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.CoreArithmeticNs16 β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (IsMatrixLinearExistsPred226 M β a ↔ b (l a) ≤ M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β))

def WittSubspaceNs960 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ h ∈ M.CoreArithmeticNs16 β, ∀ μ : Ω,
  M.v (S.matrix_linear_eq_lem_3368 β).1 h ≤ b μ → ∃ g ∈ M.CoreArithmeticNs16 β, ∃ a ∈ M.CoreArithmeticNs16 β, h = μ • g + M.par β * a

def PolynomialRingsNs448 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β, M.gen X β * X.D a ∈ M.CoreArithmeticNs16 β ∧
  (β ∈ S.convexMeasureDef_14 → IsMatrixLinearExistsPred226 M β (M.gen X β * X.D a))

def IsMatrixLinearMemPred70 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β,
  (β.2.nat_deg_exists_lem (M.red β.1 a) = 1 → MatrixLinearNs1664 β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.convexMeasureDef_14 → β.2.suppSumProdDef 2 (M.red β.1 a) → β.2.suppSumProdDef 2 (M.red β.1 (M.gen X β * X.D a)))

def IsMatrixLinearNeZeroPred26 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (IsAbsExistsPred158 X b), φ ∈ core_arithmetic_mem_lem_4 X b 15 ∧ ∀ β ∈ S.convexMeasureDef_14, IsMatrixLinearExistsPred226 M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ core_arithmetic_mem_lem_4 X b 7, ∀ a' ∈ core_arithmetic_mem_lem_4 X b 7, ∀ β, (β.2.val (convex_measure_eq_lem_128 X M 7 β a) ≠ 0 → β.2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M 7 β a') = 1 →
    MatrixLinearNs1664 β (convex_measure_eq_lem_128 X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.convexMeasureDef_14 → β.2.suppSumProdDef 2 (convex_measure_eq_lem_128 X M 7 β a') → β.2.suppSumProdDef 2 (convex_measure_eq_lem_128 X M 15 β (a * X.D a' - a' * X.D a)))

def MatrixLinearStruct370 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (E : Finset S.CoreArithmeticNs3758) (n : ℤ) (l : S.CoreArithmeticNs3758 → L), S.IsMatrixLinearIffPred42 →
  E ⊆ S.coreArithmeticDef_324 → (∀ β ∈ E, S.log_eventually_lem_8 β ∉ E) → 2 ≤ n → ∃ y ∈ S.CoreArithmeticStepNs2 n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def MatrixLinearStruct244 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (γ : S.CoreArithmeticNs3758) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.convexMeasureDef_14 → ∃ y ∈ S.CoreArithmeticStepNs2 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.CoreArithmeticStepNs2 n 0, γ.2.nat_deg_exists_lem (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.convexMeasureDef_14, β ≠ γ → β.2.suppSumProdDef 2 (y β.1 * S.gen β ^ n))

def MatrixLinearStruct68 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (γ : S.CoreArithmeticNs3758) (n : ℤ), S.IsMatrixLinearIffPred42 → 3 ≤ n →
  ∃ y ∈ S.CoreArithmeticStepNs2 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def ArtinGaloisNs2124 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.CoreArithmeticNs3758, ∃ s ∈ core_arithmetic_mem_lem_4 X b n, γ.2.val (convex_measure_eq_lem_128 X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.coreArithmeticDef_324, (∀ β ∈ E, S.log_eventually_lem_8 β ∉ E) → ∀ l : S.CoreArithmeticNs3758 → L, ∃ s ∈ core_arithmetic_mem_lem_4 X b n,
    ∀ β ∈ E, β.2.val (convex_measure_eq_lem_128 X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.CoreArithmeticNs3758, 0 < S.d γ.1 → ∃ s ∈ core_arithmetic_mem_lem_4 X b n, γ.2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M n γ s) = 1 ∧
    ∀ β ∈ S.convexMeasureDef_14, β ≠ γ → β.2.suppSumProdDef 2 (convex_measure_eq_lem_128 X M n β s))

def PolynomialRingsNs34 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ n ≥ 2, ∀ E, MatrixLinearNs2836 S E → ∀ β ∈ E,
  ∃ g ∈ core_arithmetic_mem_lem_4 X b n, ∀ β' ∈ E, IsMatrixLinearExistsPred226 M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def IsMatrixLinearExistsPred134 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.convexMeasureDef_14, matrixLinearDef_900 (b μ) < M.mvpolyPolySuppDef β) → ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (T : Set S'.ι),
    CoreArithmeticNs2878 b M' ∧ CoreArithmeticNs1322 M' T (matrixLinearDef_900 (b μ))

def MatrixLinearStruct358 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S)
  (M' : ComplexAnalyticNs64 Ω F S') (e : M'.CoreArithmeticNs40 M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.matrix_linear_eq_lem_3368 β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.convexMeasureDef_14 ↔ e.up β ∈ S.convexMeasureDef_14) ∧ ∀ i, S'.d i = S.d (e.ι i)

def IsMatrixLinearExistsPred446 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → CoreArithmeticNs1322 M T (matrixLinearDef_900 (b μ)) →
  ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (E : Finset S'.CoreArithmeticNs3758), CoreArithmeticNs2878 b M' ∧ CombinatoricsGraphNs1036 b M' E μ

def CoreArithmeticNs1004 : Prop := IsCoreArithmeticPropPred44 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus Ω F → ∀ η > (0 : ℝ),
  ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) (E : Finset S.CoreArithmeticNs3758) (μ : Ω), IsModel X b M ∧ CombinatoricsGraphNs1036 b M E μ ∧ matrixLinearDef_900 (b μ) ≤ η

def IsMatrixLinearIffPred46 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.CoreArithmeticNs3758) (c : S.CoreArithmeticNs3758 → Ω) (C : E → CutOutInWeight L Ω F)
  (I : S.CoreArithmeticNs1380 C) sp p, S.IsAbsMemPred20 E → (∀ e : E, ConvexMeasureNs98 b M e.1 (c e.1) (C e)) → CoreArithmeticStruct254 M I sp p → CoreArithmeticNs2878 b (M.matrix_linear_eq_lem_220 I sp p) →
    (∀ β, (M.matrix_linear_eq_lem_220 I sp p).gen X (S.core_arithmetic_eq_lem_15082 C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.CoreArithmeticNs16 e.1,
      IsMatrixLinearExistsPred226 (M.matrix_linear_eq_lem_220 I sp p) (S.core_arithmetic_eq_lem_15082 C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ IsMatrixLinearExistsPred226 M e.1 (a - algebraMap Ω F e₀)

def IsMatrixLinearNeZeroPred16 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.CoreArithmeticNs3758) (c : S.CoreArithmeticNs3758 → Ω) (C : E → CutOutInWeight L Ω F)
  (I : S.CoreArithmeticNs1380 C) sp p, S.IsAbsMemPred20 E → (∀ e : E, ConvexMeasureNs98 b M e.1 (c e.1) (C e)) → CoreArithmeticStruct254 M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.CoreArithmeticNs16 e.1 → e.1.2.val (convex_measure_eq_lem_128 X M n e.1 s) ≠ 0 →
      (S.coreArithmeticDef_18 C e l).2.val (convex_measure_eq_lem_128 X (M.matrix_linear_eq_lem_220 I sp p) n (S.coreArithmeticDef_18 C e l) s) ≠ 0

def IsMatrixLinearIffPred8 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.CoreArithmeticNs3758) (c : S.CoreArithmeticNs3758 → Ω), CoreArithmeticStruct400 X b M P →
  S.IsAbsMemPred20 P → (∀ β ∈ P, M.CoreArithmeticNs2922 b β (c β)) → ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (P' : Finset S'.CoreArithmeticNs3758),
    CoreArithmeticStruct400 X b M' P' ∧ ∀ φ, φ ∈ IsAbsExistsPred282 X b M' P' ↔ φ ∈ core_arithmetic_mem_lem_4 X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ IsMatrixLinearExistsPred226 M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def IsMatrixLinearLtPred6 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, M.mvpolyPolySuppDef (S.log_eventually_lem_8 β) < M.mvpolyPolySuppDef β →
  ∀ k, ∀ t ∈ core_arithmetic_mem_lem_4 X b k, IsMatrixLinearExistsPred226 M β (t * M.gen X β ^ k) → (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M k (S.log_eventually_lem_8 β) t) = 1 →
    ∀ γ : S.CoreArithmeticNs3758, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 →
      M.idealIdealDef Ω γ (t * M.gen X γ ^ k) = if γ = S.matrix_linear_eq_lem_3368 β then 1 else if γ = S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) then -1 else 0

def IsMatrixLinearExistsPred266 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, M.mvpolyPolySuppDef (S.log_eventually_lem_8 β) < M.mvpolyPolySuppDef β →
  ∀ k, ∀ t ∈ core_arithmetic_mem_lem_4 X b k, IsMatrixLinearExistsPred226 M β (t * M.gen X β ^ k) → (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M k (S.log_eventually_lem_8 β) t) = 1 →
    ∀ μ : Ω, M.mvpolyPolySuppDef (S.log_eventually_lem_8 β) = matrixLinearDef_900 (b μ) →
      (∀ γ : S.CoreArithmeticNs3758, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 → γ ≠ S.matrix_linear_eq_lem_3368 β → ∃ u ∈ M.CoreArithmeticNs16 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.CoreArithmeticNs16 β, ∃ g ∈ M.CoreArithmeticNs16 β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * μ • g

def IsMatrixLinearExistsPred34 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ Z : Finset S.CoreArithmeticNs3758, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (IsAbsExistsPred158 X b), (∀ γ ∈ Z, MatrixLinearNs1664 γ (convex_measure_eq_lem_128 X M 15 γ s)) ∧ ∀ β ∈ S.convexMeasureDef_14, β ∉ Z → β.2.suppSumProdDef 2 (convex_measure_eq_lem_128 X M 15 β s)

def WittSubspaceNs224 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ E ⊆ S.coreArithmeticDef_324,
  ∃ s ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (IsAbsExistsPred158 X b), ∃ t ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (IsAbsExistsPred158 X b), MatrixLinearStruct222 X b M E 15 s t

def IsMvpolyPolyMatrixExistsPred : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, CombinatoricsGraphNs1036 b M E μ → MatrixLinearStruct222 X b M E k s t →
  ∀ γ, ∀ a ∈ M.CoreArithmeticNs16 γ, (γ ∈ E ∨ S.matrix_linear_eq_lem_3368 γ ∈ E → IsMatrixLinearExistsPred226 M γ a) → CoreArithmeticNs3540 X M γ k s t (μ • a)

def IsMatrixLinearExistsPred166 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ k n, k + 2 ≤ n → ∀ s ∈ core_arithmetic_mem_lem_4 X b k,
  ∀ t ∈ core_arithmetic_mem_lem_4 X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.convexMeasureDef_14, CoreArithmeticNs3540 X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, CoreArithmeticNs3540 X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ core_arithmetic_mem_lem_4 X b n, ∃ v ∈ core_arithmetic_mem_lem_4 X b n, μ • f = s * u + t * v

def Span : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, CombinatoricsGraphNs1036 b M E μ → ∀ f ∈ core_arithmetic_mem_lem_4 X b 32,
  (∀ β ∈ E, IsMatrixLinearExistsPred226 M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (prods_2 (IsAbsExistsPred158 X b) (core_arithmetic_mem_lem_4 X b 17))

def IsMatrixLinearExistsPred110 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ E, MatrixLinearNs2836 S E → ∀ A ⊆ core_arithmetic_mem_lem_4 X b 2,
  ∀ φ ∈ core_arithmetic_mem_lem_4 X b 2, (∀ β ∈ E, ∃ a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A, IsMatrixLinearExistsPred226 M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ core_arithmetic_mem_lem_4 X b 30,
    ∃ f ∈ core_arithmetic_mem_lem_4 X b 32, (∀ β ∈ E, IsMatrixLinearExistsPred226 M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (prods_2 A (core_arithmetic_mem_lem_4 X b 30))

def FinrankStruct2 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, CombinatoricsGraphNs1036 b M E μ → ∀ A ⊆ core_arithmetic_mem_lem_4 X b 2, A.Finite →
  ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (P : Finset S'.CoreArithmeticNs3758), CoreArithmeticStruct400 X b M' P ∧ A ⊆ IsAbsExistsPred282 X b M' P ∧
    ∀ φ ∈ IsAbsExistsPred282 X b M' P, ∀ β ∈ E, ∃ a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A, IsMatrixLinearExistsPred226 M β ((μ • φ - a) * M.gen X β ^ 2)

def CoreArithmeticNs3442 : Prop := IsCoreArithmeticPropPred44 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus Ω F → ∀ A ⊆ core_arithmetic_mem_lem_4 X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758) (μ : Ω), CoreArithmeticStruct400 X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ matrixLinearDef_900 (b μ) ≤ η ∧
    A ⊆ IsAbsExistsPred282 X b M P ∧ ∀ φ ∈ IsAbsExistsPred282 X b M P, ∀ g ∈ core_arithmetic_mem_lem_4 X b 30,
      μ • (φ * g) ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (prods_2 (IsAbsExistsPred158 X b) (core_arithmetic_mem_lem_4 X b 17) ∪ prods_2 A (core_arithmetic_mem_lem_4 X b 30))

def IsMatrixLinearIffPred38 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.convexMeasureDef_14,
  AbelianHeightsNs22 b (expDef_2 b (IsAbsExistsPred282 X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, expDef_2 b (IsAbsExistsPred282 X b M P) q ≤ 1 ↔ q ∈ IsAbsExistsPred282 X b M P

def IsSumNeZeroPred : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, CoreArithmeticStruct400 X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ IsAbsExistsPred282 X b M P) →
    (∀ q ∈ core_arithmetic_mem_lem_4 X b 2, κ • q ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range G)) → ∑ β ∈ P, M.mvpolyPolySuppDef β ≤ n * matrixLinearDef_900 (b κ) + ∑ j, matrixLinearDef_900 (b (c j))

def IsExpLePred10 : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758) (θ : ℝ), 0 ≤ θ → CoreArithmeticStruct400 X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) → (∀ η ∈ IsAbsExistsPred282 X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (expDef_2 β (IsAbsExistsPred282 X β M P)) (expDef_2 β (IsAbsExistsPred282 X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r - artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1

def CoreArithmeticNs3364 : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → MatrixLinearExpansionNs (matrix_linear_le_lem_4 β) X b w e δ →
    (∀ j, κ • e j ∈ core_arithmetic_mem_lem_4 X β w) ∧ ∀ q ∈ core_arithmetic_mem_lem_4 X β w, κ • q ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 β) (.range e)

def IsSumIffPred : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ core_arithmetic_mem_lem_4 X b w) ∧
    ∀ f ∈ core_arithmetic_mem_lem_4 X b w, κ • f ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range (G w))) → prods_2 (core_arithmetic_mem_lem_4 X b 2) (core_arithmetic_mem_lem_4 X b 30) ⊆ core_arithmetic_mem_lem_4 X b 32 →
  φ ∈ core_arithmetic_mem_lem_4 X b 2 → (∀ f ∈ core_arithmetic_mem_lem_4 X b 30, μ • (φ * f) ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (prods_2 (IsAbsExistsPred158 X b) (core_arithmetic_mem_lem_4 X b 17) ∪
    prods_2 (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (core_arithmetic_mem_lem_4 X b 30))) →
      (μ * κ ^ 4) • φ ∈ artin_galois_prop_of_mvpoly_poly_lem_6 (matrix_linear_le_lem_4 b) X 7 17 G q ν

def MatrixLinearNs2670 : Prop := MatrixDetInjStruct
def MatrixLinearNs884 : Prop := MatrixDetExpStruct → MatrixDetInjStruct → CoreArithmeticNs110
def MatrixLinearNs2218 : Prop := DegStruct10 → SubmoduleStruct56
def IsMatrixLinearEqPred938 : Prop := MatrixDetSumStruct6
def MatrixLinearNs2592 : Prop := DegStruct10 → SubmoduleStruct56 → MatrixDetSumStruct6 → SubmoduleMatrixDetStruct4
def IsArtinGaloisEqPred670 : Prop := MvpolyPolyCoeffStruct46
def IsMatrixLinearEqPred1462 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4
def IsMatrixLinearEqPred256 : Prop := PolynomialRingsNs54 → ArtinGaloisNs6
def IsMatrixLinearEqPred1066 : Prop := PolynomialRingsNs54 → ArtinGaloisNs6 → ArtinGaloisNs2264
def IsMatrixLinearEqPred226 : Prop := PolynomialRingsNs54 → ArtinGaloisNs6 → WittSubspaceNs960
def IsMatrixLinearEqPred1216 : Prop := PolynomialRingsNs54 → ArtinGaloisNs6 → PolynomialRingsNs448
def IsMatrixLinearEqPred1834 : Prop := PolynomialRingsNs54 → IsMatrixLinearMemPred70
def IsMatrixLinearEqPred132 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → PolynomialRingsNs448 → IsMatrixLinearMemPred70 → IsMatrixLinearNeZeroPred26
def CombinatoricsGraphNs586 : Prop := PolynomialRingsNs54 → MatrixLinearStruct370
def MatrixLinearNs1416 : Prop := PolynomialRingsNs54 → MatrixLinearStruct244
def IsMatrixLinearEqPred852 : Prop := PolynomialRingsNs54 → MatrixLinearStruct370 → MatrixLinearStruct244 → MatrixLinearStruct68
def IsMatrixLinearEqPred1228 : Prop := PolynomialRingsNs54 → MatrixLinearStruct370 → MatrixLinearStruct244 → MatrixLinearStruct68 → ArtinGaloisNs2124
def IsArtinGaloisExistsPred212 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → ArtinGaloisNs2264 → ArtinGaloisNs2124 → PolynomialRingsNs34
def IsMatrixLinearEqPred772 : Prop := PolynomialRingsNs54 → IsMatrixLinearExistsPred134
def IsMatrixLinearEqPred1092 : Prop := CoreArithmeticStruct422 → MatrixLinearStruct358
def IsMatrixLinearEqPred1924 : Prop := PolynomialRingsNs54 → MatrixLinearStruct358 → IsMatrixLinearExistsPred446
def IsMatrixLinearEqPred1182 : Prop := PolynomialRingsNs54 → IsMatrixLinearExistsPred134 → IsMatrixLinearExistsPred446 → CoreArithmeticNs1004
def IsMatrixLinearEqPred1486 : Prop := PolynomialRingsNs54 → ArtinGaloisNs6 → ArtinGaloisNs2264 → IsMatrixLinearIffPred46
def IsMatrixLinearEqPred452 : Prop := PolynomialRingsNs54 → IsMatrixLinearNeZeroPred16
def IsMatrixLinearEqPred240 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → IsMatrixLinearIffPred46 → IsMatrixLinearNeZeroPred16 → IsMatrixLinearIffPred8
def IsMatrixLinearEqPred1304 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → IsMatrixLinearLtPred6
def IsMatrixLinearEqPred1388 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → WittSubspaceNs960 → IsMatrixLinearLtPred6 → IsMatrixLinearExistsPred266
def CoreArithmeticNs2968 : Prop := PolynomialRingsNs54 → MvpolyPolyCoeffStruct46 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → IsMatrixLinearNeZeroPred26 → ArtinGaloisNs2124 → IsMatrixLinearExistsPred34
def IsArtinGaloisEqPred716 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → IsMatrixLinearNeZeroPred26 → IsMatrixLinearExistsPred34 → WittSubspaceNs224
def IsMatrixLinearEqPred1786 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → IsMatrixLinearExistsPred266 → IsMvpolyPolyMatrixExistsPred
def IsMatrixLinearEqPred1348 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → IsMatrixLinearExistsPred166
def IsPolynomialRingsEqPred952 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → WittSubspaceNs224 → IsMvpolyPolyMatrixExistsPred → IsMatrixLinearExistsPred166 → Span
def IsMatrixLinearEqPred1188 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → ArtinGaloisNs2264 → PolynomialRingsNs34 → IsMatrixLinearExistsPred110
def IsArtinGaloisEqPred1858 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → ArtinGaloisNs6 → ArtinGaloisNs2264 → ArtinGaloisNs2124 → IsMatrixLinearIffPred8 → FinrankStruct2
def IsMatrixLinearEqPred180 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → CoreArithmeticNs1004 → Span → IsMatrixLinearExistsPred110 → FinrankStruct2 → CoreArithmeticNs3442
def IsMatrixLinearEqPred80 : Prop := PolynomialRingsNs54 → SubmoduleStruct56 → WittSubspaceNormsNs4 → ArtinGaloisNs2264 → IsMatrixLinearIffPred38
def MatrixLinearNs1418 : Prop := PolynomialRingsNs54 → MatrixDetInjStruct → WittSubspaceNormsNs4 → ArtinGaloisNs2264 → IsSumNeZeroPred
def IsMatrixLinearEqPred622 : Prop := PolynomialRingsNs54 → IsArtinGaloisLtPred68
def IsMatrixLinearEqPred1666 : Prop := PolynomialRingsNs54 → CoreArithmeticNs110 → SubmoduleMatrixDetStruct4 → IsMatrixLinearIffPred38 → IsArtinGaloisLtPred68 → IsExpLePred10
def IsSchemesCurvesEqPred110 : Prop := PolynomialRingsNs54 → IsArtinGaloisLtPred68 → CoreArithmeticNs3364
def CoreArithmeticNs720 : Prop := IsSumIffPred
def IsMatrixLinearEqPred270 : Prop := PolynomialRingsNs54 → ArtinGaloisNs2124 → IsArtinGaloisLtPred68 → IsExpLePred10 → IsArtinGaloisMemPred26
def IsMatrixLinearEqPred1380 : Prop := PolynomialRingsNs54 → WittSubspaceNormsNs4 → CoreArithmeticNs3442 → IsSumNeZeroPred → IsExpLePred10 → CoreArithmeticNs3364 → IsSumIffPred → IsArtinGaloisExistsPred94

end Arithmetic2.Parshin.Loc
