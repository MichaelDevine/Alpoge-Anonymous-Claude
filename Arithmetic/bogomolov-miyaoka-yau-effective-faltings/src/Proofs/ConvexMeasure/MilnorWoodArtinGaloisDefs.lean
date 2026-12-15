import Proofs.ConvexMeasure.MilnorWoodMvpolyPolyDeriv

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

def ArtinGaloisDefsNs : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1))
  (a : Space2 (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.IsMvpolyPolyAbsNeZeroPred2 → (U.slice a).Δ ≠ 0 →
  (∀ i, U.ComplexAnalyticNs154 (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).submoduleDef_2 ((U.slice a).convexMeasureDef_24 g c m),
    ∃ F ∈ U.submoduleDef_2 (U.convexMeasureDef_24 g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.mass_2 (fun x => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + matrixNormSumDef a) * (U.slice a).mass_2 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).convexMeasureDef_24 g c m x

def IsNormExistsPred66 : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → (∀ i, U.ComplexAnalyticNs154 (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < cont_measurable_norm_eq_lem g x₀ →
    ∃ F ∈ U.submoduleDef_2 (U.convexMeasureDef_24 g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.abs_le_lem_6 (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.mass_2 (fun x => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + matrixNormSumDef (U.p x₀)) ^ n * cont_measurable_norm_eq_lem g x₀ ^ (-c))

def IsCoreArithmeticPropPred16 {d : ℕ} (E : ℕ → MatrixLinearNs654 (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2)) (L : X → ℝ) (c : ℝ), U.IsMatrixLinearEqPred1430 → U.IsContInjEqZeroPred y → U.MatrixLinearNs48 L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (E j).proj y))) →
    ∃ᶠ l in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 l).degree_2 (IsSuppAbsLePred y) ≤ 2 * (U.poly_eq_lem_2 l).degree_2 L

def PolynomialRingsNs1948 : Prop := ∀ d : ℕ, ∃ E : ℕ → MatrixLinearNs654 (d + 2), IsCoreArithmeticPropPred16 E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def MatrixLinearNs626.polynomial_rings_mem_lem_2 (U : MatrixLinearNs626 X n) (y : X → Space2 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • IsSuppAbsLePred y + (v.2.2 : ℝ) • κ

structure MatrixLinearNs626.WittSubspaceNs614 (U : MatrixLinearNs626 X n) (y : X → Space2 d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.MatrixLinearNs220 (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * matrixLinearDef_20 y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.AbelianHeightsNs8 π e → IsContInjExistsPred y π →
    (U.pull π).matrix_linear_eventually_lem_2 (U.polynomial_rings_mem_lem_2 y κ v ∘ π) ⊆ (U.pull π).core_arithmetic_eq_lem_244 ((κ + U.polynomial_rings_mem_lem_2 y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • U.polynomial_rings_mem_lem_2 y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.ComplexAnalyticNs154 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.polynomial_rings_mem_lem_2 y κ v x + c * U.α x)) ∧
      cont_measurable_norm_eq_lem σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def Positivity : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.IsMatrixLinearEqPred1430 → IsOpen U.Ω → U.IsContInjEqZeroPred y →
    U.Indep (fun i x => y x (b i)) 1 → U.WittSubspaceNs614 y κ → ∀ ε > (0 : ℝ), U.EffectiveForm (κ - IsSuppAbsLePred y + ε • U.α)

structure CoreArithmeticStruct526 : Prop where
  derivDef_60 : Hyperbolic.IsMatrixExistsPred148
  green : Hyperbolic.IsLogNormIntegralMemPred
  coreArithmeticDef_1122 : Hyperbolic.ConvexMeasureNs814
  val_fld_6448 : Hyperbolic.IsConvexMeasureIffPred16
  integralDef_14 : Hyperbolic.ConvexMeasureNs608
  basic : Hyperbolic.IsExpNormSumLePred
  weak : Hyperbolic.IsNormSumIntegralEqZeroPred
  convexMeasureDef_324 : Hyperbolic.IsDiffOnDiffIntegrableExistsPred2

structure CoreArithmeticNs134 : Prop where
  core_arithmetic_eq_lem_13762 : CoreArithmeticStruct526
  deriv_sum_eq_of_analytic_lem : IsMvpolyPolyDerivNeZeroPred
  mass : ConvexMeasureNs414
  cover : CoreArithmeticNs3562
  slice : IsMvpolyPolyMatrixExistsPred160
  line : IsSumFrequentlyPred
  val_fld_2378 : IsDiffOnDiffNormExistsPred14
  matrix_linear_prop_of_norm_lem_16 : IsMvpolyPolyProdExistsPred2
  bernstein : IsMvpolyPolyNormNeZeroPred
  pointwise : IsDerivTotDegNormExistsPred
  val_fld_2340 : IsSubmoduleExistsPred86
  change : IdealCoeffStruct
  val_fld_3178 : IsConvexMeasureExistsPred156
  mvpoly_poly_exists_lem_94 : IsCoreArithmeticEqPred2592
  coreArithmeticDef_324 : ConvexMeasureStruct132
  val_fld_3106 : DiffOnDiffContStruct
  degree : LogNormStruct2
  IsAbsExistsPred204 : IsMvpolyPolySubmoduleEventuallyPred

end Arithmetic2.MilnorWood
