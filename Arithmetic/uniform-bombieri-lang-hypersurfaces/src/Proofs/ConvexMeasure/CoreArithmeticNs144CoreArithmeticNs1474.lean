import Proofs.ConvexMeasure.CoreArithmeticNs144MvpolyPolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4 IsCompactAbsExistsPred)

structure CoreArithmeticNs1474 (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → Space2 n
  sec : Y → Space2 n → Y
  base : Set (Space2 n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace CoreArithmeticNs1474
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : CoreArithmeticNs1474 Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def matrix_linear_prop_of_mvpoly_poly_lem_2 : Set Y := C.p ⁻¹' C.base

def core_arithmetic_prop_of_inj_lem (B : Set (Space2 n)) : CoreArithmeticNs1474 Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def Smooth2 (f : Y → E) : Prop := ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def ComplexAnalyticNs154 (f : Y → ℂ) : Prop := ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def core_arithmetic_eq_of_matrix_lem_476 (φ : Y → ℝ) (x : Y) (v : Space2 n) : ℝ := derivDef_60 (φ ∘ C.sec x) (C.p x) v

def convexMeasureDef_422 (u : Y → ℂ) (x : Y) : Space2 n := deriv_sum_eq_lem_42 (u ∘ C.sec x) (C.p x)

def val_iff_lem_160 (a : Y → Space2 n) (x : Y) : ℂ := sumDef_526 (a ∘ C.sec x) (C.p x)

def AnalyticLogStruct (φ : Y → ℝ) : Prop := C.Smooth2 φ ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ v, 0 ≤ C.core_arithmetic_eq_of_matrix_lem_476 φ x v

def PolynomialRingsNs34 (v : Y → Space2 n) : Prop := ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∃ g : Space2 n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ deriv_sum_eq_lem_42 g ξ = v (C.sec x ξ)

def CoreArithmeticNs3540 (u : Y → ℂ) (v : Y → Space2 n) : Prop := C.Smooth2 u ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, C.convexMeasureDef_422 u x = v x

def IsCompactEqZeroPred (K : Set (Space2 n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, C.p x ∉ K → f x = 0

def lift (O : Set (Space2 n)) (σ : Space2 n → Y) (θ : Space2 n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + matrixNormSumDef (C.p x))

def sumIntegralDef_6 (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η}, g x

variable [TopologicalSpace Y]

def IsDiffOnDiffMemPred (O : Set (Space2 n)) (σ : Space2 n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def CombinatoricsGraphNs2 (O : Set (Space2 n)) {d : ℕ} (σ : Fin d → Space2 n → Y) : Prop :=
  (∀ i, C.IsDiffOnDiffMemPred O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure CoreArithmeticNs3170 : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, (∃ O, C.IsDiffOnDiffMemPred O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → Space2 n → Y), C.CombinatoricsGraphNs2 O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def Closed2 (v : Y → Space2 n) : Prop := ∀ O σ, C.IsDiffOnDiffMemPred O σ → IsIntegralEqPred4 O (v ∘ σ) 0

def IsConvexMeasureEqPred162 (a : Y → Space2 n) (b : Y → ℂ) : Prop := ∀ O σ, C.IsDiffOnDiffMemPred O σ → IsSumIntegralEqPred O (a ∘ σ) (b ∘ σ)

def IsDiffOnDiffEqPred2 (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.IsDiffOnDiffMemPred O σ → DifferentiableOn ℂ (fun η => f (σ (IsCoreArithmeticEqPred10 a η))) (IsCoreArithmeticEqPred10 a ⁻¹' O)

structure ConvexMeasureStruct48 : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.core_arithmetic_prop_of_inj_lem B).CoreArithmeticNs3170
  prop_fld_1800 : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, C.sec x (C.p x) = x
  prop_fld_126 : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  deriv_sum_eq_of_analytic_lem : ∀ O σ, C.IsDiffOnDiffMemPred O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.IsDiffOnDiffMemPred O σ → C.IsDiffOnDiffMemPred O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.Smooth2 f →
    ContinuousOn f C.matrix_linear_prop_of_mvpoly_poly_lem_2 ∧ ∀ O σ, C.IsDiffOnDiffMemPred O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : Space2 n → E), ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  artin_galois_prop_lem_1672 : ∀ f, C.ComplexAnalyticNs154 f → C.Smooth2 f ∧ (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.IsDiffOnDiffMemPred O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (Space2 n)) (σ : Space2 n → Y) (θ : Space2 n → E),
    C.IsDiffOnDiffMemPred O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.Smooth2 (C.lift O σ θ) ∧ C.IsCompactEqZeroPred (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure ContCompactStruct : Prop where
  prop_fld_1678 : ∀ᵐ x ∂C.μ, x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.matrix_linear_prop_of_mvpoly_poly_lem_2 → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → Space2 n → Y), IsOpen O → C.CombinatoricsGraphNs2 O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  integral_eq_lem_290 : ∀ O σ, C.IsDiffOnDiffMemPred O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  deriv_sum_eq_of_analytic_lem : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (Space2 n)) (σ : Space2 n → Y) (g : Y → E),
    C.IsDiffOnDiffMemPred O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.matrix_linear_prop_of_mvpoly_poly_lem_2 → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.IsCompactEqZeroPred K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.core_arithmetic_prop_of_inj_lem W).μ

structure WittSubspaceWeightsNs4 : Prop where
  exact : ∀ v, C.PolynomialRingsNs34 v → C.Smooth2 v ∧ C.Closed2 v
  convexMeasureDef_422 : ∀ u, C.Smooth2 u → C.PolynomialRingsNs34 (C.convexMeasureDef_422 u) ∧ ∀ K, C.IsCompactEqZeroPred K u → C.IsCompactEqZeroPred K (C.convexMeasureDef_422 u)
  val_iff_lem_160 : ∀ a, C.Smooth2 a → C.Smooth2 (C.val_iff_lem_160 a) ∧ C.IsConvexMeasureEqPred162 a (C.val_iff_lem_160 a) ∧ ∀ K, C.IsCompactEqZeroPred K a → C.IsCompactEqZeroPred K (C.val_iff_lem_160 a)
  linear : ∀ (a a' : Y → Space2 n) (c : ℂ), C.Smooth2 a → C.Smooth2 a' → C.Smooth2 (a + a') ∧ C.Smooth2 (c • a) ∧
    ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, C.val_iff_lem_160 (a + a') x = C.val_iff_lem_160 a x + C.val_iff_lem_160 a' x ∧ C.val_iff_lem_160 (c • a) x = c * C.val_iff_lem_160 a x
  core_arithmetic_eq_of_matrix_lem_476 : ∀ (φ : Y → ℝ) (κ : Space2 n → ℝ), C.Smooth2 φ → ContDiffOn ℝ ∞ κ C.base → C.Smooth2 (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ v, C.core_arithmetic_eq_of_matrix_lem_476 (fun x => φ x + κ (C.p x)) x v = C.core_arithmetic_eq_of_matrix_lem_476 φ x v + derivDef_60 κ (C.p x) v

end CoreArithmeticNs1474

def CoreArithmeticNs186 (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, CoreArithmeticNs1474 Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n), C.CoreArithmeticNs3170 → P C

def IsConvexMeasureEqPred240 : Prop := CoreArithmeticNs186 CoreArithmeticNs1474.ConvexMeasureStruct48

def IsConvexMeasureEqPred86 : Prop := CoreArithmeticNs186 CoreArithmeticNs1474.ContCompactStruct

def IsContMatrixAbsExistsPred2 : Prop := CoreArithmeticNs186 CoreArithmeticNs1474.WittSubspaceWeightsNs4

end Arithmetic2.MilnorWood.CoreArithmeticNs144
