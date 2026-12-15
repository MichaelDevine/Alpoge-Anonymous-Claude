import Proofs.CoreArithmetic.MilnorWoodTowerConstants

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} {n : ℕ}

def MatrixLinearNs626.coreArithmeticDef_1216 (U : MatrixLinearNs626 X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def MatrixLinearNs626.PolynomialRingsNs34 (U : MatrixLinearNs626 X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.ComplexAnalyticNs154 f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ cont_measurable_norm_eq_lem σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure TowerConstants.IsMatrixLinearExistsPred468 (A : TowerConstants X) (U : MatrixLinearNs626 X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  core_arithmetic_prop_lem_162 : U.IsMatrixLinearEqPred1430
  pos : 0 < m
  bound : A.ConvexMeasureNs48 U ψ
  val_fld_6756 : A.ContStruct12 U
  IsAbsExistsPred328 : A.IsCoreArithmeticFrequentlyPred U θ
  free : ∃ c : ℕ, U.MatrixLinearNs220 (κ + (c : ℝ) • U.α) ∧ U.MatrixLinearNs220 ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.MatrixLinearNs48 θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  combinatoricsGraphDef_72 : ∀ v, A.IsMatrixLinearEqZeroPred38 U κ (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.PolynomialRingsNs34 (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) c

def IsConvexMeasureEqPred208 : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X (n + 1))
  (ψ κ θ : X → ℝ), A.IsMatrixLinearExistsPred468 U ψ κ θ m → ∀ ε > (0 : ℝ), U.EffectiveForm (κ - ψ + ε • U.α)

end Arithmetic2.MilnorWood
