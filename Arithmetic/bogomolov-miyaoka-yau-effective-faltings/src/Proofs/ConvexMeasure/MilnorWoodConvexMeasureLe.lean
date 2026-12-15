import Proofs.ConvexMeasure.MilnorWoodArtinGaloisDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

def IsConvexMeasureLePred2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ B : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.ConvexMeasureAlgebraNs φ → U.MatrixLinearNs220 B → 2 * dim (U.matrix_linear_eventually_lem_2 φ) ≤ dim (U.matrix_linear_eventually_lem_2 (φ + B)) + dim (U.matrix_linear_eventually_lem_2 (φ - B))

def MatrixLinearNs626.sum_eq_lem_32 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def IsConvexMeasureExistsPred4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1))
  (f : X → ℂ), U.IsMvpolyPolyAbsNeZeroPred2 → U.ComplexAnalyticNs154 f → ((∀ x ∈ U.Ω, U.sum_eq_lem_32 a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.ComplexAnalyticNs154 g ∧ ∀ x ∈ U.Ω, f x = U.sum_eq_lem_32 a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.ComplexAnalyticNs154 g ∧ ∀ x ∈ U.Ω, f x = U.sum_eq_lem_32 a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def IsAbsEqPred40 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (B : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.MatrixLinearNs220 B → ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.matrix_linear_eventually_lem_2 (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.poly_eq_lem_2 L).matrix_linear_eventually_lem_2 (B + (m : ℝ) • (U.poly_eq_lem_2 L).α))

def IsContExpEventuallyPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  ContinuousOn φ U.Ω → U.mass_2 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in polynomial_rings_exists_of_prime_lem n,
    (U.poly_eq_lem_2 L).mass_2 (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.poly_eq_lem_2 L).α x))) < ⊤

def FinrankStruct134 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (B : X → ℝ) (m : ℕ), C.IsMvpolyPolyAbsNeZeroPred2 →
  C.MatrixLinearNs220 B → 1 ≤ m → (dim (C.matrix_linear_eventually_lem_2 (B + (m : ℝ) • C.α)) : ℝ) = m * C.deg_ne_lem + C.degree_2 B + C.genus

def PolynomialRingsNs14 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (κ θ : X → ℝ) (ε : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 →
  C.MatrixLinearNs48 κ → C.MatrixLinearNs48 θ → C.Le 0 θ → 0 ≤ ε →
  C.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.degree_2 κ - (1 + ε) * C.degree_2 θ ≤ 2 * C.genus

def CombinatoricsGraphNs22 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.abs_le_lem_6 (U.p x₀), x ≠ x₀ → f x = 0

structure CoreArithmeticNs2632 : Prop where
  val_fld_2894 : IsConvexMeasureLePred2
  val_fld_756 : IsConvexMeasureExistsPred4
  val_fld_3290 : IsAbsEqPred40
  val_fld_3030 : IsContExpEventuallyPred
  val_fld_1850 : FinrankStruct134
  adjunction : PolynomialRingsNs14
  separation : CombinatoricsGraphNs22

end Arithmetic2.MilnorWood
