import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

structure MatrixLinearNs626 (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → Space2 n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def cont_measurable_norm_eq_lem {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := matrixNormSumDef fun i => W i x

namespace MatrixLinearNs626
variable {X X' : Type} {n : ℕ} (U : MatrixLinearNs626 X n)

def abs_le_lem_6 (ξ : Space2 n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def deg_ne_lem : ℕ := ⨆ ξ, (U.abs_le_lem_6 ξ).ncard

def α (x : X) : ℝ := Real.log (1 + matrixNormSumDef (U.p x))

def mass_2 (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.abs_le_lem_6 ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : MatrixLinearNs626 X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def convexMeasureDef_24 {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (cont_measurable_norm_eq_lem g x) ^ (-c) * ENNReal.ofReal ((1 + matrixNormSumDef (U.p x)) ^ m)⁻¹

def slice (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1)) : MatrixLinearNs626 X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def poly_eq_lem_2 (U : MatrixLinearNs626 X (n + 1)) (L : Space2 (n + 1) × Space2 (n + 1)) : MatrixLinearNs626 X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def IsMvpolyPolyLogExistsPred16 (C : MatrixLinearNs626 X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : Space2 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.abs_le_lem_6 s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + matrixNormSumDef s)| ≤ c

def degree_2 (C : MatrixLinearNs626 X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.IsMvpolyPolyLogExistsPred16 φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def IsMvpolyPolyAbsNeZeroPred2 : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.abs_le_lem_6 ξ).Finite

def IsMatrixLinearEqPred1430 : Prop := U.IsMvpolyPolyAbsNeZeroPred2 ∧ IsConnected U.Ω

def AbelianHeightsNs8 (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def IsDiffOnDiffMemPred (O : Set (Space2 n)) (σ : Space2 n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def ComplexAnalyticNs154 (f : X → ℂ) : Prop := ∀ O σ, U.IsDiffOnDiffMemPred O σ → DifferentiableOn ℂ (f ∘ σ) O

def MatrixLinearNs1264 (f : X → ℂ) : Prop := U.ComplexAnalyticNs154 f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def submoduleDef_2 (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.ComplexAnalyticNs154 f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.mass_2 (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def matrix_linear_eventually_lem_2 (φ : X → ℝ) : Set (X → ℂ) := U.submoduleDef_2 fun x => ENNReal.ofReal (Real.exp (-φ x))

def core_arithmetic_eq_lem_244 (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.ComplexAnalyticNs154 f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def MatrixLinearNs220 (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.MatrixLinearNs1264 (W i)) ∧
  ∀ x ∈ U.Ω, 0 < cont_measurable_norm_eq_lem W x ∧ B x = Real.log (cont_measurable_norm_eq_lem W x)

def MatrixLinearNs48 (φ : X → ℝ) : Prop := ∃ B B', U.MatrixLinearNs220 B ∧ U.MatrixLinearNs220 B' ∧ φ = B - B'

def ConvexMeasureAlgebraNs (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.MatrixLinearNs220 B}

def EffectiveForm (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • β), h ≠ 0

def convex_measure_eq_lem_7024 (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def IsCoeffEqZeroPred6 (V : MatrixLinearNs626 X n) (J : X → ℂ) : Prop := V.IsMvpolyPolyAbsNeZeroPred2 ∧ V.Ω.Nonempty ∧
  (∃ h, U.MatrixLinearNs1264 h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.MatrixLinearNs1264 f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.MatrixLinearNs1264 f → V.MatrixLinearNs1264 f) ∧ V.MatrixLinearNs1264 J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def genus (C : MatrixLinearNs626 X 1) : ℤ := dim (C.matrix_linear_eventually_lem_2 C.α) - C.deg_ne_lem

end MatrixLinearNs626

def polynomial_rings_exists_of_prime_lem : (n : ℕ) → Filter (Space2 (n + 1) × Space2 (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (Space2 (n + 2)))).bind fun a => (polynomial_rings_exists_of_prime_lem n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure MatrixLinearNs654 (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → Space2 d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] MatrixLinearNs654.top

variable {X X' : Type} {n d : ℕ}

abbrev MatrixLinearNs654.Over (E : MatrixLinearNs654 d) (y : X → Space2 d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def MatrixLinearNs654.proj (E : MatrixLinearNs654 d) (y : X → Space2 d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def MatrixLinearNs626.IsContInjEqZeroPred (U : MatrixLinearNs626 X n) (y : X → Space2 (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.MatrixLinearNs1264 fun x => y x i

def IsContInjExistsPred (y : X → Space2 d) (π : X' → X) : Prop := ∃ (E : MatrixLinearNs654 d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def IsSuppAbsLePred (y : X → Space2 d) (x : X) : ℝ := Real.log (matrixNormSumDef (y x))

def matrixLinearDef_20 (y : X → Space2 d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (IsSuppAbsLePred y x - Real.log (‖y x i - y x j‖ ^ 2))

end Arithmetic2.MilnorWood
