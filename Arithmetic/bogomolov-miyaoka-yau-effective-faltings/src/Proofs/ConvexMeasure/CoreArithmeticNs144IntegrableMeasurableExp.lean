import Proofs.ConvexMeasure.CoreArithmeticNs144CoreArithmeticNs1474

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4 IsCompactAbsExistsPred)

def IsIntegrableMeasurableExpLePred : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (φ : Y → ℝ)
  (τ : Space2 n → ℝ) (α : Y → Space2 n) (b : Y → ℂ), C.CoreArithmeticNs3170 → C.Smooth2 φ → IsCombinatoricsGraphEqPred20 C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.Closed2 α → C.IsConvexMeasureEqPred162 (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => defect τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, defect τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def PolynomialRingsStruct276 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → Space2 n) (b : Y → ℂ), C.CoreArithmeticNs3170 → ContinuousOn ψ C.matrix_linear_prop_of_mvpoly_poly_lem_2 → (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.IsConvexMeasureEqPred162 a b → MemLp v 2 C.μ → C.Closed2 v → ∃ α : Y → Space2 n, MemLp α 2 C.μ ∧ C.Closed2 α ∧
    C.IsConvexMeasureEqPred162 (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, matrixNormSumDef (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, matrixNormSumDef (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂C.μ = ∫ x, mvpoly_poly_eq_lem_28 (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def IsMatrixLinearEqZeroPred26 : Prop := ∀ (n : ℕ) (τ ψ : Space2 n → ℝ) (y v a : Space2 n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ derivDef_60 ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - derivDef_60 τ y a - ‖diffDerivDef τ y a‖ ^ 2 / A →
    ‖mvpoly_poly_eq_lem_28 v a‖ ^ 2 ≤ F * (τ y * L - derivDef_60 τ y a - ‖diffDerivDef τ y a‖ ^ 2 / A) →
      2 * ‖mvpoly_poly_eq_lem_28 v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (derivDef_60 τ y a ≤ τ y * L + ε ^ 2 * matrixNormSumDef a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖mvpoly_poly_eq_lem_28 v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * defect τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (matrixNormSumDef a * Real.exp (-ψ y)) +
      ε * (matrixNormSumDef v * Real.exp (-f)))

def IsContIntegrableMeasurableLePred : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (φ F : Y → ℝ)
  (τ A : Space2 n → ℝ) (v : Y → Space2 n), C.CoreArithmeticNs3170 → IsCompactAbsExistsPred C.base → C.AnalyticLogStruct φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.PolynomialRingsNs34 v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.core_arithmetic_eq_of_matrix_lem_476 φ x a - derivDef_60 τ (C.p x) a - ‖diffDerivDef τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖mvpoly_poly_eq_lem_28 (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.core_arithmetic_eq_of_matrix_lem_476 φ x a - derivDef_60 τ (C.p x) a - ‖diffDerivDef τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.Smooth2 a → C.IsCompactEqZeroPred K a → ‖∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def IsContMeasurableNormExistsPred : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (w : Y → ℝ)
  (v : Y → Space2 n) (M : ℝ), C.CoreArithmeticNs3170 → ContinuousOn w C.matrix_linear_prop_of_mvpoly_poly_lem_2 → (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, 0 < w x) → C.Smooth2 v → 0 ≤ M →
  (∀ a K, C.Smooth2 a → C.IsCompactEqZeroPred K a → ‖∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.val_iff_lem_160 a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.IsDiffOnDiffMemPred O σ → IsIntegrableIntegralEqPred O (u ∘ σ) (v ∘ σ)

def Regular2 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (u : Y → ℂ)
  (v : Y → Space2 n), C.CoreArithmeticNs3170 → C.PolynomialRingsNs34 v → (∀ O σ, C.IsDiffOnDiffMemPred O σ → IsIntegrableIntegralEqPred O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.CoreArithmeticNs3540 u' v ∧ u' =ᵐ[C.μ] u

def IsPolynomialRingsExistsPred42 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (φ F : Y → ℝ)
  (s : Space2 n → ℝ) (v : Y → Space2 n), C.CoreArithmeticNs3170 → IsCompactAbsExistsPred C.base → C.AnalyticLogStruct φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.PolynomialRingsNs34 v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, 0 ≤ F x ∧ ∀ a, 0 ≤ C.core_arithmetic_eq_of_matrix_lem_476 φ x a + derivDef_60 s (C.p x) a ∧
    ‖mvpoly_poly_eq_lem_28 (v x) a‖ ^ 2 ≤ F x * (C.core_arithmetic_eq_of_matrix_lem_476 φ x a + derivDef_60 s (C.p x) a)) → ∃ u, C.CoreArithmeticNs3540 u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def IsDiffOnDiffNormExistsPred2 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y (n + 1))
  (a : Space2 (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.CoreArithmeticNs3170 → ContinuousOn φ C.matrix_linear_prop_of_mvpoly_poly_lem_2 → C.IsDiffOnDiffEqPred2 a f →
  ∃ (N : Set (Space2 (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, coeffAbsSumDef a z = 0 → z ∈ N) ∧
    (C.core_arithmetic_prop_of_inj_lem N).ComplexAnalyticNs154 g ∧ (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, coeffAbsSumDef a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail z)}, wt f φ x

def ConvexMeasureNs2 : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y (n + 1))
  (a : Space2 (n + 1)) (g : Y → ℂ) (ε : ℝ), C.CoreArithmeticNs3170 → 0 < ε → (C.core_arithmetic_prop_of_inj_lem (C.base ∩ {z | ‖coeffAbsSumDef a z‖ < ε})).ComplexAnalyticNs154 g →
  ∃ (G : Y → ℂ) (v : Y → Space2 (n + 1)), C.PolynomialRingsNs34 v ∧ (∀ u, C.CoreArithmeticNs3540 u v → C.ComplexAnalyticNs154 fun x => G x - coeffAbsSumDef a (C.p x) * u x) ∧
    ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ‖G x‖ ≤ ‖g x‖ ∧ (coeffAbsSumDef a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖coeffAbsSumDef a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖mvpoly_poly_eq_lem_28 (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * derivDef_60 (fun z => Real.log (ε ^ 2 + ‖coeffAbsSumDef a z‖ ^ 2)) (C.p x) w

def IsMeasurableNormAbsExistsPred : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.CoreArithmeticNs3170 → IsCompactAbsExistsPred C.base →
  C.AnalyticLogStruct φ → 0 < ε → ε ≤ 1 → (C.core_arithmetic_prop_of_inj_lem (C.base ∩ {z | ‖coeffAbsSumDef a z‖ < ε})).ComplexAnalyticNs154 g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖coeffAbsSumDef a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.ComplexAnalyticNs154 F ∧ (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, coeffAbsSumDef a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + matrixNormSumDef a) * M

def IsMeasurableCompactIntegralExistsPred : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (B : Set (Space2 (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.CoreArithmeticNs3170 →
  IsCompactAbsExistsPred B → IsCompact (closure B) → closure B ⊆ C.base → C.AnalyticLogStruct φ → C.IsDiffOnDiffEqPred2 a f →
  C.sumIntegralDef_6 a (wt f (φ + C.α)) ≤ M → ∃ F, (C.core_arithmetic_prop_of_inj_lem B).ComplexAnalyticNs154 F ∧ (∀ x, C.p x ∈ B → coeffAbsSumDef a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + matrixNormSumDef a) * M

def ConvexMeasureNs100 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (F : ℕ → Y → ℂ),
  C.CoreArithmeticNs3170 → (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.ComplexAnalyticNs154 G ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def WittSubspaceNs58 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n)
  (B : ℕ → Set (Space2 n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.CoreArithmeticNs3170 → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.matrix_linear_prop_of_mvpoly_poly_lem_2) → Antitone φ → M < ⊤ →
  (∀ k, (C.core_arithmetic_prop_of_inj_lem (B k)).ComplexAnalyticNs154 (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.ComplexAnalyticNs154 G ∧ (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def IsMvpolyPolyMeasurableExistsPred : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.CoreArithmeticNs3170 → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.AnalyticLogStruct (φ k)) → Antitone φ → C.IsDiffOnDiffEqPred2 a f →
  (∀ k, C.sumIntegralDef_6 a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.ComplexAnalyticNs154 F ∧ (∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, coeffAbsSumDef a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + matrixNormSumDef a) * M

def SchemeSetting : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.IsMvpolyPolyAbsNeZeroPred2 → ∃ C : CoreArithmeticNs1474 U.Ω n, C.CoreArithmeticNs3170 ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.ComplexAnalyticNs154 f ↔ C.ComplexAnalyticNs154 fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.mass_2 g = ∫⁻ x, g x ∂C.μ

def IsMeasurableLePred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) [MeasurableSpace U.Ω]
  (C : CoreArithmeticNs1474 U.Ω (n + 1)) (a : Space2 (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).ComplexAnalyticNs154 f → C.IsDiffOnDiffEqPred2 a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.sumIntegralDef_6 a g ≤ (U.slice a).mass_2 g'

end Arithmetic2.MilnorWood.CoreArithmeticNs144
