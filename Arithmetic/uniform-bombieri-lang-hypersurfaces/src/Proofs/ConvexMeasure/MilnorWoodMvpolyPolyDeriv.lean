import Proofs.MatrixLinear.MilnorWoodMatrixLinearNs626

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

def IsMvpolyPolyDerivNeZeroPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.abs_le_lem_6 ξ).ncard = U.deg_ne_lem) ∧
  (∀ O : Set (Space2 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.deg_ne_lem → Space2 n → X, (∀ i, U.IsDiffOnDiffMemPred O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.abs_le_lem_6 ξ)) ∧
  (∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.ComplexAnalyticNs154 f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.ComplexAnalyticNs154 f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.ComplexAnalyticNs154 f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, MatrixLinearNs626.IsMatrixLinearEqPred1430 ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def ConvexMeasureNs414 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.abs_le_lem_6 ξ, g x) ∧ U.mass_2 g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.submoduleDef_2 w) : Set (X → ℂ)) = U.submoduleDef_2 w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ) : Set (X → ℂ)) = U.core_arithmetic_eq_lem_244 φ) ∧
  U.mass_2 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def CoreArithmeticNs3562 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : MatrixLinearNs626 X n)
  (π : X' → X) (d : ℕ), U.IsMvpolyPolyAbsNeZeroPred2 → U.AbelianHeightsNs8 π d → (U.pull π).IsMvpolyPolyAbsNeZeroPred2 ∧ (U.pull π).deg_ne_lem = d * U.deg_ne_lem ∧
  (∀ f, U.ComplexAnalyticNs154 f → (U.pull π).ComplexAnalyticNs154 (f ∘ π)) ∧ (∀ f, U.MatrixLinearNs1264 f → (U.pull π).MatrixLinearNs1264 (f ∘ π)) ∧
  (∀ B, U.MatrixLinearNs220 B → (U.pull π).MatrixLinearNs220 (B ∘ π)) ∧ (∀ φ, U.ConvexMeasureAlgebraNs φ → (U.pull π).ConvexMeasureAlgebraNs (φ ∘ π)) ∧
  (∀ f, (U.pull π).ComplexAnalyticNs154 f → U.ComplexAnalyticNs154 fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).mass_2 g = U.mass_2 fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.IsCoeffEqZeroPred6 V J → (∀ f, (U.pull π).MatrixLinearNs1264 f → (V.pull π).MatrixLinearNs1264 f) →
    (U.pull π).IsCoeffEqZeroPred6 (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).AbelianHeightsNs8 ϖ e → U.AbelianHeightsNs8 (π ∘ ϖ) (e * d)

def IsMvpolyPolyMatrixExistsPred160 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ᵐ a : Space2 (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).IsMvpolyPolyAbsNeZeroPred2 ∧ (U.slice a).deg_ne_lem = U.deg_ne_lem ∧
    (∀ f, U.ComplexAnalyticNs154 f → (U.slice a).ComplexAnalyticNs154 f) ∧ (∀ f, U.MatrixLinearNs1264 f → (U.slice a).MatrixLinearNs1264 f) ∧
    (∀ B, U.MatrixLinearNs220 B → (U.slice a).MatrixLinearNs220 B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def IsSumFrequentlyPred : Prop := ∀ n : ℕ, (polynomial_rings_exists_of_prime_lem n).NeBot ∧ (∀ᶠ L in polynomial_rings_exists_of_prime_lem n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (Space2 (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in polynomial_rings_exists_of_prime_lem n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : MatrixLinearNs626 X 1), C.poly_eq_lem_2 (0, 1) = C) ∧
  (∀ (X : Type) (U : MatrixLinearNs626 X (n + 2)) (a : Space2 (n + 2)) (L : Space2 (n + 1) × Space2 (n + 1)), (U.slice a).poly_eq_lem_2 L =
    U.poly_eq_lem_2 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)), U.IsMvpolyPolyAbsNeZeroPred2 → ∀ᶠ L in polynomial_rings_exists_of_prime_lem n,
    (U.poly_eq_lem_2 L).IsMvpolyPolyAbsNeZeroPred2 ∧ (U.poly_eq_lem_2 L).deg_ne_lem = U.deg_ne_lem ∧ (∀ f, U.ComplexAnalyticNs154 f → (U.poly_eq_lem_2 L).ComplexAnalyticNs154 f) ∧
    (∀ f, U.MatrixLinearNs1264 f → (U.poly_eq_lem_2 L).MatrixLinearNs1264 f) ∧ (∀ B, U.MatrixLinearNs220 B → (U.poly_eq_lem_2 L).MatrixLinearNs220 B) ∧
    (∀ φ, U.ConvexMeasureAlgebraNs φ → (U.poly_eq_lem_2 L).ConvexMeasureAlgebraNs φ) ∧ (U.poly_eq_lem_2 L).Le U.α (U.poly_eq_lem_2 L).α ∧ (U.poly_eq_lem_2 L).Le (U.poly_eq_lem_2 L).α U.α

def IsDiffOnDiffNormExistsPred14 : Prop := ∀ (n : ℕ) (O : Set (Space2 n)) (h f : Space2 n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def IsMvpolyPolyProdExistsPred2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.MatrixLinearNs1264 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.MatrixLinearNs1264 f → U.MatrixLinearNs1264 g → U.MatrixLinearNs1264 (f + g) ∧ U.MatrixLinearNs1264 (f * g)) ∧
  (∀ f g, U.MatrixLinearNs1264 f → EqOn f g U.Ω → U.MatrixLinearNs1264 g) ∧
  (∀ f, U.MatrixLinearNs1264 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.abs_le_lem_6 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.MatrixLinearNs1264 f → (∀ x ∈ U.Ω, f x ≠ 0) → U.MatrixLinearNs1264 f⁻¹) ∧
  U.MatrixLinearNs220 0 ∧ U.MatrixLinearNs220 U.α ∧ (∀ B B', U.MatrixLinearNs220 B → U.MatrixLinearNs220 B' → U.MatrixLinearNs220 (B + B')) ∧
  ∀ φ, U.ConvexMeasureAlgebraNs φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def IsMvpolyPolyNormNeZeroPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (h_poly_hyp_58 : Space2 n) (r b : ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → (∀ i, f i ∈ U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall h_poly_hyp_58 r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.abs_le_lem_6 ξ, cont_measurable_norm_eq_lem f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.abs_le_lem_6 ξ, cont_measurable_norm_eq_lem f x ≤ b * max 1 (‖ξ - h_poly_hyp_58‖ / r) ^ (2 * m)

def IsDerivTotDegNormExistsPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → (∀ i, U.ConvexMeasureAlgebraNs (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.matrix_linear_eventually_lem_2 φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.core_arithmetic_eq_lem_244 (φ + (c : ℝ) • U.α)

def IsMvpolyPolySubmoduleEventuallyPred : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : Submodule ℂ (X → ℂ))
  (ξ : Space2 n), U.IsMvpolyPolyAbsNeZeroPred2 → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.ComplexAnalyticNs154 f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.deg_ne_lem * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.abs_le_lem_6 ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def IsSubmoduleExistsPred86 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ m : ℕ, dim (U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α)) ≤ U.deg_ne_lem * (m + n).choose n) ∧ ∀ φ, U.ConvexMeasureAlgebraNs φ →
    Module.Finite ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ)) ∧
    (∀ f ∈ U.matrix_linear_eventually_lem_2 φ ∪ U.core_arithmetic_eq_lem_244 φ, U.MatrixLinearNs1264 f) ∧ U.core_arithmetic_eq_lem_244 φ ⊆ U.matrix_linear_eventually_lem_2 (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.matrix_linear_eventually_lem_2 (s • φ)) : ℝ) ≤ C * s ^ n

def IdealCoeffStruct : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : MatrixLinearNs626 X n) (J : X → ℂ), U.IsMatrixLinearEqPred1430 →
  U.IsCoeffEqZeroPred6 V J → V.IsMatrixLinearEqPred1430 ∧ (∀ B, U.MatrixLinearNs220 B → V.MatrixLinearNs220 B) ∧ (∀ φ, U.ConvexMeasureAlgebraNs φ → V.ConvexMeasureAlgebraNs φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.AbelianHeightsNs8 π d → V.AbelianHeightsNs8 π d ∧
    (∀ f, (U.pull π).ComplexAnalyticNs154 f → (V.pull π).ComplexAnalyticNs154 f) ∧ (∀ f, (U.pull π).MatrixLinearNs1264 f → (V.pull π).MatrixLinearNs1264 f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).mass_2 g = (U.pull π).mass_2 fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).matrix_linear_eventually_lem_2 φ, ∃ g ∈ (U.pull π).matrix_linear_eventually_lem_2 φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).core_arithmetic_eq_lem_244 φ, ∃ g ∈ (U.pull π).core_arithmetic_eq_lem_244 φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).matrix_linear_eventually_lem_2 φ) = dim ((U.pull π).matrix_linear_eventually_lem_2 φ) ∧ dim ((V.pull π).core_arithmetic_eq_lem_244 φ) = dim ((U.pull π).core_arithmetic_eq_lem_244 φ)

def MatrixLinearNs626.Indep {X ι : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def IsConvexMeasureExistsPred156 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (g : X → ℂ), U.IsMatrixLinearEqPred1430 →
  U.MatrixLinearNs1264 g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.IsCoeffEqZeroPred6 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.MatrixLinearNs1264 (f i)) → U.MatrixLinearNs1264 h → U.Indep f h →
    ∃ V J, U.IsCoeffEqZeroPred6 V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def IsCoreArithmeticEqPred2592 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.IsMatrixLinearEqPred1430 → (∀ i, U.MatrixLinearNs1264 (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : MatrixLinearNs626 X n) (J h : X → ℂ) (C : ℝ), U.IsCoeffEqZeroPred6 V J ∧ U.MatrixLinearNs1264 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      cont_measurable_norm_eq_lem W x ≤ C * (‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) ≤ C * cont_measurable_norm_eq_lem W x

def convexMeasureDef_864 (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def IsNormAbsNeZeroPred2 (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def MatrixLinearNs626.IsConvexMeasurePropPred2 {X ι : Type} [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (IsNormAbsNeZeroPred2 (e i) r) ∧
    ∀ s ∈ IsNormAbsNeZeroPred2 (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = convexMeasureDef_864 (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ IsNormAbsNeZeroPred2 (e z.1) r ∧ σ z.1 z.2 = x

def IsLogNormAbsEventuallyPred {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def ConvexMeasureStruct132 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1), C.IsMvpolyPolyAbsNeZeroPred2 →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.IsConvexMeasurePropPred2 β e σ r

def DiffOnDiffContStruct : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r →
  (∀ f i, C.ComplexAnalyticNs154 f → DifferentiableOn ℂ (f ∘ σ i) (IsNormAbsNeZeroPred2 (e i) r)) ∧
  (∀ f, C.ComplexAnalyticNs154 f → (C.MatrixLinearNs1264 f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.MatrixLinearNs48 φ → ∃ a : ℤ, IsLogNormAbsEventuallyPred (σ i) φ a) ∧ (∀ φ i, C.ConvexMeasureAlgebraNs φ → ∃ a, IsLogNormAbsEventuallyPred (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, IsLogNormAbsEventuallyPred (σ i) φ (a i)) → C.IsMvpolyPolyLogExistsPred16 φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.deg_ne_lem) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.mass_2 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in IsNormAbsNeZeroPred2 (e i) (r / 2), g (σ i s) * ‖deriv (convexMeasureDef_864 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def LogNormStruct2 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1), C.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ φ δ, C.IsMvpolyPolyLogExistsPred16 φ δ → C.degree_2 φ = δ) ∧ C.degree_2 C.α = C.deg_ne_lem ∧
  (∀ f, C.MatrixLinearNs1264 f → (∀ x ∈ C.Ω, f x ≠ 0) → C.degree_2 (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.MatrixLinearNs220 B → 0 ≤ C.degree_2 B) ∧ ∀ φ, C.ConvexMeasureAlgebraNs φ → C.IsMvpolyPolyLogExistsPred16 φ (C.degree_2 φ) ∧
    (∀ c : ℝ, C.degree_2 (c • φ) = c * C.degree_2 φ) ∧
    (∀ ψ, C.ConvexMeasureAlgebraNs ψ → C.degree_2 (φ + ψ) = C.degree_2 φ + C.degree_2 ψ ∧ (C.Le φ ψ → C.degree_2 φ ≤ C.degree_2 ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.AbelianHeightsNs8 π d →
      (C.pull π).degree_2 (φ ∘ π) = d * C.degree_2 φ

end Arithmetic2.MilnorWood
