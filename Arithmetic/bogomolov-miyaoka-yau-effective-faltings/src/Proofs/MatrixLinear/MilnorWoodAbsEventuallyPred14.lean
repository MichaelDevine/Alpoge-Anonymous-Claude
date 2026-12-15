import Proofs.ConvexMeasure.MilnorWoodConvexMeasureLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

def MatrixLinearNs626.IsAbsEventuallyPred14 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 φ = b}

def MatrixLinearNs626.IsMvpolyPolyNeZeroPred8 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (f : X → ℂ) (ξ : Space2 n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.abs_le_lem_6 ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def MatrixLinearNs626.Below {X : Type} [TopologicalSpace X] {n : ℕ} (U V : MatrixLinearNs626 X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.IsCoeffEqZeroPred6 V J) ∧ ∃ h ∈ V.core_arithmetic_eq_lem_244 (φ - V.α), h ≠ 0

namespace CoreArithmeticNs56

def IsMatrixLinearExistsPred442 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (χ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → U.ConvexMeasureAlgebraNs χ →
  ∃ c : ℕ, ∀ φ, U.ConvexMeasureAlgebraNs φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.matrix_linear_eventually_lem_2 (φ + t • χ)) ≤ dim (U.matrix_linear_eventually_lem_2 (φ + (c : ℝ) • U.α)) ∧
    dim (U.core_arithmetic_eq_lem_244 (φ + t • χ)) ≤ dim (U.core_arithmetic_eq_lem_244 (φ + (c : ℝ) • U.α))

def IsMatrixLinearNeZeroPred8 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : MatrixLinearNs626 X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.IsMatrixLinearEqPred1430 → U.AbelianHeightsNs8 π d → U.ConvexMeasureAlgebraNs φ → U.ConvexMeasureAlgebraNs β →
  h ∈ U.core_arithmetic_eq_lem_244 β → h ≠ 0 → dim (U.matrix_linear_eventually_lem_2 φ) ≤ dim (U.matrix_linear_eventually_lem_2 (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).matrix_linear_eventually_lem_2 (φ ∘ π)) ≤ dim ((U.pull π).matrix_linear_eventually_lem_2 ((φ + (k : ℝ) • β) ∘ π))

def IsMatrixLinearFrequentlyPred4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) (c : ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.ConvexMeasureAlgebraNs φ → (∀ χ, U.ConvexMeasureAlgebraNs χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • φ + χ))) →
    c ≤ U.convex_measure_eq_lem_7024 φ) ∧
  (c < U.convex_measure_eq_lem_7024 φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.core_arithmetic_eq_lem_244 ((k : ℝ) • (φ + ε • U.α))))

def IsTendstoLePred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.ConvexMeasureAlgebraNs φ → 0 ≤ U.convex_measure_eq_lem_7024 φ ∧ (∀ c > (0 : ℝ), U.convex_measure_eq_lem_7024 (c • φ) = c ^ (n + 1) * U.convex_measure_eq_lem_7024 φ) ∧
  Tendsto (fun ε : ℝ => U.convex_measure_eq_lem_7024 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.convex_measure_eq_lem_7024 φ)) ∧
  (∀ β, U.ConvexMeasureAlgebraNs β → U.EffectiveForm β → ∀ t ≥ (0 : ℝ), U.convex_measure_eq_lem_7024 φ ≤ U.convex_measure_eq_lem_7024 (φ + t • β)) ∧ (∀ B, U.MatrixLinearNs220 B → U.EffectiveForm B) ∧
  (U.Le 0 φ → U.EffectiveForm φ) ∧ (0 < U.convex_measure_eq_lem_7024 φ → ∀ ε > (0 : ℝ), U.EffectiveForm (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.EffectiveForm φ → ∀ ε > (0 : ℝ), U.EffectiveForm (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.EffectiveForm ((c : ℝ) • U.α - φ)

def IsMatrixLinearIffPred108 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : MatrixLinearNs626 X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.IsMatrixLinearEqPred1430 → U.IsCoeffEqZeroPred6 V J → U.ConvexMeasureAlgebraNs φ → V.convex_measure_eq_lem_7024 φ = U.convex_measure_eq_lem_7024 φ ∧ (V.EffectiveForm φ ↔ U.EffectiveForm φ)

def ConvexMeasureNs28 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : MatrixLinearNs626 X n) (J J' : X → ℂ), U.IsMatrixLinearEqPred1430 →
  U.IsCoeffEqZeroPred6 V J → U.IsCoeffEqZeroPred6 V' J' → ∃ (T : MatrixLinearNs626 X n) (I I' : X → ℂ), T.p = U.p ∧ V.IsCoeffEqZeroPred6 T I ∧ V'.IsCoeffEqZeroPred6 T I'

def IsMatrixLinearLePred102 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : MatrixLinearNs626 X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.IsMatrixLinearEqPred1430 → U.AbelianHeightsNs8 π e → U.ConvexMeasureAlgebraNs φ → (U.pull π).convex_measure_eq_lem_7024 (φ ∘ π) ≤ e * U.convex_measure_eq_lem_7024 φ

def IsTendstoAbsEqZeroPred : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def FinrankSubmoduleStruct22 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ φ, U.ConvexMeasureAlgebraNs φ → (∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 φ = U.IsAbsEventuallyPred14 φ) ∧ (∀ c : ℝ, U.IsAbsEventuallyPred14 (c • φ) = c * U.IsAbsEventuallyPred14 φ) ∧
    ∀ ψ, U.ConvexMeasureAlgebraNs ψ → U.IsAbsEventuallyPred14 (φ + ψ) = U.IsAbsEventuallyPred14 φ + U.IsAbsEventuallyPred14 ψ) ∧ ∀ B, U.MatrixLinearNs220 B → 0 ≤ U.IsAbsEventuallyPred14 B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.deg_ne_lem) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α)) - dim (U.matrix_linear_eventually_lem_2 ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.IsAbsEventuallyPred14 B))

def IsMatrixLinearLePred16 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)), U.IsMatrixLinearEqPred1430 →
  0 < U.deg_ne_lem ∧ U.convex_measure_eq_lem_7024 U.α = U.deg_ne_lem ∧ ∀ B, U.MatrixLinearNs220 B → ∀ t : ℝ, U.deg_ne_lem + t * ((n + 1) * U.IsAbsEventuallyPred14 B) ≤ U.convex_measure_eq_lem_7024 (U.α + t • B)

def IsMatrixLinearLePred64 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : MatrixLinearNs626 X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs φ → U.MatrixLinearNs220 B → 0 < s → U.Below V (s • φ) →
    V.deg_ne_lem / s ^ (n + 1) + t * ((n + 1) * V.IsAbsEventuallyPred14 B / s ^ n) ≤ U.convex_measure_eq_lem_7024 (φ + t • B)

def IsPrimeEqPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.ConvexMeasureAlgebraNs φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.matrix_linear_eventually_lem_2 φ) ∧ ∀ f ∈ U.matrix_linear_eventually_lem_2 φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * cont_measurable_norm_eq_lem W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.core_arithmetic_eq_lem_244 φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.ComplexAnalyticNs154 f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * cont_measurable_norm_eq_lem W x

def PolynomialRingsNs910 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs φ → (∀ i, W i ∈ U.core_arithmetic_eq_lem_244 φ) → W ≠ 0 → ∃ (V : MatrixLinearNs626 X n) (h : X → ℂ) (C : ℝ),
    U.Below V (φ + U.α) ∧ U.MatrixLinearNs1264 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      cont_measurable_norm_eq_lem W x * (1 + matrixNormSumDef (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)))

def IsIdealLinIndepPrimeExistsPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.ConvexMeasureAlgebraNs φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.core_arithmetic_eq_lem_244 (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.core_arithmetic_eq_lem_244 (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * cont_measurable_norm_eq_lem W x

def IsMatrixLinearExistsPred244 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.ConvexMeasureAlgebraNs φ → 0 < U.convex_measure_eq_lem_7024 φ → ∀ ε > (0 : ℝ), ∃ (V : MatrixLinearNs626 X (n + 1)) (l : ℕ), 0 < l ∧
    U.Below V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.convex_measure_eq_lem_7024 φ ≤ V.deg_ne_lem

def PolynomialRingsLinearNs : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def DiffDerivStruct : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def IsSumLePred68 : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : MatrixLinearNs626 X (n + 1))
  (B : ι → X → ℝ), U.IsMatrixLinearEqPred1430 → (∀ i, U.ConvexMeasureAlgebraNs (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.convex_measure_eq_lem_7024 (∑ i, x i • B i)) ∧
    ∀ φ β, U.ConvexMeasureAlgebraNs φ → U.ConvexMeasureAlgebraNs β → (∀ V J, U.IsCoeffEqZeroPred6 V J → 0 ≤ V.IsAbsEventuallyPred14 β) → U.convex_measure_eq_lem_7024 φ ≤ U.convex_measure_eq_lem_7024 (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (β : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.ConvexMeasureAlgebraNs β → ((∀ t > (0 : ℝ), 0 < U.convex_measure_eq_lem_7024 (U.α + t • β)) ∨ ∀ V J, U.IsCoeffEqZeroPred6 V J → 0 ≤ V.IsAbsEventuallyPred14 β) →
    ∀ ε > (0 : ℝ), U.EffectiveForm (β + ε • U.α)

def MatrixLinearNs1654 : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : MatrixLinearNs626 X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.IsMvpolyPolyAbsNeZeroPred2 → U.AbelianHeightsNs8 π d → 0 < k → (∀ i, U.ComplexAnalyticNs154 (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).submoduleDef_2 ((U.pull π).convexMeasureDef_24 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def CoreArithmeticNs166 : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : MatrixLinearNs626 X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → U.AbelianHeightsNs8 π d → U.ConvexMeasureAlgebraNs φ →
    d * U.convex_measure_eq_lem_7024 (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).matrix_linear_eventually_lem_2 (φ ∘ π))

def IsMvpolyPolyExistsPred288 : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → Space2 (n + 1)), U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ), (∀ x ∈ U.abs_le_lem_6 (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.IsMvpolyPolyNeZeroPred8 σ (ξ j) (k * μ)) →
    r * U.deg_ne_lem * μ ^ (n + 1) ≤ U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α)

def IsMvpolyPolyInjExistsPred12 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (Λ : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.ConvexMeasureAlgebraNs Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → Space2 (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.deg_ne_lem * μ ^ (n + 1) ≤ U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ), (∀ i, U.IsMvpolyPolyNeZeroPred8 σ (ξ i) (k * μ)) → σ = 0

def IsMvpolyPolyInjExistsPred6 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (ξ : Fin r → Space2 (n + 1)),
  U.IsMatrixLinearEqPred1430 → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : MatrixLinearNs626 X (n + 1)) (χ : X → ℝ),
    U.IsCoeffEqZeroPred6 V 1 ∧ V.p = U.p ∧ V.MatrixLinearNs48 χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.ConvexMeasureAlgebraNs Λ → ∀ f ∈ V.core_arithmetic_eq_lem_244 (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.core_arithmetic_eq_lem_244 Λ, EqOn g f V.Ω ∧ ∀ i, U.IsMvpolyPolyNeZeroPred8 g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.AbelianHeightsNs8 π d → U.ConvexMeasureAlgebraNs L →
      dim ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) ≤
        dim ((V.pull π).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.deg_ne_lem * (μ + n).choose (n + 1))

def IsContEqPred10 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : X → Space2 (d + 2)),
  U.IsMvpolyPolyAbsNeZeroPred2 → U.IsContInjEqZeroPred y → U.MatrixLinearNs220 (IsSuppAbsLePred y) ∧ U.MatrixLinearNs48 (matrixLinearDef_20 y) ∧ U.Le 0 (matrixLinearDef_20 y) ∧
  (∀ V J, U.IsCoeffEqZeroPred6 V J → V.IsContInjEqZeroPred y) ∧
  (∀ E : MatrixLinearNs654 (d + 2), Continuous (E.proj y) ∧ U.AbelianHeightsNs8 (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.AbelianHeightsNs8 π e → Continuous π → (U.pull π).IsContInjEqZeroPred (y ∘ π) ∧
    ∀ E : MatrixLinearNs654 (d + 2), IsContInjExistsPred y π → IsContInjExistsPred y (π ∘ E.proj (y ∘ π))

def CoreArithmeticNs212 : Prop := ∀ (n d μ : ℕ) (E : ℕ → MatrixLinearNs654 (d + 2)) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1))
  (y : X → Space2 (d + 2)) (L : X → ℝ), IsCoreArithmeticPropPred16 E → U.IsMatrixLinearEqPred1430 → U.IsContInjEqZeroPred y → U.MatrixLinearNs48 L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • IsSuppAbsLePred y + (μ + 1 : ℝ) • U.α) + η)

def MatrixLinearNs586 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : MatrixLinearNs626 X n) (y : X → Space2 d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.MatrixLinearNs1264 r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def CoreArithmeticNs640 : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : X → Space2 (d + 2)),
  U.IsMatrixLinearEqPred1430 → IsOpen U.Ω → U.IsContInjEqZeroPred y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.AbelianHeightsNs8 π e ∧ Continuous π ∧ (U.pull π).IsMatrixLinearEqPred1430 ∧ IsContInjExistsPred y π ∧ MatrixLinearNs586 (U.pull π) (y ∘ π) m

def IsMatrixLinearEventuallyPred22 : Prop := ∀ (n d μ m : ℕ) (E : ℕ → MatrixLinearNs654 (d + 2)) (X : Type) [TopologicalSpace X]
  (U : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), IsCoreArithmeticPropPred16 E → U.IsMatrixLinearEqPred1430 →
  U.IsContInjEqZeroPred y → U.Indep (fun i x => y x (b i)) 1 → U.MatrixLinearNs48 L → 0 < μ → 0 < m → MatrixLinearNs586 U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.convex_measure_eq_lem_7024 (L - (1 / 2 - (μ + 1) / m : ℝ) • IsSuppAbsLePred y) + η)

def IsMatrixLinearPropPred40 : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : MatrixLinearNs626 X (n + 1))
  (y : X → Space2 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.IsMatrixLinearEqPred1430 → IsOpen U.Ω → U.IsContInjEqZeroPred y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.MatrixLinearNs48 (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.AbelianHeightsNs8 π e ∧ IsContInjExistsPred y π ∧
      MatrixLinearNs586 (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).core_arithmetic_eq_lem_244 (L i ∘ π)) : ℝ) ≤
        e * (U.convex_measure_eq_lem_7024 (L i - (1 / 2 : ℝ) • IsSuppAbsLePred y) + η)

def ArtinGaloisNs1018 : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : MatrixLinearNs626 X (n + 1)) (J : X → ℂ) (y : X → Space2 (d + 2)) (κ : X → ℝ) (π : X' → X), U.IsMatrixLinearEqPred1430 → U.IsContInjEqZeroPred y →
  U.MatrixLinearNs48 κ → (∀ ε > (0 : ℝ), U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * matrixLinearDef_20 y x))) < ⊤) →
  U.IsCoeffEqZeroPred6 V J → U.AbelianHeightsNs8 π e → 0 < m → MatrixLinearNs586 (U.pull π) (y ∘ π) m → ∀ᶠ L in polynomial_rings_exists_of_prime_lem n,
    e * (n * V.deg_ne_lem + (V.IsAbsEventuallyPred14 κ - 2 * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y) / m)) ≤ 2 * ((V.pull π).poly_eq_lem_2 L).genus

def IsMatrixLinearExistsPred468 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2)) (κ : X → ℝ) : Prop :=
  U.IsMatrixLinearEqPred1430 ∧ IsOpen U.Ω ∧ U.IsContInjEqZeroPred y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.WittSubspaceNs614 y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), IsMatrixLinearExistsPred468 U y κ → U.Below V (U.polynomial_rings_mem_lem_2 y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.deg_ne_lem + (n * V.deg_ne_lem + (V.IsAbsEventuallyPred14 κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.deg_ne_lem - (2 * n + 4) * m ^ n * ((n + 1) * V.IsAbsEventuallyPred14 U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.convex_measure_eq_lem_7024 (κ + (m : ℝ) • U.polynomial_rings_mem_lem_2 y κ v - (1 / 2 : ℝ) • IsSuppAbsLePred y) + η

def IsMatrixLinearExistsPred118 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (y : X → Space2 (d + 2))
  (κ : X → ℝ), IsMatrixLinearExistsPred468 U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : MatrixLinearNs626 X (n + 1)) (l : ℕ), 0 < l →
    U.Below V' ((l : ℝ) • U.polynomial_rings_mem_lem_2 y κ v) → ∃ V, U.Below V (U.polynomial_rings_mem_lem_2 y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.deg_ne_lem / l ^ (n + 1) + c * ((n + 1) * V'.IsAbsEventuallyPred14 U.α / l ^ n) ≤ V.deg_ne_lem

def WittSubspaceNs58 : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def IsMatrixLinearEqPred158 : Prop := CoreArithmeticNs134 → IsMatrixLinearExistsPred442

def IsMatrixLinearEqPred1984 : Prop := CoreArithmeticNs134 → IsMatrixLinearNeZeroPred8

def IsMatrixLinearEqPred102 : Prop := CoreArithmeticNs134 → IsMatrixLinearExistsPred442 → IsMatrixLinearFrequentlyPred4

def IsMatrixLinearEqPred486 : Prop := CoreArithmeticNs134 → IsMatrixLinearExistsPred442 → IsMatrixLinearNeZeroPred8 → IsMatrixLinearFrequentlyPred4 → IsTendstoLePred

def IsMatrixLinearEqPred96 : Prop := CoreArithmeticNs134 → IsMatrixLinearExistsPred442 → IsMatrixLinearNeZeroPred8 → IsMatrixLinearFrequentlyPred4 → IsTendstoLePred → IsMatrixLinearIffPred108

def IsMatrixLinearEqPred1764 : Prop := CoreArithmeticNs134 → ConvexMeasureNs28

def IsMatrixLinearEqPred1872 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → IsMatrixLinearFrequentlyPred4 → IsTendstoLePred → IsMatrixLinearLePred102

def IsMatrixLinearEqPred242 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → IsTendstoAbsEqZeroPred → FinrankSubmoduleStruct22

def IsMatrixLinearEqPred1016 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → IsMatrixLinearExistsPred442 → IsMatrixLinearFrequentlyPred4 → FinrankSubmoduleStruct22 → IsMatrixLinearLePred16

def IsMatrixLinearEqPred316 : Prop := CoreArithmeticNs134 → IsTendstoLePred → IsMatrixLinearIffPred108 → IsMatrixLinearLePred16 → IsMatrixLinearLePred64

def IsMatrixLinearEqPred1354 : Prop := CoreArithmeticNs134 → IsPrimeEqPred

def IsMatrixLinearEqPred1282 : Prop := CoreArithmeticNs134 → PolynomialRingsNs910

def IsMatrixLinearEqPred1638 : Prop := CoreArithmeticNs134 → IsNormExistsPred66 → IsPrimeEqPred → IsIdealLinIndepPrimeExistsPred

def IsMatrixLinearEqPred1952 : Prop := CoreArithmeticNs134 → IsMatrixLinearExistsPred442 → IsMatrixLinearFrequentlyPred4 → IsTendstoLePred → IsMatrixLinearLePred16 → PolynomialRingsNs910 → IsIdealLinIndepPrimeExistsPred → IsMatrixLinearExistsPred244

def IsMatrixLinearEqPred750 : Prop := CoreArithmeticNs134 → IsTendstoLePred → FinrankSubmoduleStruct22 → IsMatrixLinearLePred64 → IsMatrixLinearExistsPred244 → PolynomialRingsLinearNs → DiffDerivStruct → IsSumLePred68

def IsArtinGaloisEqPred162 : Prop := CoreArithmeticNs134 → IsTendstoLePred → FinrankSubmoduleStruct22 → IsMatrixLinearLePred16 → IsSumLePred68 → Dual

def IsMatrixLinearEqPred1566 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → ArtinGaloisDefsNs → MatrixLinearNs1654

def WittSubspaceValuesNs4 : Prop := CoreArithmeticNs134 → IsMatrixLinearFrequentlyPred4 → MatrixLinearNs1654 → CoreArithmeticNs166

def IsMatrixLinearEqPred530 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → IsMatrixLinearFrequentlyPred4 → IsMvpolyPolyExistsPred288

def IsMatrixLinearEqPred1890 : Prop := CoreArithmeticNs134 → IsTendstoLePred → IsMvpolyPolyExistsPred288 → IsMvpolyPolyInjExistsPred12

def IsMatrixLinearEqPred506 : Prop := CoreArithmeticNs134 → IsMvpolyPolyInjExistsPred6

def IsMatrixLinearEqPred1174 : Prop := CoreArithmeticNs134 → IsContEqPred10

def IsMatrixLinearEqPred1520 : Prop := CoreArithmeticNs134 → FinrankSubmoduleStruct22 → Dual → IsMvpolyPolyInjExistsPred12 → IsMvpolyPolyInjExistsPred6 → IsContEqPred10 → CoreArithmeticNs212

def IsMatrixLinearEqPred14 : Prop := CoreArithmeticNs134 → IsContEqPred10 → CoreArithmeticNs640

def IsMatrixLinearEqPred92 : Prop := CoreArithmeticNs134 → IsTendstoLePred → IsMatrixLinearIffPred108 → IsContEqPred10 → CoreArithmeticNs212 → IsMatrixLinearEventuallyPred22

def IsMatrixLinearEqPred1814 : Prop := CoreArithmeticNs134 → PolynomialRingsNs1948 → IsTendstoLePred → IsMatrixLinearLePred102 → IsSumLePred68 → IsContEqPred10 → CoreArithmeticNs640 → IsMatrixLinearEventuallyPred22 → IsMatrixLinearPropPred40

def IsMatrixLinearEqPred614 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → FinrankSubmoduleStruct22 → IsContEqPred10 → ArtinGaloisNs1018

def IsArtinGaloisEqPred580 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → ConvexMeasureNs28 → IsMatrixLinearNeZeroPred8 → IsTendstoLePred → IsMatrixLinearIffPred108 → IsMatrixLinearLePred16 → CoreArithmeticNs166 → IsContEqPred10
    → IsMatrixLinearPropPred40 → ArtinGaloisNs1018 → Core

def IsMatrixLinearEqPred1682 : Prop := CoreArithmeticNs134 → ConvexMeasureNs28 → IsTendstoLePred → IsMatrixLinearIffPred108 → IsMatrixLinearLePred16 → IsMatrixLinearLePred64 → IsPrimeEqPred → PolynomialRingsNs910 →
    IsContEqPred10 → IsMatrixLinearExistsPred118

def IsCoreArithmeticEqPred1986 : Prop := IsTendstoAbsEqZeroPred → WittSubspaceNs58

def PolynomialRingsNs1430 : Prop := CoreArithmeticNs134 → IsTendstoLePred → FinrankSubmoduleStruct22 → IsMatrixLinearLePred16 → IsMatrixLinearLePred64 → IsMatrixLinearExistsPred244 → DiffDerivStruct → IsSumLePred68 →
    Dual → IsContEqPred10 → Core → IsMatrixLinearExistsPred118 → WittSubspaceNs58 → Positivity

structure WittSubspaceNs1034 : Prop where
  val_fld_4258 : IsTendstoAbsEqZeroPred
  IsAbsExistsPred100 : PolynomialRingsLinearNs
  val_fld_3442 : DiffDerivStruct
  witt_subspace_le_lem_306 : IsMatrixLinearEqPred158
  val_fld_2960 : IsMatrixLinearEqPred1984
  val_fld_4584 : IsMatrixLinearEqPred102
  val_fld_806 : IsMatrixLinearEqPred486
  val_fld_3864 : IsMatrixLinearEqPred96
  common : IsMatrixLinearEqPred1764
  val_fld_5936 : IsMatrixLinearEqPred1872
  val_fld_5310 : IsMatrixLinearEqPred242
  abelian_heights_ne_zero_lem_372 : IsMatrixLinearEqPred1016
  val_fld_4920 : IsMatrixLinearEqPred316
  evaluation : IsMatrixLinearEqPred1354
  abelian_heights_exists_lem_166 : IsMatrixLinearEqPred1282
  schemes_curves_prop_of_inj_lem_12 : IsMatrixLinearEqPred1638
  val_fld_6080 : IsMatrixLinearEqPred1952
  val_fld_2430 : IsMatrixLinearEqPred750
  dual : IsArtinGaloisEqPred162
  diamond : IsMatrixLinearEqPred1566
  lowerBound : WittSubspaceValuesNs4
  val_fld_5866 : IsMatrixLinearEqPred530
  val_fld_2656 : IsMatrixLinearEqPred1890
  val_fld_590 : IsMatrixLinearEqPred506
  val_fld_768 : IsMatrixLinearEqPred1174
  star : IsMatrixLinearEqPred1520
  artin_galois_eq_lem_3614 : IsMatrixLinearEqPred14
  val_fld_1280 : IsMatrixLinearEqPred92
  deep : IsMatrixLinearEqPred1814
  artin_galois_eq_lem_1622 : IsMatrixLinearEqPred614
  core : IsArtinGaloisEqPred580
  val_fld_4762 : IsMatrixLinearEqPred1682
  limit : IsCoreArithmeticEqPred1986
  positivity : PolynomialRingsNs1430

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (c : CoreArithmeticNs2632) (x : ArtinGaloisDefsNs) (p : IsNormExistsPred66) (w : PolynomialRingsNs1948) :
    Positivity := by
  have witt_subspace_le_lem_306 := s.witt_subspace_le_lem_306 l
  have val_fld_2960 := s.val_fld_2960 l
  have val_fld_4584 := s.val_fld_4584 l witt_subspace_le_lem_306
  have val_fld_806 := s.val_fld_806 l witt_subspace_le_lem_306 val_fld_2960 val_fld_4584
  have val_fld_3864 := s.val_fld_3864 l witt_subspace_le_lem_306 val_fld_2960 val_fld_4584 val_fld_806
  have common := s.common l
  have val_fld_5936 := s.val_fld_5936 l c val_fld_4584 val_fld_806
  have val_fld_5310 := s.val_fld_5310 l c s.val_fld_4258
  have abelian_heights_ne_zero_lem_372 := s.abelian_heights_ne_zero_lem_372 l c witt_subspace_le_lem_306 val_fld_4584 val_fld_5310
  have val_fld_4920 := s.val_fld_4920 l val_fld_806 val_fld_3864 abelian_heights_ne_zero_lem_372
  have evaluation := s.evaluation l
  have abelian_heights_exists_lem_166 := s.abelian_heights_exists_lem_166 l
  have schemes_curves_prop_of_inj_lem_12 := s.schemes_curves_prop_of_inj_lem_12 l p evaluation
  have val_fld_6080 := s.val_fld_6080 l witt_subspace_le_lem_306 val_fld_4584 val_fld_806 abelian_heights_ne_zero_lem_372 abelian_heights_exists_lem_166 schemes_curves_prop_of_inj_lem_12
  have val_fld_2430 := s.val_fld_2430 l val_fld_806 val_fld_5310 val_fld_4920 val_fld_6080 s.IsAbsExistsPred100 s.val_fld_3442
  have dual := s.dual l val_fld_806 val_fld_5310 abelian_heights_ne_zero_lem_372 val_fld_2430
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l val_fld_4584 diamond
  have val_fld_5866 := s.val_fld_5866 l c val_fld_4584
  have val_fld_2656 := s.val_fld_2656 l val_fld_806 val_fld_5866
  have val_fld_590 := s.val_fld_590 l
  have val_fld_768 := s.val_fld_768 l
  have star := s.star l val_fld_5310 dual val_fld_2656 val_fld_590 val_fld_768
  have artin_galois_eq_lem_3614 := s.artin_galois_eq_lem_3614 l val_fld_768
  have val_fld_1280 := s.val_fld_1280 l val_fld_806 val_fld_3864 val_fld_768 star
  have deep := s.deep l w val_fld_806 val_fld_5936 val_fld_2430 val_fld_768 artin_galois_eq_lem_3614 val_fld_1280
  have artin_galois_eq_lem_1622 := s.artin_galois_eq_lem_1622 l c val_fld_5310 val_fld_768
  have core := s.core l c common val_fld_2960 val_fld_806 val_fld_3864 abelian_heights_ne_zero_lem_372 lowerBound val_fld_768 deep artin_galois_eq_lem_1622
  have val_fld_4762 := s.val_fld_4762 l common val_fld_806 val_fld_3864 abelian_heights_ne_zero_lem_372 val_fld_4920 evaluation abelian_heights_exists_lem_166 val_fld_768
  have limit := s.limit s.val_fld_4258
  have positivity := s.positivity l val_fld_806 val_fld_5310 abelian_heights_ne_zero_lem_372 val_fld_4920 val_fld_6080 s.val_fld_3442 val_fld_2430 dual
    val_fld_768 core val_fld_4762 limit
  exact positivity

end CoreArithmeticNs56
end Arithmetic2.MilnorWood
