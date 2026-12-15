import Proofs.ConvexMeasure.MilnorWoodArtinGaloisDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef ConvexMeasureNs814)

variable {X : Type} {n d : ℕ}

def witt_subspace_eq_of_mvpoly_poly_lem (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) : Set (Space2 n) := {ζ | ∀ i, ‖ζ i - h_step_hyp_11688 i‖ < ρ i}

def MatrixLinearNs72 {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def abelian_heights_eq_lem_3072 {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure ArtinGaloisNs88 (X : Type) (n : ℕ) where
  V : MatrixLinearNs626 X n
  J : X → ℂ
  c : Space2 n
  r : ℝ
  ι : Space2 n → X

namespace ArtinGaloisNs88
variable (T : ArtinGaloisNs88 X n)

def matrix_linear_prop_of_mvpoly_poly_lem_2 : Set (Space2 n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def SchemesCurvesNs26 (φ : X → ℝ) (l : Space2 n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def IdealSuppSchemeStruct (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.matrix_linear_prop_of_mvpoly_poly_lem_2 ∧ T.SchemesCurvesNs26 φ l

def CombinatoricsGraphNs832 (y : X → Space2 d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : Space2 n → Space2 d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖abelian_heights_eq_lem_3072 (Y ζ)‖ ∧ ‖abelian_heights_eq_lem_3072 (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def ConvexMeasureNs1992 [TopologicalSpace X] (U : MatrixLinearNs626 X n) : Prop := U.IsCoeffEqZeroPred6 T.V T.J ∧ 0 < T.r ∧ T.V.IsDiffOnDiffMemPred T.matrix_linear_prop_of_mvpoly_poly_lem_2 T.ι

end ArtinGaloisNs88

variable [TopologicalSpace X]

def CoreArithmeticNs150 {N : ℕ} (U : MatrixLinearNs626 X n) (T : Fin N → ArtinGaloisNs88 X n) : Prop := (∀ γ, (T γ).ConvexMeasureNs1992 U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure IsAbsExistsPred288 {N : ℕ} (U : MatrixLinearNs626 X n) (y : X → Space2 d) (κ : X → ℝ) (T : Fin N → ArtinGaloisNs88 X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : CoreArithmeticNs150 U T
  free : U.MatrixLinearNs220 (κ + (c : ℝ) • U.α)
  artin_galois_prop_lem_1672 : ∀ γ, U.ComplexAnalyticNs154 (σ γ)
  schemesCurvesDef_338 : ∀ γ, (T γ).SchemesCurvesNs26 U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).CombinatoricsGraphNs832 y (a γ)
  canonical : ∀ γ, (T γ).SchemesCurvesNs26 κ fun ζ => (T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ
  combinatoricsGraphDef_72 : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + matrixNormSumDef ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def IsMvpolyPolyConvexNeZeroPred : Prop := ∀ (n : ℕ) (O : Set (Space2 n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : Space2 n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def IsMvpolyPolyDiffOnNeZeroPred : Prop := ∀ (n : ℕ) (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : Space2 n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval h_step_hyp_11688 Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F h_step_hyp_11688‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def IsAbsExistsPred272 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (V : Fin N → MatrixLinearNs626 X n)
  (J : Fin N → X → ℂ), U.IsMatrixLinearEqPred1430 → (∀ γ, U.IsCoeffEqZeroPred6 (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.AbelianHeightsNs8 π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def IsMvpolyPolyContNeZeroPred : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : MatrixLinearNs626 X n)
  (y : X → Space2 d) (π : X' → X) (O : Set (Space2 n)) (ι : Space2 n → X) (Y : Space2 n → Space2 d) (h_step_hyp_11688 : Space2 n) (z₀ : X'),
  V.AbelianHeightsNs8 π e → IsContInjExistsPred y π → IsOpen O → Convex ℝ O → V.IsDiffOnDiffMemPred {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  h_step_hyp_11688 ∈ O → MvPolynomial.eval h_step_hyp_11688 V.Δ ≠ 0 → π z₀ = ι h_step_hyp_11688 →
    ∃ τ, (V.pull π).IsDiffOnDiffMemPred {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ h_step_hyp_11688 = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def IsContExpNormExistsPred2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (T : ArtinGaloisNs88 X n) (φ : X → ℝ),
  U.IsMatrixLinearEqPred1430 → T.ConvexMeasureNs1992 U → ContinuousOn φ U.Ω → T.IdealSuppSchemeStruct φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) (τ : Space2 n → X'), U.AbelianHeightsNs8 π e →
    (U.pull π).ComplexAnalyticNs154 f → (U.pull π).mass_2 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → h_step_hyp_11688 ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 → witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).IsDiffOnDiffMemPred (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2) τ →
    (∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2, π (τ ζ) = T.ι ζ) →
      ‖f (τ h_step_hyp_11688)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_step_hyp_11688)) * ‖T.J (T.ι h_step_hyp_11688)‖ ^ 2

def IsConvexMeasurePropPred4 (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], MatrixLinearNs626 X n → (X → Space2 (d + 2)) → (X → ℝ) →
    (Fin N → ArtinGaloisNs88 X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : X → Space2 (d + 2)) (κ : X → ℝ)
    (T : Fin N → ArtinGaloisNs88 X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.IsMatrixLinearEqPred1430 → U.IsContInjEqZeroPred y →
      IsAbsExistsPred288 U y κ T σ a c → P U y κ T c

def IsContEqPred6 : Prop := IsConvexMeasurePropPred4 fun U y κ T _ => ∀ v,
  U.ConvexMeasureAlgebraNs (U.polynomial_rings_mem_lem_2 y κ v) ∧ ContinuousOn (U.polynomial_rings_mem_lem_2 y κ v) U.Ω ∧ ∀ γ, (T γ).IdealSuppSchemeStruct (U.polynomial_rings_mem_lem_2 y κ v)

def IsContNormIntegralLtPred : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (T : Fin N → ArtinGaloisNs88 X n) (G : X → ℝ),
  U.IsMatrixLinearEqPred1430 → CoreArithmeticNs150 U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.mass_2 (fun x => ENNReal.ofReal (G x)) < ⊤

def IsNormProdIntegralLtPred : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : Space2 n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖MatrixLinearNs72 a ζ‖ ^ 2) < ⊤

def CombinatoricsGraphNs1060 : Prop := IsConvexMeasurePropPred4 fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * matrixLinearDef_20 y x))) < ⊤

def IsMatrixLinearEqZeroPred38 : Prop := IsConvexMeasurePropPred4 fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.AbelianHeightsNs8 π e → IsContInjExistsPred y π →
    (U.pull π).matrix_linear_eventually_lem_2 (U.polynomial_rings_mem_lem_2 y κ v ∘ π) ⊆ (U.pull π).core_arithmetic_eq_lem_244 ((κ + U.polynomial_rings_mem_lem_2 y κ v) ∘ π)

def IsExpNormExistsPred24 : Prop := IsConvexMeasurePropPred4 fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • U.polynomial_rings_mem_lem_2 y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.ComplexAnalyticNs154 f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.polynomial_rings_mem_lem_2 y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      cont_measurable_norm_eq_lem s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def IsContExpNormExistsPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.IsMvpolyPolyAbsNeZeroPred2 → U.ConvexMeasureAlgebraNs φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.ComplexAnalyticNs154 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.ComplexAnalyticNs154 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def AbelianHeightsNs4 : Prop := IsConvexMeasurePropPred4 fun U y κ _ _ => U.WittSubspaceNs614 y κ

def IsConvexMeasureEqPred174 : Prop := ConvexMeasureNs814 → IsDiffOnDiffNormExistsPred14 → IsMvpolyPolyConvexNeZeroPred → IsMvpolyPolyDiffOnNeZeroPred
def IsConvexMeasureEqPred246 : Prop := CoreArithmeticNs134 → IsAbsExistsPred272
def IsConvexMeasureEqPred6 : Prop := IsMvpolyPolyConvexNeZeroPred → IsMvpolyPolyContNeZeroPred
def IsConvexMeasureEqPred202 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDiffOnNeZeroPred → IsContExpNormExistsPred2
def IsConvexMeasureEqPred140 : Prop := CoreArithmeticNs134 → IsContEqPred6
def IsConvexMeasureEqPred64 : Prop := CoreArithmeticNs134 → IsAbsExistsPred272 → IsContNormIntegralLtPred
def IsConvexMeasureEqPred22 : Prop := CoreArithmeticNs134 → IsContEqPred6 → IsContNormIntegralLtPred → IsNormProdIntegralLtPred → CombinatoricsGraphNs1060
def IsMatrixLinearEqPred1818 : Prop := CoreArithmeticNs134 → IsAbsExistsPred272 → IsMvpolyPolyContNeZeroPred → IsContExpNormExistsPred2 → IsContEqPred6 → IsMatrixLinearEqZeroPred38
def IsConvexMeasureEqPred242 : Prop := CoreArithmeticNs134 → IsNormExistsPred66 → IsAbsExistsPred272 → IsContExpNormExistsPred2 → IsContEqPred6 → IsExpNormExistsPred24
def IsConvexMeasureEqPred8 : Prop := CoreArithmeticNs134 → IsContExpNormExistsPred
def IsConvexMeasureEqPred90 : Prop := CoreArithmeticNs134 → IsAbsExistsPred272 → IsContEqPred6 → CombinatoricsGraphNs1060 → IsMatrixLinearEqZeroPred38 → IsExpNormExistsPred24 → IsContExpNormExistsPred → AbelianHeightsNs4

theorem submodule_eq_lem_106 (artin_galois_prop_lem_1672 : ConvexMeasureNs814) (connected : IsMvpolyPolyConvexNeZeroPred) (mean : IsConvexMeasureEqPred174) (common : IsConvexMeasureEqPred246)
    (lift : IsConvexMeasureEqPred6) (bound : IsConvexMeasureEqPred202) (comb : IsConvexMeasureEqPred140) (cover : IsConvexMeasureEqPred64)
    (integral : IsNormProdIntegralLtPred) (finite : IsConvexMeasureEqPred22) (combinatoricsGraphDef_72 : IsMatrixLinearEqPred1818) (h_step_hyp_58884 : IsConvexMeasureEqPred242) (limit : IsConvexMeasureEqPred8)
    (canonical : IsConvexMeasureEqPred90) (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) (point : IsNormExistsPred66) : AbelianHeightsNs4 :=
  have hc := common witt_subspace_eq_of_mvpoly_poly_lem_350
  have hb := bound witt_subspace_eq_of_mvpoly_poly_lem_350 (mean artin_galois_prop_lem_1672 witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_2378 connected)
  canonical witt_subspace_eq_of_mvpoly_poly_lem_350 hc (comb witt_subspace_eq_of_mvpoly_poly_lem_350) (finite witt_subspace_eq_of_mvpoly_poly_lem_350 (comb witt_subspace_eq_of_mvpoly_poly_lem_350) (cover witt_subspace_eq_of_mvpoly_poly_lem_350 hc) integral)
    (combinatoricsGraphDef_72 witt_subspace_eq_of_mvpoly_poly_lem_350 hc (lift connected) hb (comb witt_subspace_eq_of_mvpoly_poly_lem_350)) (h_step_hyp_58884 witt_subspace_eq_of_mvpoly_poly_lem_350 point hc hb (comb witt_subspace_eq_of_mvpoly_poly_lem_350)) (limit witt_subspace_eq_of_mvpoly_poly_lem_350)

end Arithmetic2.MilnorWood.MatrixLinearNs110
