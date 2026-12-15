import Proofs.PolynomialRings.CoreArithmeticNs2162Value2
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)

def IsPolynomialRingsPropPred54 {X ι : Type} [TopologicalSpace X] (U : MatrixLinearNs626 X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.IsConvexMeasurePropPred2 β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ IsLogNormAbsEventuallyPred (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def MvpolyPolyCardStruct80 : Prop := ∀ (g n : ℕ) (M M' : ℂ → SchemesCurvesNs12 ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).wittSubspaceDef_20 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).card_le_of_prime_lem_16 = (M' 0).card_le_of_prime_lem_16 ∧ (M' s).CoreArithmeticModelNs) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).IsForm (M 0).card_le_of_prime_lem_16 ∧ ∃ Φ, (M s).MatrixLinearNs62 (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M 0).toCoreArithmeticNs2430) ^ j * (M s).val i j‖ ≤ B

def IsDetNormSumEventuallyPred : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → SchemesCurvesNs12 ℂ g n), 0 < g → IsModel M N e M' →
  (∀ s, (M s).IsForm (M 0).card_le_of_prime_lem_16 ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : WittSubspaceNs16 n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).wittSubspaceDef_20 p‖ * ‖s‖ ^ (p.mvpolyPolyIdealDef.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, IsSumMatrixLtPred (M s).toCoreArithmeticNs2430 H →
      c * ‖s‖ ^ (2 * ((∑ a, nat_deg_exists_lem_2 (M 0).toCoreArithmeticNs2430 a : ℕ) * (e / N) - v)) ≤ H.det.re

def MatrixLinearNs2712 : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X 1)
  (M : X → SchemesCurvesNs12 ℂ g n) (ψ : X → ℝ), 0 < g → U.IsMvpolyPolyAbsNeZeroPred2 → (∀ p, U.MatrixLinearNs1264 fun x => (M x).wittSubspaceDef_20 p) →
  (∀ x, (M x).IsForm S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∃ N e M', IsModel (M ∘ σ) N e M' ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N)) →
    IsPolynomialRingsPropPred54 U ψ (fun p x => (M x).wittSubspaceDef_20 p) (fun p => p.mvpolyPolyIdealDef.toNat) (∑ i ∈ S₀, i)

def ContainsSpecialLinear : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs ψ → (∀ p, U.MatrixLinearNs1264 (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : MatrixLinearNs626 X 1, C.IsMvpolyPolyAbsNeZeroPred2 → (∀ f, U.MatrixLinearNs1264 f → C.MatrixLinearNs1264 f) →
    (∀ σ, C.IsMvpolyPolyCoeffEqZeroPred2 σ → U.IsMvpolyPolyCoeffEqZeroPred2 σ) → IsPolynomialRingsPropPred54 C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.EffectiveForm ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def IsIdealExistsPred66 : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.IsMatrixLinearEqPred1430 → (∀ p, U.MatrixLinearNs1264 (c p)) → IsPolynomialRingsPropPred54 U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure IsMvpolyPolyDegLtPred4 : Prop where
  blocks : WittSubspaceLawsNs2.IsMvpolyPolyDegLtPred4
  val_fld_4122 : WittSubspaceLawsNs2.IsContMatrixAbsExistsPred2
  val_fld_1956 : WittSubspaceLawsNs2.CoreArithmeticStruct482
  val_fld_5924 : WittSubspaceLawsNs2.IsDetEventuallyPred2
  val_fld_6536 : WittSubspaceLawsNs2.AbelianHeightsNs86
  val_fld_766 : WittSubspaceLawsNs2.IsMatrixDetNormExistsPred14
  positive : WittSubspaceLawsNs2.IsMvpolyPolySumNeZeroPred
  IdealSurjStruct2 : WittSubspaceLawsNs2.IsLinearRecurrenceExistsPred22
  val_fld_4366 : WittSubspaceStruct108
  points : CoreArithmeticStruct500

def IsCoreArithmeticEqPred2232 : Prop := IsMvpolyPolyDegLtPred4 → MvpolyPolyCardStruct80

def IsLinearRecurrenceEqPred56 : Prop := IsMvpolyPolyDegLtPred4 → MvpolyPolyCardStruct80 → IsDetNormSumEventuallyPred

def IsLinearRecurrenceEqPred232 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsDetNormSumEventuallyPred → MatrixLinearNs2712

def IsCoreArithmeticEqPred3038 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ContainsSpecialLinear

def IsCoreArithmeticEqPred2928 : Prop := CoreArithmeticNs134 → IsIdealExistsPred66

def IsCoreArithmeticEqPred1190 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → MatrixLinearNs2712 → ContainsSpecialLinear → IsIdealExistsPred66 → IsLogSumExistsPred

structure WittSubspaceNs1034 : Prop where
  coreArithmeticDef_1096 : IsCoreArithmeticEqPred2232
  IsPolyCoeffNatDegLePred4 : IsLinearRecurrenceEqPred56
  matrixLinearDef_792 : IsLinearRecurrenceEqPred232
  matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticEqPred3038
  constant : IsCoreArithmeticEqPred2928
  core_arithmetic_eq_lem_3432 : IsCoreArithmeticEqPred1190

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (e : IsMvpolyPolyDegLtPred4) :
    IsLogSumExistsPred := by
  have coreArithmeticDef_1096 := s.coreArithmeticDef_1096 e
  have IsPolyCoeffNatDegLePred4 := s.IsPolyCoeffNatDegLePred4 e coreArithmeticDef_1096
  have matrixLinearDef_792 := s.matrixLinearDef_792 l e IsPolyCoeffNatDegLePred4
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := s.matrix_linear_mem_of_mvpoly_poly_lem_134 l e
  have constant := s.constant l
  have core_arithmetic_eq_lem_3432 := s.core_arithmetic_eq_lem_3432 l e matrixLinearDef_792 matrix_linear_mem_of_mvpoly_poly_lem_134 constant
  exact core_arithmetic_eq_lem_3432

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10
