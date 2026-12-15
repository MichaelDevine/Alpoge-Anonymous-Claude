import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearPred4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open scoped Classical
def MatrixLinearNs1018 : Prop := IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 3) k₀ u₀ ∧ (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, ConvexMeasureCellNs8 D Γ Y → SchemesCurvesNs922 D B (t i) l → CoreArithmeticStepNs2 D Γ l k f → (∃ C', ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (norm_integral_eq_of_measurable_lem D k f '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) C → ∃ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f) y)
theorem MatrixLinearNs1018.core_arithmetic_eq_lem_15082 : MatrixLinearNs1018  → IsLogExpExistsPred4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1018.coe : Coe (MatrixLinearNs1018 ) (IsLogExpExistsPred4 ) := ⟨MatrixLinearNs1018.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2184 : Prop := IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X y t => ContainsSpecialLinear D ∧ MatrixLinearReductionNs D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0) ∧
  ∀ i, D.MatrixLinearNs62 D (t i) ∧ t i * t i = 1 ∧ coreArithmeticDef_224 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, SchemesCurvesNs922 D B (t i) l → D.MatrixLinearNs62 D l ∧ l * l = 1 ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) l
theorem MatrixLinearNs2184.core_arithmetic_eq_lem_15082 : MatrixLinearNs2184  → IsSubmoduleExistsPred8  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2184.coe : Coe (MatrixLinearNs2184 ) (IsSubmoduleExistsPred8 ) := ⟨MatrixLinearNs2184.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1246 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ B α y T, D.MatrixLinearNs62 D α → IsMatrixMatrixExistsPred24 B α → CoreArithmeticNs1730 D (artin_galois_iff_lem_86 α) ∧ D.MatrixLinearNs62 D α⁻¹ ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) α⁻¹ ∧
  (MatrixLinearReductionNs D T y → MatrixLinearReductionNs D ((X + B + T + 2) ^ c) (coreArithmeticDef_224 α y)) ∧ (IsMultiplicativeSpectrumPoint D T y → IsMultiplicativeSpectrumPoint D ((X + B + T + 2) ^ c) (coreArithmeticDef_224 α y)) ∧
    (B = 1 → IsMatrixMatrixExistsPred24 1 α⁻¹ → (MatrixLinearReductionNs D T y → MatrixLinearReductionNs D T (coreArithmeticDef_224 α y)) ∧ (IsMultiplicativeSpectrumPoint D T y → IsMultiplicativeSpectrumPoint D T (coreArithmeticDef_224 α y)))
theorem MatrixLinearNs1246.core_arithmetic_eq_lem_15082 : MatrixLinearNs1246  → IsMatrixLinearEqPred678  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1246.coe : Coe (MatrixLinearNs1246 ) (IsMatrixLinearEqPred678 ) := ⟨MatrixLinearNs1246.core_arithmetic_eq_lem_15082⟩
end PureShimura.MatrixLinearNs1676
