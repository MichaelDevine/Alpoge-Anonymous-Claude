import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearPred4
import Proofs.CoreArithmetic.WCoreArithmeticNs3128
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric
section
variable (D : PolynomialRingsNs280)
end
def IsMatrixLinearLePred152 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (P : ℕ → PolynomialRingsNs280 → Prop) : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (Sₜ)) h_step_hyp_11836 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => 0 < c ∧ ∀ D : PolynomialRingsNs280, D.n ≤ n → P c D
def MatrixLinearNs1174 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c) ≤ 1 ∧
  1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ c ∧ (∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ c * euclid_norm_eq_lem_8 D y v) ∧
  (∀ T : ℝ, (∀ v, euclid_norm_eq_lem_8 D x v ≤ T * euclid_norm_eq_lem_8 D y v) → 0 ≤ T → derivDef_10 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (derivDef_10 D y x) ∧ euclid_norm_eq_lem_8 D y y ≤ c ∧
  ∀ v w, euclid_norm_eq_lem_8 D y (ad D.L ℝ v *ᵥ w) ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w ∧ (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w) ^ 2 ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w
theorem MatrixLinearNs1174.core_arithmetic_eq_lem_15082 : MatrixLinearNs1174  → CoreArithmeticNs938  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1174.coe : Coe (MatrixLinearNs1174 ) (CoreArithmeticNs938 ) := ⟨MatrixLinearNs1174.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs936 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ t y, MatrixLinearNs92 D t y → ∃ d ≤ deriv_eq_zero_lem D, (t = 1 → d = deriv_eq_zero_lem D) ∧ ∃ β χ, CoreArithmeticNs812 c D t y (d := d) β χ
theorem MatrixLinearNs936.core_arithmetic_eq_lem_15082 : MatrixLinearNs936  → IsPolynomialRingsNeZeroPred40  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs936.coe : Coe (MatrixLinearNs936 ) (IsPolynomialRingsNeZeroPred40 ) := ⟨MatrixLinearNs936.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred1160 : Prop := ArtinGaloisStruct496 → MatrixLinearNs1174 → MatrixLinearNs936 → CoreArithmeticNs3128
def MatrixLinearNs2906 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ derivDef_10 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivDef_10 D y y') →
    ∑ y ∈ s, √(rho D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem MatrixLinearNs2906.core_arithmetic_eq_lem_15082 : MatrixLinearNs2906  → artinGaloisDef_846  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2906.coe : Coe (MatrixLinearNs2906 ) (artinGaloisDef_846 ) := ⟨MatrixLinearNs2906.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred292 : Prop := ArtinGaloisStruct496 → MatrixLinearNs1174 → IsCardNePred2 → MatrixLinearNs2906
def MatrixLinearNs1074 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ (M Z : ℕ) y, MatrixLinearReductionNs D Z y → (∃ P : matrixLinearDef_768 D.n, ∀ i, euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * derivDef_10 D y (arithmeticAction γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + derivDef_10 D y (arithmeticAction γ y)) ^ c
theorem MatrixLinearNs1074.core_arithmetic_eq_lem_15082 : MatrixLinearNs1074  → IsConvexMeasureExistsPred44  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1074.coe : Coe (MatrixLinearNs1074 ) (IsConvexMeasureExistsPred44 ) := ⟨MatrixLinearNs1074.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred1070 : Prop := ArtinGaloisStruct496 → MatrixLinearNs1174 → MatrixLinearNs2906 → MatrixLinearNs1074 → MatrixLinearNs954
def MatrixLinearNs1590 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => IsField (Algebra.adjoin ℚ (IsMvpolyPolyExistsPred54 D)) ∧ ∃ S : Set (CoreArithmeticNs1920 D.n ℤ),
  (Submodule.span ℚ (PolynomialRingsNs1684.matrixMatrixDef_106 '' S) : Set (CoreArithmeticNs1920 D.n ℚ)) = IsMvpolyPolyExistsPred54 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    euclid_norm_eq_lem_8 D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * euclid_norm_eq_lem_8 D y v
theorem MatrixLinearNs1590.core_arithmetic_eq_lem_15082 : MatrixLinearNs1590  → IsSubmoduleExistsPred28  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1590.coe : Coe (MatrixLinearNs1590 ) (IsSubmoduleExistsPred28 ) := ⟨MatrixLinearNs1590.core_arithmetic_eq_lem_15082⟩
end PureShimura.CoreArithmeticNs3740
