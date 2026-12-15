import Proofs.CoreArithmetic.UCoreArithmeticEqPart4
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {T C : ℕ} {x y h : IsPolynomialRingsEqPred490 D.n ℝ} {t : CoreArithmeticNs1920 D.n ℚ}
theorem core_arithmetic_eq_lem_20174 : MatrixLinearNs1252 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => core_arithmetic_eq_lem_24206 c s a.1⟩
theorem core_arithmetic_eq_lem_16286 (u : MatrixLinearNs1356) : MatrixLinearNs1016 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, witt_subspace_eq_lem_336, deriv_norm_integral_le_lem_2⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (det_mem_lem_34 a).1
  have e := core_arithmetic_eq_lem_24206 le_rfl S r ⟨q, q0, by omega, deriv_norm_integral_le_lem_2⟩ m.2
  obtain ⟨P, b, ψ, -, K, mvpolyPolyMvpolyDef_202⟩ := log_exists_lem_38 S
  refine ⟨x, ⟨K.1, ?_⟩, K.IsConvexMeasureLePred100 (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := core_arithmetic_le_lem_536 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [mvpolyPolyMvpolyDef_202, abs_le_of_sum_lem] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have matrix_linear_le_lem_2088 : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have linear_recurrence_eq_lem_486 := (polynomial_rings_le_lem_834 S k y).trans (artin_galois_le_lem_212 Y (artin_galois_le_lem_212 Y (i := 1) (by rw [pow_one]; linarith) matrix_linear_le_lem_2088 T.cast_nonneg)
    ((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 m.1)).trans (matrix_linear_le_lem_1394 l Y)) ((matrix_linear_le_lem_368 m.1).complex_analytic_le_lem_20 _))
  have linear_recurrence_eq_lem_500 := core_arithmetic_eq_lem_14088 Y linear_recurrence_eq_lem_486 (((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 K.1)).trans (matrix_linear_le_lem_1394 l Y)).trans (computable_le_lem_16 Y (by omega)))
  rw [derivDef_10, matrix_linear_eq_zero_lem_976]
  linarith [core_arithmetic_eq_lem_14088 Y linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_500, (matrix_linear_le_lem_368 K.1).tensor_liouville_eq_lem_36 y x]
theorem core_arithmetic_eq_lem_9864 : IsMatrixLinearEqPred572 := fun _ u _ => core_arithmetic_eq_lem_16286 u
end PureShimura.CoreArithmeticNs3740.U
