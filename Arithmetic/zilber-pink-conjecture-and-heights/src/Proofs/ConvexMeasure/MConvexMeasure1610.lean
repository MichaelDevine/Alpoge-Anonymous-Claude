import Proofs.ConvexMeasure.MConvexMeasurePrime
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearLe
import Proofs.CoreArithmetic.MCoreArithmeticNe
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
import Proofs.ConvexMeasure.CoreArithmeticNs3740ConvexMeasureNs246
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720 MeasureTheory RealInnerProductSpace
open W (CoreArithmeticNs4008 artin_galois_iff_lem_86 coreArithmeticDef_224 ConvexMeasureGenNs MatrixLinearReductionNs)
open MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 (PolynomialRingsNs1260)
open H.PolynomialRingsNs296 (polynomial_rings_mem_lem_548)
theorem convex_measure_prop_lem_1610 (tensorKronecker : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (num : MatrixLinearNs1174) (matrix_sum_eq_zero_lem_18 : MatrixLinearNs1074) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (tr : ArtinGaloisNs3102) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (schemes_curves_eq_lem_1218 : AnalyticSubmoduleStruct)
    (matrix_linear_eq_lem_1756 : IsMatrixLinearExistsPred252) (convex_measure_eq_lem_7024 : ConvexMeasureNs246) (cen : MatrixLinearNs1590) : MatrixLinearNs2126 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, core_arithmetic_eq_lem_13896, sumDef_200⟩ := cut.matrix_linear_eq_lem_14106
  obtain ⟨r, hr, matrix_le_lem_74, Z₀, T₀, hz⟩ := prime_exists_lem_38 core_arithmetic_eq_lem_13896
  obtain ⟨matrix_linear_eq_lem_12938, complexAnalyticDef_134⟩ := core_arithmetic_exists_of_prime_norm_lem_6 T₀ hz
  obtain ⟨d, mvpolyPolyDef_720⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_le_lem_1554 num cen s₀ sumDef_200 n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, matrix_sum_eq_zero_lem_18⟩ := matrix_sum_eq_zero_lem_18 n
  obtain ⟨combinatoricsGraphDef_634, convex_measure_eq_lem_7024⟩ := convex_measure_eq_lem_7024 n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_810 n r d c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh idealDef_134 => ?_⟩
  obtain ⟨Z', ν, T, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := complexAnalyticDef_134 D ι X b
  replace mvpolyPolyDef_720 := mvpolyPolyDef_720 D ι X sp le b
  replace matrix_sum_eq_zero_lem_18 := matrix_sum_eq_zero_lem_18 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := convex_measure_eq_lem_7024 D X le sp b.2.2.2.2.1
  have hu := fun α => core_arithmetic_mem_of_coprime_lem_2 (r := r) (α := α) (by omega) fun α q => sum_eq_lem_2258 D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize coreArithmeticDef_224 ι y₀ = y at mvpolyPolyDef_720 idealDef_134 ⊢
  have hy := mvpolyPolyDef_720.1
  have nn : ∀ v, 0 ≤ euclid_norm_eq_lem_8 D y v := fun v => (matrix_linear_mem_lem_2604 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + combinatoricsGraphDef_634) ^ c1 * E + 1) * (1 + combinatoricsGraphDef_634) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ combinatoricsGraphDef_634 = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, derivDef_10 D x' x ≤ combinatoricsGraphDef_634 ^ 2 → ∀ v, 0 ≤ euclid_norm_eq_lem_8 D x' v → euclid_norm_eq_lem_8 D x v ≤ ((1 + combinatoricsGraphDef_634) ^ c1 : ℕ) ^ 2 * euclid_norm_eq_lem_8 D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg combinatoricsGraphDef_634, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have core_arithmetic_eq_lem_10620 : ∀ (Z' : ℕ) x, MatrixLinearReductionNs D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ 1 →
      1 ≤ W * derivDef_10 D x (arithmeticAction γ x) := fun Z' x a l γ m n => (((matrix_sum_eq_zero_lem_18 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((matrix_linear_mem_lem_2604 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, polynomial_rings_le_lem_1128⟩ := convex_measure_prop_of_prime_norm_lem (mvpolyPolyDef_390 matrix_linear_exists_lem_470 sqrtNormIntegralDef) schemes_curves_eq_lem_1218 matrix_linear_eq_lem_1756 sp matrix_le_lem_74 T n1 polynomial_rings_not_lem_24 convexMeasureDef_106 hu hy ⟨h, hh⟩ (c := combinatoricsGraphDef_634) (V := (X + Z + 2) ^ combinatoricsGraphDef_634)
    (R := (1 + combinatoricsGraphDef_634) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (polynomial_rings_eq_lem_90 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((tensorKronecker D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [core_arithmetic_eq_lem_16088] at this
        exact this (nn v)
      exact (MatrixLinearNs1216.PolynomialRingsNs1260.submodule_eq_of_matrix_lem_4 (polynomial_rings_eq_lem_90 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ core_arithmetic_eq_lem_10620 _ y mvpolyPolyDef_720 (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ core_arithmetic_eq_lem_10620 Z _ idealDef_134 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨det_card_eq_lem_14 a1, hu α a1, (core_arithmetic_eq_of_norm_lem_6 a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ matrix_linear_eq_lem_12938) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ matrix_linear_eq_lem_12938 ≤ (4 * Y) ^ (matrix_linear_eq_lem_12938 * 4) * (X + Z + 2) ^ matrix_linear_eq_lem_12938 := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((polynomial_rings_le_lem_1608 g _ a2).trans (by exact_mod_cast this)) 1
  have CoreArithmeticNs3744 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have CoreArithmeticNs3124 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_1128 v) CoreArithmeticNs3124).trans (mul_assoc _ _ (euclid_norm_eq_lem_8 D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end PureShimura.CoreArithmeticNs3740.M
