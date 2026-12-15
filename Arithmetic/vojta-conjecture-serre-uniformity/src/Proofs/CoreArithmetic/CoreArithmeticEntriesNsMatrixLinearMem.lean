module

public import Proofs.CoreArithmetic.CoreArithmeticEntriesNsCellsCoreArithmeticIff
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsConvexMeasure462
public import Proofs.CoreArithmetic.CoreArithmeticEntriesNsEntriesMatrixEq2122
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026 CoreArithmeticNs3666
variable {K : Type} [Field K] [IsAlgClosed K] {M : ConvexMeasureNs826.{0} K} {m k : ℕ} {S : ConvexMeasureNs906 M} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m)
  {D D' : Data2 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = matrixDef_26 (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.CoreArithmeticNs50 ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : CoreArithmeticNs3616 b (fun v => detDef_18 (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, IsSubmoduleNeZeroPred4 (s : OnePoint K) ((g * (detDef_24 t * detDef_8 β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (detDef_24 t * detDef_8 β)) i j))
include hS hg hg' hy hz hc h₀

theorem matrix_linear_mem_lem_610 {c : ℤ} {x : M.W} (hx : x ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ linearRecurrenceDef ((D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := core_arithmetic_exists_of_abs_lem S hS
  obtain ⟨w, hw, core_arithmetic_eq_lem_15176⟩ := prod_eq_zero_of_coeff_lem hg hx
  have hv' := R.prop_fld_980 s _ g₀ h₀ _ _ (matrix_linear_eq_lem_3204 (R.π i) core_arithmetic_eq_lem_15176)
  have hw' := R.matrix_linear_mem_lem_1148 (z' := convexMeasureDef_462 D') hc (fun v a => hR ▸ matrix_linear_iff_lem_682 S hS (hy v a))
    (fun v a j => hR ▸ core_arithmetic_iff_lem_398.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := matrix_linear_mem_lem_2438 (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, convexMeasureDef_462, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact core_arithmetic_mem_lem_528 S (detDef_18 (l v)) (n v) (hy v a) j hu

theorem prime_exists_lem (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g₀) S.toCoreArithmeticNs506.convexMeasureDef_8).step a ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step a' ≤
    (D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine matrix_linear_iff_lem_1138 fun x ⟨hx, hx'⟩ => ?_
  rw [← convex_measure_eq_lem_5990, convex_measure_eq_lem_3418] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := matrix_linear_iff_lem_1132.1 hx
  have back : x₀ ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := core_arithmetic_iff_lem_398.1 ((convex_measure_ne_zero_lem_98 D (S.ρ g₀⁻¹).1 fun v a => S.convex_measure_mem_lem_422 (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.convex_measure_eq_lem_882 hp).1]
  rw [← supp_sum_mem_lem_58 hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine matrix_linear_le_lem_818 ((D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).anti ?_) (matrix_linear_mem_lem_610 hS hg hg' hy hz hc h₀ back i)
    have := core_arithmetic_le_lem_650 hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem core_arithmetic_ne_zero_lem_72 : D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g₀) S.toCoreArithmeticNs506.convexMeasureDef_8 ⊞₂ D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (prime_exists_lem hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.sum_eq_lem_2154 hp, D.sum_eq_lem_2154 hp, hz, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, S.convex_measure_eq_lem_2406, core_arithmetic_eq_zero_lem_496, mul_zero, zero_add]

omit hc h₀ in
theorem core_arithmetic_eq_of_coprime_sum_lem {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = prodZmodDef_2 n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (coreArithmeticDef_1500 : f * y = f' * x) (s : K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (coeffDef_78 f f' s) ⊞₂ D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := core_arithmetic_exists_of_inj_sum_lem_2 (inj_eq_lem_276 hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := factor_zeros_in_closed_ball (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, coreArithmeticDef_1500]) s
  rw [core_arithmetic_ne_zero_lem_72 hS hg hg' hy hz hc h₀, S.convex_measure_eq_lem_2406, v₀, v₁]
  rfl

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
