module
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsCellsCoreArithmeticIff
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsConvexMeasure462Part2
public import Proofs.CoreArithmetic.CoreArithmeticEntriesNsEntriesMatrixEq2122Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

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
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := prod_eq_zero_of_coeff_lem hg hx
  have core_arithmetic_eq_lem_15176 := R.prop_fld_980 s _ g₀ h₀ _ _ (matrix_linear_eq_lem_3204 (R.π i) hwx)
  rw [hρ, hπ] at core_arithmetic_eq_lem_15176
  refine matrix_linear_mem_lem_2438 (hg' ▸ hg) (R.matrix_linear_mem_lem_1148 hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) core_arithmetic_eq_lem_15176
  · exact hR ▸ matrix_linear_iff_lem_682 S hS (hy v a)
  · exact (hπ i x).symm ▸ matrix_linear_le_lem_818 ((hy v a).1 i) (matrix_linear_iff_lem_1132.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, convexMeasureDef_462, hz, ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2]
    convert core_arithmetic_mem_lem_528 S (detDef_18 (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem prime_exists_lem (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g₀) S.toCoreArithmeticNs506.convexMeasureDef_8).step a ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step a' ≤
      (D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.toCoreArithmeticNs170.matrixLinearDef_1282 => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine matrix_linear_iff_lem_1138 fun y hy' => ?_
  have h₁ := matrix_linear_le_lem_818 inf_le_left hy'
  rw [← convex_measure_eq_lem_5990, convex_measure_eq_lem_3418] at h₁
  obtain ⟨u, hu, rfl⟩ := matrix_linear_iff_lem_1132.1 h₁
  have hu' : u ∈ linearRecurrenceDef ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := matrix_linear_le_lem_818 ((convex_measure_ne_zero_lem_98 D (S.ρ g₀⁻¹).1 fun v a => S.convex_measure_mem_lem_422 (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (matrix_linear_iff_lem_1132.2 ⟨_, matrix_linear_le_lem_818 inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.convex_measure_eq_lem_4358, ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, Int.ceil_intCast] using this
  rw [← supp_sum_mem_lem_58 hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine matrix_linear_le_lem_818 ((D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).anti ?_) (matrix_linear_mem_lem_610 hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [core_arithmetic_le_lem_650 hu h0, Int.le_ceil a']

theorem core_arithmetic_ne_zero_lem_72 :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g₀) S.toCoreArithmeticNs506.convexMeasureDef_8 ⊞₂ D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (prime_exists_lem hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, core_arithmetic_eq_zero_lem_806, ← S.convex_measure_eq_lem_1784, D.sum_eq_lem_2154 hp, D'.sum_eq_lem_2154 hp, hz, core_arithmetic_eq_zero_lem_496]

omit hc h₀ in
theorem core_arithmetic_eq_of_coprime_sum_lem {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = prodZmodDef_2 n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (coreArithmeticDef_1500 : f * y = f' * x) (s : K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (coeffDef_78 f f' s) ⊞₂ D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := core_arithmetic_exists_of_inj_sum_lem_2 (inj_eq_lem_276 hg) hG h h' hd
  have hcol : matrix_linear_eq_of_mvpoly_poly_lem_274 f * g 1 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, coreArithmeticDef_1500]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := factor_zeros_in_closed_ball hf hcol s
  rw [core_arithmetic_ne_zero_lem_72 hS hg hg' hy hz hc h₀, S.convex_measure_eq_lem_2406, f₀, f₁]; rfl

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
