import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786ConvexMeasureExists
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrime

open scoped NNReal BigOperators
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.HeightTransfer
open Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

theorem transfer : HeightTransfer := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
  obtain ⟨h_eq_hyp_1952, h_step_hyp_52312, h_eq_hyp_4446⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.suppSumDef P y y' with hB
  have hsum := PlacedTensorLiouville.Heights.CombinatoricsGraphNs786.log_sum_le_of_prime_lem_20 d S.hA S.one_le polynomial_rings_eq_lem_7266 h_eq_hyp_1952 ly h_step_hyp_52312 B
  have hD0 := d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952)
  have hη := S.val_fld_6058
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.suppSumDef P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := PlacedTensorLiouville.Heights.CoreArithmeticNs3990.log_le_of_prime_lem_18 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · unfold ConvexMeasureNs412.coreArithmeticDef_1400
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.suppSumDef P y y' ≤ S.η := not_lt.1 fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := convex_measure_iff_lem_166.2 ly
    have h_measurable_hyp := convex_measure_iff_lem_166.2 h_step_hyp_52312
    obtain ⟨h1, h2⟩ := d.convex_measure_le_of_prime_lem_20 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 my h_measurable_hyp P
    have c0 := MatrixLinearNs110.matrix_linear_le_lem_1636 P y y'
    have h_step_hyp_14068 : (0 : ℝ) ≤ S.CombinatoricsGraphNs470 := Nat.cast_nonneg _
    have h_le_hyp_5690 : 0 ≤ 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := by positivity
    have matrix_linear_mem_lem_1702 : S.mvpoly_poly_eq_lem_4 ^ 2 = 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := Real.sq_sqrt h_le_hyp_5690
    have h_le_hyp_9902 : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
    have key : 8 * (S.CombinatoricsGraphNs470 : ℝ) * A.suppSumDef P y y' ≤ 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2'
    have d0 := dist_nonneg (x := A.primeDef_126 P y) (y := A.primeDef_126 P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y')
          = √(dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.mvpoly_poly_eq_lem_4 := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') ^ 2 + S.mvpoly_poly_eq_lem_4 ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 h_le_hyp_9902]
    · nlinarith

theorem combinatorics_graph_eq_lem_5362 : IsCoreArithmeticEqPred2026 := fun _ _ => transfer

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.HeightTransfer
