import Proofs.CoreArithmetic.CoreArithmeticNs3958ComplexAnalyticStruct8
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786ConvexMeasureExists
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrime

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsCombinatoricsGraphLePred14 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (y y' : A.M.F), S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' →
    S.CoreArithmeticNs3990 S.coreArithmeticDef_304 fun P => A.suppSumDef P y y' ≤ S.η ∧
      dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ≤ S.coreArithmeticDef_2036 ∧
      dist y y' ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') + S.coreArithmeticDef_2036 ∧
      tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ tensorLiouvilleDef_126 y y' + S.coreArithmeticDef_2036 ^ 2 / 2

theorem combinatorics_graph_eq_lem_4054 : IsCombinatoricsGraphLePred14 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨polynomial_rings_eq_lem_7266, ly, h_step_hyp_13630⟩ := hy
  obtain ⟨h_eq_hyp_1952, h_step_hyp_52312, h_step_hyp_40900⟩ := hy'
  set B : Finset Nat.Primes := S.IsDisjointAbsPrimeEventuallyPred.filter fun P => S.η < A.suppSumDef P y y'
  have hsum := CombinatoricsGraphNs786.log_sum_le_of_prime_lem_20 d S.finrank_lt_lem_104 S.prop_fld_876 polynomial_rings_eq_lem_7266 h_eq_hyp_1952 ly h_step_hyp_52312 B
  have hD0 := d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952)
  have hη := S.val_fld_6058
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.suppSumDef P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := CoreArithmeticNs3990.log_le_of_prime_lem_18 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · unfold CoreArithmeticNs1672.coreArithmeticDef_304
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.suppSumDef P y y' ≤ S.η := not_lt.1 fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.convex_measure_le_of_prime_lem_20 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 ly) (convex_measure_iff_lem_166.2 h_step_hyp_52312) P
  have c0 := MatrixLinearNs110.matrix_linear_le_lem_1636 P y y'
  have h_le_hyp_5690 : 0 ≤ 8 * (S.core_arithmetic_le_lem_1038 : ℝ) * S.η := by positivity
  have matrix_linear_mem_lem_1702 : S.coreArithmeticDef_2036 ^ 2 = 8 * (S.core_arithmetic_le_lem_1038 : ℝ) * S.η := Real.sq_sqrt h_le_hyp_5690
  have h_le_hyp_9902 : 0 ≤ S.coreArithmeticDef_2036 := Real.sqrt_nonneg _
  have key : 8 * (S.core_arithmetic_le_lem_1038 : ℝ) * A.suppSumDef P y y' ≤ 8 * (S.core_arithmetic_le_lem_1038 : ℝ) * S.η := by gcongr
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
  have d0 := dist_nonneg (x := A.primeDef_126 P y) (y := A.primeDef_126 P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') ^ 2 + S.coreArithmeticDef_2036 ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 h_le_hyp_9902]
  · simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, MatrixLinearNs110.convex_measure_eq_lem_3584]
    nlinarith

end ExplicitBounds.CoreArithmeticNs3958
