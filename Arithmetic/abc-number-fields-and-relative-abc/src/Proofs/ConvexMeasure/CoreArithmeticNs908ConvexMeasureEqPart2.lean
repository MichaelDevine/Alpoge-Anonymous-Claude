import Proofs.CoreArithmetic.CoreArithmeticNs908AbelianHeightsExistsPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132
import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe

open MeasureTheory
open scoped NNReal

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville

private theorem convex_measure_eq_lem_1696 {L : Type*} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {d t : ℝ} (pos : 0 < t)
    (law : y.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = IsAbsLePred54 (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← FilteredRingGrading.convex_measure_eq_lem_1800, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      IsAbsLePred54]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open PlacedTensorLiouville.ConvexMeasureNs2062

theorem sqrt_eq_lem : cardSumZmodDef := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := convex_measure_eq_lem_1696 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

theorem sqrt_lt_lem_18 : IsCoreArithmeticEqPred2668 := by
  intro hT hV L _ x w v e r b core_arithmetic_eq_lem_15176 hr law hd
  have artin_galois_eq_lem_4258 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast core_arithmetic_eq_lem_15176)
  have zmodDef_48 := hV L w v core_arithmetic_eq_lem_15176 law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have abelian_heights_eq_lem_3072 : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, zmodDef_48, zmodDef_48, e1]
    have h := hT (Real.sqrt v) (a - r) a artin_galois_eq_lem_4258
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have matrix_linear_le_lem_2112 : ∀ (p q : FilteredRingGrading L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := FilteredRingGrading.convex_measure_le_lem_842 p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (convex_measure_le_lem_2974 _ (w.step (b - r)) _).trans (add_le_add (matrix_linear_le_lem_2112 x w b hd) (abelian_heights_eq_lem_3072 b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := convex_measure_le_lem_2974 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := matrix_linear_le_lem_2112 w x (b + r) (by rwa [dist_comm])
    have g2 := abelian_heights_eq_lem_3072 (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [convex_measure_le_lem_906, mul_div_assoc]
  linarith

end Arithmetic2.E.CoreArithmeticNs908
