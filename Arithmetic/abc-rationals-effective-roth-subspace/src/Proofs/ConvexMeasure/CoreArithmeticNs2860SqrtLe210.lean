import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSum28
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132
import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe

open scoped NNReal

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2860
open PlacedTensorLiouville ConvexMeasureNs2062

open MeasureTheory ProbabilityTheory Set

private theorem sqrt_le_lem_210 (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem sqrt_abs_le_lem_4 {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |IsAbsLePred54 d b - IsAbsLePred54 d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have h_closed_hyp_32 : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici supp_coeff_le_of_mvpoly_poly_lem_80]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : IsAbsLePred54 d b - IsAbsLePred54 d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [IsAbsLePred54, h_closed_hyp_32, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 supp_coeff_le_of_mvpoly_poly_lem_80)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (sqrt_le_lem_210 _ _)).trans (le_of_eq ?_)
  field_simp

theorem abs_eq_lem_984 : IsSqrtAbsLePred := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrt_abs_le_lem_4 hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrt_abs_le_lem_4 hd h

theorem sqrt_eq_lem_6 : SqrtStruct := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← FilteredRingGrading.convex_measure_eq_lem_1800, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    IsAbsLePred54]
  rfl

theorem sqrt_lt_lem_8 : SqrtStruct2 := by
  intro L _ x w v e r b core_arithmetic_eq_lem_15176 hr law hd
  have artin_galois_eq_lem_4258 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast core_arithmetic_eq_lem_15176)
  have zmodDef_48 := sqrt_eq_lem_6 L w v core_arithmetic_eq_lem_15176 law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  have abelian_heights_eq_lem_3072 : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), zmodDef_48, zmodDef_48, e1]
    have h := abs_eq_lem_984 (Real.sqrt v) (a - r) a artin_galois_eq_lem_4258
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have matrix_linear_le_lem_2112 : ∀ (p q : FilteredRingGrading L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := FilteredRingGrading.convex_measure_le_lem_842 p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (convex_measure_le_lem_2974 _ (w.step (b - r)) _).trans (add_le_add (matrix_linear_le_lem_2112 x w b hd) (abelian_heights_eq_lem_3072 b))
  have t := convex_measure_le_lem_2974 (w.step b) (w.step (b + r)) (x.step b)
  have c2 := matrix_linear_le_lem_2112 w x (b + r) (by rwa [dist_comm])
  have g2 := abelian_heights_eq_lem_3072 (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [convex_measure_le_lem_906, mul_div_assoc]
  linarith

theorem convex_measure_eq_lem_4144 : IsSqrtPrimeLePred2 :=
  fun A P y w v e r b core_arithmetic_eq_lem_15176 hr law hd =>
    sqrt_lt_lem_8 _ (A.primeDef_126 P y) w v e r b core_arithmetic_eq_lem_15176 hr law hd

end ExplicitBounds.CoreArithmeticNs2860
