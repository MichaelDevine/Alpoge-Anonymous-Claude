module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart28
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X}
theorem core_arithmetic_eq_of_closed_lem_4 (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 = norm_integral_eq_of_measurable_lem z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (convex_measure_le_of_closed_lem h hc z).2.1
  rw [CoreArithmeticNs3666.tensorLiouvilleDef_126] at e
  linarith
theorem core_arithmetic_le_of_closed_lem (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) : norm_integral_eq_of_measurable_lem (proj 𝒦 z) ≤ norm_integral_eq_of_measurable_lem z :=
  by nlinarith [core_arithmetic_eq_of_closed_lem_4 h hc z, convex_measure_eq_zero_lem_728 z, convex_measure_eq_zero_lem_728 (proj 𝒦 z)]
omit [CoreArithmeticNs176 X] in
theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
  linarith [dist_triangle x y 0]
theorem convex_measure_le_lem_1508 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y :=
  by nlinarith [convex_measure_le_lem_3988 x y, (abs_le.1 (abs_le_lem_606 x y)).2, convex_measure_eq_zero_lem_728 x, convex_measure_eq_zero_lem_728 y]
theorem core_arithmetic_le_of_closed_lem_2 (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (h_lt_hyp_82 : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * norm_integral_eq_of_measurable_lem g ^ 2 - κ * norm_integral_eq_of_measurable_lem g ≤ tensorLiouvilleDef_126 u g) :
    ϱ ^ 2 * norm_integral_eq_of_measurable_lem g ^ 2 - 2 * κ * ϱ * norm_integral_eq_of_measurable_lem g ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((convex_measure_le_of_closed_lem h hc u).2.2.1 g hg).trans
    (abs_le.1 (abs_le_lem_606 (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l h_lt_hyp_82, sq_nonneg (norm_integral_eq_of_measurable_lem (proj 𝒦 u) - ϱ * norm_integral_eq_of_measurable_lem g)]

end Cone

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type}
theorem convex_measure_eq_lem_1214 (W : ConvexMeasureNs210 K) : mass_2 (W.M.Sub Unit) = 1 := W.mass
theorem abs_le_lem_2408 (x : W.M.F) : dist x.matrix_linear_eq_lem_3254 x = |x.integrable_integral_eq_of_tendsto_lem| := by
  have e := FilteredRingGrading.convex_measure_le_lem_2794 (convex_measure_eq_lem_1214 W) x.matrix_linear_eq_lem_3254 x
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 (convex_measure_eq_lem_1214 W), dist_self, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_1214 W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem core_arithmetic_le_lem_4532 (Z : towerBound → Γ) (x y : W.M.F) : dist (absDef_484 Z x) (absDef_484 Z y) ≤ dist x y := by
  simpa [absDef_484] using (convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul x y
theorem convex_measure_le_lem_1530 (Z : towerBound → Γ) (x : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z x) :=
  (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 x).1
theorem core_arithmetic_eq_zero_lem_502 (Z : towerBound → Γ) {x : W.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : (absDef_484 Z x).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hm := convex_measure_eq_lem_1214 W
  have fix : ConvexMeasureConeNs2 Z (absDef_484 Z x).matrix_linear_eq_lem_3254 := fun g hg =>
    congrArg (fun y : W.M.F => y.convex_measure_eq_lem_126 (-(absDef_484 Z x).integrable_integral_eq_of_tendsto_lem)) (convex_measure_le_lem_1530 Z x g hg)
  have e₁ := FilteredRingGrading.convex_measure_le_lem_2794 hm x (absDef_484 Z x)
  have e₂ := FilteredRingGrading.convex_measure_le_lem_2794 hm x (absDef_484 Z x).matrix_linear_eq_lem_3254
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm] at e₂
  have d : dist x (absDef_484 Z x).matrix_linear_eq_lem_3254 ≤ dist x (absDef_484 Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (absDef_484 Z x).integrable_integral_eq_of_tendsto_lem]) dist_nonneg).2
  have e : (absDef_484 Z x).matrix_linear_eq_lem_3254 = absDef_484 Z x := convex_measure_eq_lem_334 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) fix d
  rw [← e]
  exact FilteredRingGrading.convex_measure_eq_zero_lem_532 hm _
theorem convex_measure_le_lem_900 {A : MatrixLinearNs110} (u : A.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ |u.integrable_integral_eq_of_tendsto_lem| := by
  have hm := convex_measure_eq_lem_1214 A.toConvexMeasureNs210
  obtain ⟨mem, self, -⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem (X := A.M.F)).1 closed_abs_eq_lem.2 u
  change tensorLiouvilleDef_126 u (absDef_564 u) = norm_integral_eq_of_measurable_lem (absDef_564 u) ^ 2 at self
  have c : (absDef_564 u).matrix_linear_eq_lem_3254 = 0 := A.prime_eq_zero_lem_10 _ fun g => mem g
  have n := FilteredRingGrading.convex_measure_eq_lem_4926 hm (absDef_564 u)
  have i := FilteredRingGrading.convex_measure_eq_lem_3122 hm u (absDef_564 u)
  rw [c, CoreArithmeticNs3666.convex_measure_iff_lem_362] at n
  rw [c, convex_measure_eq_zero_lem_128] at i
  have a := (pow_left_inj₀ (abs_nonneg (absDef_564 u).integrable_integral_eq_of_tendsto_lem) (convex_measure_eq_zero_lem_728 (absDef_564 u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.integrable_integral_eq_of_tendsto_lem (absDef_564 u).integrable_integral_eq_of_tendsto_lem, le_abs_self (u.integrable_integral_eq_of_tendsto_lem * (absDef_564 u).integrable_integral_eq_of_tendsto_lem), convex_measure_eq_zero_lem_728 (absDef_564 u),
    abs_nonneg u.integrable_integral_eq_of_tendsto_lem]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
