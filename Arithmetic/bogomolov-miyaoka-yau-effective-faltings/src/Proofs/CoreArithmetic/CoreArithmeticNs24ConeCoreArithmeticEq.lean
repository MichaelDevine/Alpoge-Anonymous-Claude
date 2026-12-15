module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X}

theorem core_arithmetic_eq_of_closed_lem_4 (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 = norm_integral_eq_of_measurable_lem z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [abs_le_lem_16, (convex_measure_le_of_closed_lem h hc z).2.1]
  ring

theorem core_arithmetic_le_of_closed_lem (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) : norm_integral_eq_of_measurable_lem (proj 𝒦 z) ≤ norm_integral_eq_of_measurable_lem z :=
  (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [core_arithmetic_eq_of_closed_lem_4 h hc]; exact sub_le_self _ (sq_nonneg _))

omit [CoreArithmeticNs176 X] in
theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem convex_measure_le_lem_1508 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  simpa [norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 x y 0 0

theorem core_arithmetic_le_of_closed_lem_2 (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * norm_integral_eq_of_measurable_lem g ^ 2 - κ * norm_integral_eq_of_measurable_lem g ≤ tensorLiouvilleDef_126 u g) : ϱ ^ 2 * norm_integral_eq_of_measurable_lem g ^ 2 - 2 * κ * ϱ * norm_integral_eq_of_measurable_lem g ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 u) ^ 2 := by
  have up : tensorLiouvilleDef_126 u g ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 u) * norm_integral_eq_of_measurable_lem g :=
    ((convex_measure_le_of_closed_lem h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (abs_le_lem_606 _ _))
  rcases (convex_measure_eq_zero_lem_728 g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * norm_integral_eq_of_measurable_lem g - κ ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * norm_integral_eq_of_measurable_lem g := by positivity
  rcases le_total (ϱ * norm_integral_eq_of_measurable_lem g) κ with hle | hle
  · nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type}

theorem convex_measure_eq_lem_1214 (W : ConvexMeasureNs210 K) : mass_2 (W.M.Sub Unit) = 1 := W.mass

theorem abs_le_lem_2408 (x : W.M.F) : dist x.matrix_linear_eq_lem_3254 x = |x.integrable_integral_eq_of_tendsto_lem| := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_1214 W), abs_neg]

theorem core_arithmetic_le_lem_4532 (Z : towerBound → Γ) (x y : W.M.F) : dist (absDef_484 Z x) (absDef_484 Z y) ≤ dist x y := by
  simpa [absDef_484] using (convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul x y

theorem convex_measure_le_lem_1530 (Z : towerBound → Γ) (x : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z x) := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 x).1

theorem core_arithmetic_eq_zero_lem_502 (Z : towerBound → Γ) {x : W.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : (absDef_484 Z x).integrable_integral_eq_of_tendsto_lem = 0 := by
  have fix : ConvexMeasureConeNs2 Z (absDef_484 Z x).matrix_linear_eq_lem_3254 := fun g hg => by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, W.convex_measure_eq_lem_14, W.convex_measure_eq_lem_1200, ← W.convex_measure_eq_lem_14, convex_measure_le_lem_1530 Z x g hg]
  have sum_ne_zero_of_abs_lem : dist x (absDef_484 Z x).matrix_linear_eq_lem_3254 ≤ dist x (absDef_484 Z x) := by
    rw [dist_comm, dist_comm x]
    exact (abs_le_lem_1176 (convex_measure_eq_lem_1214 W) _ hx).1
  have e : (absDef_484 Z x).matrix_linear_eq_lem_3254 = absDef_484 Z x := convex_measure_eq_lem_334 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) fix sum_ne_zero_of_abs_lem
  rw [← e, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_1214 W)]

theorem convex_measure_le_lem_900 {A : MatrixLinearNs110} (u : A.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ |u.integrable_integral_eq_of_tendsto_lem| := by
  obtain ⟨inv, self, -⟩ := convex_measure_le_of_closed_lem (X := A.M.F) closed_abs_eq_lem.1 closed_abs_eq_lem.2 u
  change tensorLiouvilleDef_126 u (absDef_564 u) = norm_integral_eq_of_measurable_lem (absDef_564 u) ^ 2 at self
  have matrix_linear_eq_lem_3254 : tensorLiouvilleDef_126 u.matrix_linear_eq_lem_3254 (absDef_564 u) ≤ 0 := convex_measure_eq_lem_3976 (FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_1214 _) u) _ inv
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_1172, self] at matrix_linear_eq_lem_3254
  have mean : u.integrable_integral_eq_of_tendsto_lem * (absDef_564 u).integrable_integral_eq_of_tendsto_lem ≤ |u.integrable_integral_eq_of_tendsto_lem| * norm_integral_eq_of_measurable_lem (absDef_564 u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1098 (convex_measure_eq_lem_1214 _) _) (abs_nonneg _)
  rcases (convex_measure_eq_zero_lem_728 (absDef_564 u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
