module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDetNeZero
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart20

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs948
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : ConvexMeasureNs1758 Λ M} {ε δ : ℝ}

def sumDef_288 (x : ConvexMeasureNs1758 Λ M) : ℝ := ∑ v ∈ N, ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) x - x.matrix_linear_le_lem_12.toReal

theorem convex_measure_eq_zero_lem_316 (s : OnePoint K) (y : M.F) : ConvexMeasureNs1758.convex_measure_le_lem_46 s y (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by
  rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]
theorem convex_measure_eq_zero_lem_480 (s : OnePoint K) (y : M.F) : ConvexMeasureNs1758.convex_measure_le_lem_46 s y (⊤ : ConvexMeasureNs1758 Λ M) = y.integrable_integral_eq_of_tendsto_lem := by
  rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_lem_2104]
theorem polynomial_rings_eq_lem_3596 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616, ConvexMeasureNs1758.convex_measure_eq_zero_lem_658]
theorem convex_measure_eq_zero_lem_40 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊤ : ConvexMeasureNs1758 Λ M) = 0 := by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_658]
theorem sum_eq_zero_lem_216 : sumDef_288 N z (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by simp [sumDef_288, convex_measure_eq_zero_lem_316, polynomial_rings_eq_lem_3596]
theorem sum_ne_lem : sumDef_288 N z (⊤ : ConvexMeasureNs1758 Λ M) = ∑ v ∈ N, (z v).integrable_integral_eq_of_tendsto_lem := by simp [sumDef_288, convex_measure_eq_zero_lem_480, convex_measure_eq_zero_lem_40]

theorem convex_measure_ne_lem_128 (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : (ConvexMeasureNs1758.gen Λ f 𝔟 h).matrix_linear_le_lem_12 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ConvexMeasureNs1758.core_arithmetic_le_lem_900 f 𝔟 h)

theorem convex_measure_ne_lem_84 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) : (x ⊔ y).matrix_linear_le_lem_12 ≠ ∞ ∧ (x ⊓ y).matrix_linear_le_lem_12 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (ConvexMeasureNs1758.abs_le_lem_768 x y))

theorem sum_exists_lem_158 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) : sumDef_304 Λ N z f 𝔟 ≤ sumDef_288 N z (ConvexMeasureNs1758.gen Λ f 𝔟 h) := by
  simp only [sumDef_304, sumDef_288, ConvexMeasureNs1758.convex_measure_eq_lem_1518]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.tendsto_le_lem_40 (Λ.Q f).coe_nonneg)
    (ConvexMeasureNs1758.core_arithmetic_le_lem_900 f 𝔟 h)) _

theorem sum_le_lem_774 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ConvexMeasureNs1758 Λ M, convexMeasureDef_34 x y ≤ δ → ∑ v ∈ N, ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) x ≤ ∑ v ∈ N, ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) := Finset.sum_nonneg fun v _ => convex_measure_eq_zero_lem_728 _
  refine ⟨(ε / (∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) x - ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) y) ≤ ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) * √(convexMeasureDef_34 x y) :=
    Finset.sum_le_sum fun v _ => ConvexMeasureNs1758.matrix_linear_le_lem_660 v (z v) x y
  have h₂ : √(convexMeasureDef_34 x y) ≤ ε / (∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (convexMeasureDef_34 x y)]

theorem convex_measure_ne_lem_96 (y : ConvexMeasureNs1758 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ConvexMeasureNs1758 Λ M, x.matrix_linear_le_lem_12 ≠ ∞ → convexMeasureDef_34 x y ≤ δ → y.matrix_linear_le_lem_12.toReal ≤ x.matrix_linear_le_lem_12.toReal + ε := by
  by_contra! schemes_curves_prop_lem_1272
  choose x fin sum_ne_zero_of_abs_lem lt using fun n : ℕ => schemes_curves_prop_lem_1272 (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.matrix_linear_le_lem_12 ≤ ENNReal.ofReal (y.matrix_linear_le_lem_12.toReal - ε) :=
    ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_14 x y _ (squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) sum_ne_zero_of_abs_lem tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).matrix_linear_le_lem_12)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).matrix_linear_le_lem_12)]) le
  linarith

theorem convex_measure_ne_lem_76 (y : ConvexMeasureNs1758 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ConvexMeasureNs1758 Λ M, x.matrix_linear_le_lem_12 ≠ ∞ → convexMeasureDef_34 x y ≤ δ → sumDef_288 N z x ≤ sumDef_288 N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_le_lem_774 (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := convex_measure_ne_lem_96 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [sumDef_288]
  linarith

theorem convex_measure_eventually_lem_38 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128),
    convexMeasureDef_34 (ConvexMeasureNs1758.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.matrix_linear_le_lem_12 / Λ.Q f ≤ x.matrix_linear_le_lem_12.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, sum_ne_zero_of_abs_lem, matrix_linear_eq_lem_5466⟩ := x.polynomial_rings_prop_of_mvpoly_poly_lem_470 hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, sum_ne_zero_of_abs_lem.1, convex_measure_le_lem_2826 x _ ▸ (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ ε).2 sum_ne_zero_of_abs_lem.2, matrix_linear_eq_lem_5466⟩ ?_⟩
  rintro f - ⟨𝔠, h, sum_ne_zero_of_abs_lem, matrix_linear_eq_lem_5466⟩
  refine ⟨𝔠.pull Λ, (𝔠.combinatorics_graph_eq_lem_660 Λ).2.1.2 h, by rwa [ConvexMeasureNs1758.inj_eq_lem_528], matrix_linear_eq_lem_5466.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.combinatorics_graph_eq_lem_660 Λ).2.2, inj_eq_lem_522, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem convex_measure_eventually_lem_54 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128),
    convexMeasureDef_34 (ConvexMeasureNs1758.gen Λ f 𝔟 h) x ≤ δ ∧ sumDef_288 N z x ≤ sumDef_304 Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_le_lem_774 (Λ := Λ) N z (half_pos hε)
  filter_upwards [convex_measure_eventually_lem_38 hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, sum_ne_zero_of_abs_lem, matrix_linear_eq_lem_5466⟩
  refine ⟨𝔟, h, sum_ne_zero_of_abs_lem.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (convex_measure_le_lem_2826 x _ ▸ sum_ne_zero_of_abs_lem.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [ConvexMeasureNs1758.convex_measure_eq_lem_1518] at this
  simp only [sumDef_288, sumDef_304]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).ConvexMeasureNs78 R)
include hz

theorem convex_measure_le_lem_3796 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x + sumDef_288 N z y ≤ sumDef_288 N z (x ⊔ y) + sumDef_288 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := convex_measure_ne_lem_76 N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := convex_measure_ne_lem_76 N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, sum_ne_zero_of_abs_lem, low⟩, h_step_hyp_22880, h', mvpoly_poly_val_iff_lem_2, coeff_exists_of_mvpoly_poly_lem_32⟩ :=
    ((convex_measure_eventually_lem_54 N z hx hε' hδ).and (convex_measure_eventually_lem_54 N z hy hε' hδ)).exists
  have IsSumZmodLePred8 := core_arithmetic_le_lem_3204 (ConvexMeasureNs1758.gen Λ f 𝔟 h) x (ConvexMeasureNs1758.gen Λ f h_step_hyp_22880 h') y
  rw [← ConvexMeasureNs1758.convex_measure_eq_lem_4150, ← ConvexMeasureNs1758.convex_measure_eq_lem_492] at IsSumZmodLePred8
  have := sup _ (convex_measure_ne_lem_128 f _ (h.core_arithmetic_eq_lem_224 h'))
    (by linarith [min_le_left δ₁ δ₂, convex_measure_le_lem_3026 (ConvexMeasureNs1758.gen Λ f _ (h.convex_measure_prop_lem_8 h')) (x ⊓ y)])
  have := inf _ (convex_measure_ne_lem_128 f _ (h.convex_measure_prop_lem_8 h'))
    (by linarith [min_le_right δ₁ δ₂, convex_measure_le_lem_3026 (ConvexMeasureNs1758.gen Λ f _ (h.core_arithmetic_eq_lem_224 h')) (x ⊔ y)])
  linarith [convex_measure_le_lem_242 Λ (N := N) hz f h h', sum_exists_lem_158 (Λ := Λ) N z f (h.core_arithmetic_eq_lem_224 h'),
    sum_exists_lem_158 (Λ := Λ) N z f (h.convex_measure_prop_lem_8 h')]

theorem convex_measure_le_lem_160 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (hx : x.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x ≤ sumDef_288 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, ideal_exists_lem_88⟩ := convex_measure_ne_lem_76 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, sum_ne_zero_of_abs_lem, low⟩ := (convex_measure_eventually_lem_54 N z hx (half_pos hε) hδ).exists
  have IsSumZmodLePred8 := core_arithmetic_le_of_matrix_lem_52 (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 (Λ := Λ) d).monotone (ConvexMeasureNs1758.convex_measure_eq_lem_3512 d) (ConvexMeasureNs1758.gen Λ f 𝔟 h) x
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_6988] at IsSumZmodLePred8
  linarith [ideal_exists_lem_88 _ (convex_measure_ne_lem_128 f _ _) (IsSumZmodLePred8.trans sum_ne_zero_of_abs_lem), convex_measure_le_lem_3456 Λ (N := N) d hz f h,
    sum_exists_lem_158 (Λ := Λ) N (fun v => d.convexMeasureDef_370 (z v)) f (𝔟.tendsto_le_lem_58 d h).1]
end Bounded

theorem convex_measure_eq_lem_2130 (s : OnePoint K) (y : M.F) (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s y (FilteredRingGrading.propIndicator x) = ConvexMeasureNs1758.convex_measure_le_lem_46 s y x :=
  FilteredRingGrading.convex_measure_le_lem_1768 (convex_measure_eq_zero_lem_316 s y) x

theorem cont_integrable_eq_lem_2 (s : OnePoint K) (x : ConvexMeasureNs1758 Λ M) : Continuous fun y : M.F => ConvexMeasureNs1758.convex_measure_le_lem_46 s y x := by
  refine (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator x)) fun y y' => ?_).continuous
  have := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (FilteredRingGrading.propIndicator x) s y y'
  rw [convex_measure_eq_lem_2130, convex_measure_eq_lem_2130] at this
  linarith

theorem tendsto_eq_lem_206 (x : ConvexMeasureNs1758 Λ M) :
    Tendsto (fun A : ℝ≥0 => sumDef_288 N (fun v => (z v).convex_measure_le_lem_8 A) x) atTop (𝓝 (sumDef_288 N z x)) :=
  (tendsto_finsetSum N fun v _ => ((cont_integrable_eq_lem_2 v x).tendsto _).comp (z v).tendsto_abs_integral_eq_lem).sub_const _

theorem convex_measure_le_lem_3668 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x + sumDef_288 N z y ≤ sumDef_288 N z (x ⊔ y) + sumDef_288 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_eq_lem_206 N z x).add (tendsto_eq_lem_206 N z y))
    ((tendsto_eq_lem_206 N z _).add (tendsto_eq_lem_206 N z _))
    fun A => convex_measure_le_lem_3796 N (fun v => (z v).convex_measure_prop_lem_1338 A) hx hy

theorem convex_measure_le_lem_2232 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (hx : x.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x ≤ sumDef_288 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_eq_lem_206 N z x) (tendsto_eq_lem_206 N _ _) fun A => ?_
  simpa only [ConvexMeasureNs826.ConvexMeasureNs2184.convexMeasureDef_370, FilteredRingGrading.convex_measure_eq_lem_3446] using
    convex_measure_le_lem_160 N (fun v => (z v).convex_measure_prop_lem_1338 A) d hx

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
