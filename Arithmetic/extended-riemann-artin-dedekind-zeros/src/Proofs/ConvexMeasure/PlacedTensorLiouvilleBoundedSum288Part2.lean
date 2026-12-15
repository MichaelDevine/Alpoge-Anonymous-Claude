module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51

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
theorem polynomial_rings_eq_lem_3596 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616]; exact ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 _
theorem convex_measure_eq_zero_lem_40 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊤ : ConvexMeasureNs1758 Λ M) = 0 := by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700]; exact ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 _
theorem sum_eq_zero_lem_216 : sumDef_288 N z (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by simp [sumDef_288, convex_measure_eq_zero_lem_316, polynomial_rings_eq_lem_3596]
theorem sum_ne_lem : sumDef_288 N z (⊤ : ConvexMeasureNs1758 Λ M) = ∑ v ∈ N, (z v).integrable_integral_eq_of_tendsto_lem := by simp [sumDef_288, convex_measure_eq_zero_lem_480, convex_measure_eq_zero_lem_40]

theorem convex_measure_ne_lem_128 (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : (ConvexMeasureNs1758.gen Λ f 𝔟 h).matrix_linear_le_lem_12 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ConvexMeasureNs1758.core_arithmetic_le_lem_900 f 𝔟 h)

theorem convex_measure_ne_lem_84 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) : (x ⊔ y).matrix_linear_le_lem_12 ≠ ∞ ∧ (x ⊓ y).matrix_linear_le_lem_12 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (ConvexMeasureNs1758.abs_le_lem_768 x y))

theorem sum_exists_lem_158 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) : sumDef_304 Λ N z f 𝔟 ≤ sumDef_288 N z (ConvexMeasureNs1758.gen Λ f 𝔟 h) := by
  simp only [sumDef_304, sumDef_288, ConvexMeasureNs1758.convex_measure_eq_lem_1518]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.tendsto_le_lem_40 (Λ.Q f).coe_nonneg)
    (ConvexMeasureNs1758.core_arithmetic_le_lem_900 (Λ := Λ) f 𝔟 h)]

theorem sum_le_lem_774 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ConvexMeasureNs1758 Λ M, convexMeasureDef_34 x y ≤ δ → ∑ v ∈ N, ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) x ≤ ∑ v ∈ N, ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) y + ε := by
  set S := ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => convex_measure_eq_zero_lem_728 _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(convexMeasureDef_34 x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (ConvexMeasureNs1758.matrix_linear_le_lem_660 v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (convex_measure_eq_zero_lem_728 _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem convex_measure_ne_lem_96 (y : ConvexMeasureNs1758 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ConvexMeasureNs1758 Λ M, x.matrix_linear_le_lem_12 ≠ ∞ → convexMeasureDef_34 x y ≤ δ → y.matrix_linear_le_lem_12.toReal ≤ x.matrix_linear_le_lem_12.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.matrix_linear_le_lem_12.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).matrix_linear_le_lem_12)]
  have hle := ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_14 u y (ENNReal.ofReal (y.matrix_linear_le_lem_12.toReal - ε))
    (squeeze_zero (fun n => convex_measure_le_lem_3026 _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem convex_measure_ne_lem_76 (y : ConvexMeasureNs1758 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ConvexMeasureNs1758 Λ M, x.matrix_linear_le_lem_12 ≠ ∞ → convexMeasureDef_34 x y ≤ δ → sumDef_288 N z x ≤ sumDef_288 N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := sum_le_lem_774 N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := convex_measure_ne_lem_96 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [sumDef_288]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem convex_measure_prop_lem_20 (f n : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : ∃ (𝔠 : MatrixLinearNs1896 M) (hc : 𝔠.ConvexMeasureNs128),
    ConvexMeasureNs1758.gen Λ (f + n) 𝔠 hc = ConvexMeasureNs1758.gen Λ f 𝔟 h ∧ 𝔠.matrix_linear_le_lem_12 / Λ.Q (f + n) = 𝔟.matrix_linear_le_lem_12 / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.combinatorics_graph_eq_lem_660 Λ).2.1.2 hc, (ConvexMeasureNs1758.inj_eq_lem_528 (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.combinatorics_graph_eq_lem_660 Λ).2.2, ← add_assoc, inj_eq_lem_522, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem convex_measure_eventually_lem_38 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128),
    convexMeasureDef_34 (ConvexMeasureNs1758.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.matrix_linear_le_lem_12 / Λ.Q f ≤ x.matrix_linear_le_lem_12.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, sum_ne_zero_of_abs_lem⟩, hd⟩ := ConvexMeasureNs1758.polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := convex_measure_prop_lem_20 f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, convex_measure_le_lem_2826]
  exact (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ _).2 sum_ne_zero_of_abs_lem

theorem convex_measure_eventually_lem_54 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128),
    convexMeasureDef_34 (ConvexMeasureNs1758.gen Λ f 𝔟 h) x ≤ δ ∧ sumDef_288 N z x ≤ sumDef_304 Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := sum_le_lem_774 N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [convex_measure_eventually_lem_38 hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, sum_ne_zero_of_abs_lem, hd⟩
  refine ⟨𝔟, h, sum_ne_zero_of_abs_lem.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((convex_measure_le_lem_2826 _ _).le.trans (sum_ne_zero_of_abs_lem.trans (m.trans (min_le_left _ _))))
  simp only [sumDef_288, sumDef_304, ConvexMeasureNs1758.convex_measure_eq_lem_1518] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem convex_measure_le_lem_1670 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (a b : ConvexMeasureNs1758 Λ M) :
    convexMeasureDef_34 (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d a) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d b) ≤ convexMeasureDef_34 a b := by
  have h₁ := ConvexMeasureNs2062.convex_measure_le_lem_2072 ((ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d).mono.le_map_sup a b)
  have h₂ := ConvexMeasureNs2062.convex_measure_le_lem_2072 ((ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d).mono.map_inf_le a b)
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_3512] at h₁ h₂
  simp only [ConvexMeasureNs2062.convexMeasureDef_34]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).ConvexMeasureNs78 R)
include hz

theorem convex_measure_le_lem_3796 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x + sumDef_288 N z y ≤ sumDef_288 N z (x ⊔ y) + sumDef_288 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_lt_hyp_2128 : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := convex_measure_ne_lem_76 N z (x ⊔ y) h_lt_hyp_2128
  obtain ⟨δ₂, h₂, H₂⟩ := convex_measure_ne_lem_76 N z (x ⊓ y) h_lt_hyp_2128
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, sum_le_lem_288, artin_galois_eq_lem_276⟩, ⟨𝔟, hb, nb, cont_sum_eq_lem_2⟩⟩ :=
    ((convex_measure_eventually_lem_54 N z hx h_lt_hyp_2128 hδ).and (convex_measure_eventually_lem_54 N z hy h_lt_hyp_2128 hδ)).exists
  have j := ConvexMeasureNs1758.convex_measure_eq_lem_4150 f ha hb ▸ sum_exists_lem_158 (Λ := Λ) N z f (ha.core_arithmetic_eq_lem_224 hb)
  have i := ConvexMeasureNs1758.convex_measure_eq_lem_492 f ha hb ▸ sum_exists_lem_158 (Λ := Λ) N z f (ha.convex_measure_prop_lem_8 hb)
  set a := ConvexMeasureNs1758.gen Λ f 𝔞 ha
  set b := ConvexMeasureNs1758.gen Λ f 𝔟 hb
  have sum_ne_zero_of_abs_lem := core_arithmetic_le_lem_3204 a x b y
  have := convex_measure_le_lem_3026 (a ⊔ b) (x ⊔ y)
  have := convex_measure_le_lem_3026 (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := convex_measure_ne_lem_84 (convex_measure_ne_lem_128 (Λ := Λ) f 𝔞 ha) (convex_measure_ne_lem_128 (Λ := Λ) f 𝔟 hb)
  linarith [convex_measure_le_lem_242 Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem convex_measure_le_lem_160 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (hx : x.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x ≤ sumDef_288 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := convex_measure_ne_lem_76 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, sum_ne_zero_of_abs_lem, hd⟩ := (convex_measure_eventually_lem_54 N z hx (half_pos hε) hδ).exists
  have mvpoly_poly_det_exists_lem_2 := convex_measure_le_lem_3456 Λ (N := N) d hz f h
  have le := ConvexMeasureNs1758.convex_measure_eq_lem_6988 d f h ▸
    sum_exists_lem_158 (Λ := Λ) N (fun v => d.convexMeasureDef_370 (z v)) f (𝔟.tendsto_le_lem_58 d h).1
  linarith [H _ (ne_top_of_le_ne_top (convex_measure_ne_lem_128 f 𝔟 h) (ConvexMeasureNs1758.convex_measure_le_lem_4288 d _))
    ((convex_measure_le_lem_1670 d _ _).trans sum_ne_zero_of_abs_lem)]
end Bounded

theorem convex_measure_eq_lem_2130 (s : OnePoint K) (y : M.F) (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s y (FilteredRingGrading.propIndicator x) = ConvexMeasureNs1758.convex_measure_le_lem_46 s y x :=
  FilteredRingGrading.convex_measure_le_lem_1768 (convex_measure_eq_zero_lem_316 s y) x

theorem cont_integrable_eq_lem_2 (s : OnePoint K) (x : ConvexMeasureNs1758 Λ M) : Continuous fun y : M.F => ConvexMeasureNs1758.convex_measure_le_lem_46 s y x := by
  refine (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator x : ConvexMeasureNs1422 Λ M)) fun y y' => ?_).continuous
  rw [← convex_measure_eq_lem_2130, ← convex_measure_eq_lem_2130]
  linarith [ConvexMeasureNs1422.matrix_linear_le_lem_2242 (FilteredRingGrading.propIndicator x) s y y']

theorem tendsto_eq_lem_206 (x : ConvexMeasureNs1758 Λ M) :
    Tendsto (fun A : ℝ≥0 => sumDef_288 N (fun v => (z v).convex_measure_le_lem_8 A) x) atTop (𝓝 (sumDef_288 N z x)) := by
  simp only [sumDef_288]
  exact (tendsto_finsetSum _ fun v _ => ((cont_integrable_eq_lem_2 v x).tendsto (z v)).comp
      (FilteredRingGrading.tendsto_abs_integral_eq_lem (z v))).sub_const _

theorem convex_measure_le_lem_3668 (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x + sumDef_288 N z y ≤ sumDef_288 N z (x ⊔ y) + sumDef_288 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_eq_lem_206 N z x).add (tendsto_eq_lem_206 N z y))
    ((tendsto_eq_lem_206 N z _).add (tendsto_eq_lem_206 N z _))
    fun A => convex_measure_le_lem_3796 N (fun v => FilteredRingGrading.convex_measure_prop_lem_1338 (z v) A) hx hy

theorem convex_measure_le_lem_2232 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (hx : x.matrix_linear_le_lem_12 ≠ ∞) :
    sumDef_288 N z x ≤ sumDef_288 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.convexMeasureDef_370 (y.convex_measure_le_lem_8 A) = (d.convexMeasureDef_370 y).convex_measure_le_lem_8 A := FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_eq_lem_206 N z x) ?_
    fun A => convex_measure_le_lem_160 N (fun v => FilteredRingGrading.convex_measure_prop_lem_1338 (z v) A) d hx
  simpa only [clip] using tendsto_eq_lem_206 N (fun v => d.convexMeasureDef_370 (z v)) (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d x)

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
