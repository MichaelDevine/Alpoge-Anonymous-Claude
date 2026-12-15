module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart80

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs166

variable (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z z' : M.F) (x : ConvexMeasureNs1758 Λ M)

section Density
@[reducible] local instance h_step_hyp_7930 : MetricSpace (ConvexMeasureNs1758 Λ M) := ConvexMeasureNs2062.convexMeasureDef_22

private theorem cont_prop_lem_16 {Y : Type*} [PseudoMetricSpace Y] {F : ConvexMeasureNs1758 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(convexMeasureDef_34 x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : ConvexMeasureNs1758 Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem cont_sqrt_eq_lem {L : Type*} [CoreArithmeticExtendNs4 L] (S T : L) : dist (FilteredRingGrading.propIndicator S) (FilteredRingGrading.propIndicator T) = √(convexMeasureDef_34 S T) := by
  rw [← FilteredRingGrading.tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]

private theorem cont_eq_lem_146 : Continuous (ConvexMeasureNs1758.convex_measure_le_lem_46 s z : ConvexMeasureNs1758 Λ M → ℝ) :=
  cont_prop_lem_16 (norm_integral_eq_of_measurable_lem z) fun x y => abs_sub_le_iff.2
    ⟨ConvexMeasureNs1758.matrix_linear_le_lem_660 s z x y, ConvexMeasureNs2062.convex_measure_le_lem_2826 x y ▸ ConvexMeasureNs1758.matrix_linear_le_lem_660 s z y x⟩

private theorem cont_sqrt_le_lem : Continuous (FilteredRingGrading.propIndicator : ConvexMeasureNs1758 Λ M → ConvexMeasureNs1422 Λ M) :=
  cont_prop_lem_16 1 fun x y => by rw [cont_sqrt_eq_lem, one_mul]

private theorem cont_sqrt_le_lem_2 : Continuous fun x : ConvexMeasureNs1758 Λ M => FilteredRingGrading.propIndicator (x.1 s) :=
  cont_prop_lem_16 1 fun x y => by
    rw [cont_sqrt_eq_lem, one_mul]
    exact Real.sqrt_le_sqrt ((ConvexMeasureNs1758.convex_measure_iff_lem_326 x y _).1 le_rfl s)

private theorem convex_measure_le_of_cont_lem_8 {F G : ConvexMeasureNs1758 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : CoreArithmeticNs2430 M), c.convexMeasureDef_74 Λ f = FilteredRingGrading.propIndicator x → F x ≤ G x) (x : ConvexMeasureNs1758 Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : CoreArithmeticNs2430 M), c.convexMeasureDef_74 Λ f = FilteredRingGrading.propIndicator y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := ConvexMeasureNs1758.convex_measure_exists_lem_326 (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, convexMeasureDef_604 𝔞 ha, convex_measure_eq_lem_1582 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem convex_measure_le_lem_1808 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator x) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) ≤ ConvexMeasureNs1758.convex_measure_le_lem_46 s z x := by
  refine convex_measure_le_of_cont_lem_8 (cont_eq_lem_206.comp (cont_sqrt_le_lem.prodMk continuous_const)) (cont_eq_lem_146 s z) (fun y f c hc => ?_) x
  have := abs_le_lem_2318 (Λ := Λ) c f s 0 z
  rwa [hc, convex_measure_eq_lem_2438, convex_measure_eq_lem_2130, convex_measure_eq_lem_2130, ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292, zero_add, convex_measure_eq_lem_500] at this

theorem convex_measure_le_lem_3766 : ConvexMeasureNs1758.convex_measure_le_lem_46 s z x ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.1 s)) z := by
  refine convex_measure_le_of_cont_lem_8 (cont_eq_lem_146 s z)
    (cont_eq_lem_206.comp ((cont_sqrt_le_lem_2 s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : ConvexMeasureNs1422.convex_measure_eq_lem_120 (FilteredRingGrading.propIndicator y) s = FilteredRingGrading.propIndicator (y.1 s) := FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ y
  have := convex_measure_le_lem_3824 (Λ := Λ) c f s z
  rwa [hc, convex_measure_eq_lem_2130, e, convex_measure_eq_lem_500] at this

theorem convex_measure_le_lem_1068 : ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - ConvexMeasureNs1758.convex_measure_le_lem_46 s z' x ≤ dist z z' * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator x) := by
  refine convex_measure_le_of_cont_lem_8 ((cont_eq_lem_146 s z).sub (cont_eq_lem_146 s z')) (continuous_const.mul (cont_sqrt_le_lem.dist continuous_const))
    (fun y f c hc => ?_) x
  have := convex_measure_le_lem_3944 (Λ := Λ) c f s z z'
  rwa [hc, convex_measure_eq_lem_2130, convex_measure_eq_lem_2130] at this
end Density

theorem measurable_eq_of_cont_lem_6 : Continuous fun z : M.F => ConvexMeasureNs1758.convex_measure_le_lem_46 s z x :=
  (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator x)) fun z z' => by
    linarith [convex_measure_le_lem_1068 s z z' x]).continuous

theorem integrable_measurable_eq_lem_6 : Measurable fun a => ConvexMeasureNs1758.convex_measure_le_lem_46 s z (ξ.step a) := by
  have up : Monotone fun x : ConvexMeasureNs1758 Λ M => ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - ConvexMeasureNs1758.convex_measure_le_lem_46 s (z ⊓ 0) x := fun y x h => by
    have := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : ConvexMeasureNs1758 Λ M => ConvexMeasureNs1758.convex_measure_le_lem_46 s (z ⊓ 0) x := fun y x h => by
    have := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292, ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem abs_le_lem_2220 {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z) ξ a| ≤ |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z₁) ξ a| + |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [FilteredRingGrading.IsIntegrableIntegralLePred, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [FilteredRingGrading.IsIntegrableIntegralLePred, ha.not_ge, ↓reduceIte, convex_measure_eq_zero_lem_316] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem integrable_abs_le_lem_4 : Integrable (FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z) ξ) := by
  refine FilteredRingGrading.integrable_prop_of_measurable_lem (lo := fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z))
    (hi := fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((ξ.convex_measure_eq_lem_120 s).step a)) z) (integrable_measurable_eq_lem_6 ξ s z) ?_ ?_
    fun a => ⟨convex_measure_le_lem_1808 s z _, convex_measure_le_lem_3766 s z _⟩
  · simpa only [show (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem from FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ _, convex_measure_eq_zero_lem_480] using FilteredRingGrading.integrable_le_lem_10 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z)
  · simpa only [convex_measure_eq_zero_lem_480] using FilteredRingGrading.integrable_le_lem_10 (ξ.convex_measure_eq_lem_120 s) z

theorem tendsto_eq_lem_314 : Tendsto (fun A : ℝ≥0 => ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) ξ) atTop (𝓝 (ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ)) := by
  have e : ∀ w : M.F, ConvexMeasureNs1422.convex_measure_le_lem_46 s w ξ = ∫ a, FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s w) ξ a :=
    fun w => FilteredRingGrading.integral_eq_zero_of_integrable_lem (integrable_abs_le_lem_4 ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s (z ⊓ 0)) ξ a| + |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (integrable_abs_le_lem_4 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((integrable_abs_le_lem_4 ξ s _).abs.add (integrable_abs_le_lem_4 ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_le_lem_2220 ξ s _ (FilteredRingGrading.abs_lt_lem_546 A z).1 (FilteredRingGrading.abs_lt_lem_546 A z).2 a
  · have c := fun x : ConvexMeasureNs1758 Λ M => ((measurable_eq_of_cont_lem_6 s x).tendsto z).comp (FilteredRingGrading.tendsto_abs_integral_eq_lem z)
    unfold FilteredRingGrading.IsIntegrableIntegralLePred
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem abs_le_lem_272 {R : ℝ} (hz : z.ConvexMeasureNs78 R) (x y : ConvexMeasureNs1758 Λ M) (h : y ≤ x) :
    |ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - ConvexMeasureNs1758.convex_measure_le_lem_46 s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (FilteredRingGrading.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [FilteredRingGrading.convex_measure_le_lem_3048]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (FilteredRingGrading.const R : M.F).step a := fun a => by
    rw [FilteredRingGrading.convex_measure_le_lem_3048]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, ConvexMeasureNs1758.convex_measure_le_lem_46 s (FilteredRingGrading.const c : M.F) x - ConvexMeasureNs1758.convex_measure_le_lem_46 s (FilteredRingGrading.const c) y = c * (val x - val y) := fun c => by
    simp only [← FilteredRingGrading.convex_measure_eq_lem_6068, ConvexMeasureNs1758.matrix_linear_eq_lem_2216, ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292]
    ring
  have h₁ := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s h lo
  have h₂ := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem cont_eq_lem_136 (A : ℝ≥0) : Continuous (ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) : ConvexMeasureNs1422 Λ M → ℝ) := by
  have IsSumZmodLePred8 : ∀ S T : ConvexMeasureNs1758 Λ M, ConvexMeasureNs1758.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) S - ConvexMeasureNs1758.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) T ≤ A * convexMeasureDef_34 S T :=
    ConvexMeasureNs2062.convex_measure_le_of_abs_lem_26 (abs_le_lem_272 s _ (FilteredRingGrading.convex_measure_prop_lem_1338 z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(mass_2 (ConvexMeasureNs1758 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (FilteredRingGrading.convex_measure_le_of_integrable_lem_4 A.2 IsSumZmodLePred8 (integrable_abs_le_lem_4 ξ s _) (integrable_abs_le_lem_4 η s _))

end ConvexMeasureNs166
end ConvexMeasureNs2026
end PlacedTensorLiouville
