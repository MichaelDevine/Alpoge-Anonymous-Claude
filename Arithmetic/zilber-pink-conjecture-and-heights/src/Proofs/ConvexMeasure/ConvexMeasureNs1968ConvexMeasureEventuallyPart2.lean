module

public import Proofs.ConvexMeasure.ConvexMeasureNs1968ShiftPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1968
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def IsConvexMeasureEventuallyPred10 (S : ConvexMeasureNs30 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.ConvexMeasureNs78 (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem convex_measure_eq_lem_7148 (h : S.CoreArithmeticNs42 y x.1) : IsConvexMeasureEventuallyPred10 S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', val_fld_5684⟩ := Set.mem_iUnion.1 hx'
  have hlim := (ConvexMeasureNs30.CoreArithmeticNs42.tendsto_eq_lem_554 h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, val_fld_5684, CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hi hl h1
  refine ⟨y' i, hl.computable_exists_lem_38.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem matrix_linear_eq_lem_11928 (h : S.ConvexMeasureNs1540 y) (ht : IsConvexMeasureEventuallyPred10 S y) : ∃ x : S.X, S.CoreArithmeticNs42 y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := ConvexMeasureNs30.ConvexMeasureNs1540.core_arithmetic_exists_of_abs_lem h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, core_arithmetic_eq_lem_15176, hd⟩
    have e : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) ≤ dist (y i) v + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem v := dist_triangle _ _ _
    have := core_arithmetic_eq_lem_15176.abs_le_lem_2132 (by positivity) (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A).le
    nlinarith⟩
  refine ⟨(⟨x, ConvexMeasureNs30.CoreArithmeticNs42.core_arithmetic_prop_of_prime_lem_8 hx fun ε hε => ?_⟩ : S.ArtinGaloisNs2378), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, core_arithmetic_eq_lem_15176, hd⟩
  have := witt_subspace_le_lem_1156 (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact core_arithmetic_eq_lem_15176) (y i)
  linarith

theorem convex_measure_eq_lem_6264 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem tendsto_eq_lem_344 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).matrix_linear_eq_lem_3254 (t • (y' i).matrix_linear_eq_lem_3254) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.tendsto_eq_lem_554 hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).matrix_linear_eq_lem_3254 + t * dist (y' i) (y' i).matrix_linear_eq_lem_3254 + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.tendsto_eq_lem_524.2.2.add (h'.tendsto_eq_lem_524.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).matrix_linear_eq_lem_3254 (t • (y' i).matrix_linear_eq_lem_3254) - dist (y i) (z i)| ≤
      dist (y i) (y i).matrix_linear_eq_lem_3254 + t * dist (y' i) (y' i).matrix_linear_eq_lem_3254 + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).matrix_linear_eq_lem_3254 (t • (y' i).matrix_linear_eq_lem_3254) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).matrix_linear_eq_lem_3254) (t • y' i) (z i)
    rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, dist_comm (y' i).matrix_linear_eq_lem_3254] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).matrix_linear_eq_lem_3254 (y i), dist_comm (y' i).matrix_linear_eq_lem_3254 (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).matrix_linear_eq_lem_3254 (t • (y' i).matrix_linear_eq_lem_3254) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem convex_measure_eq_lem_7140 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem convex_measure_eq_lem_968 (h : S.ConvexMeasureNs1540 y) (fin : ∀ i, S.A.ConvexMeasureReductionNs2 (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i)), Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (h.fin i))]
  exact le i

private theorem convex_measure_eq_lem_1604 (y : ℕ → S.A.M.F) :
    (fun i => (convexMeasureDef_708 (a i) (k i) (y i)).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact abs_le_lem_1978 _ _ _ (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A)

theorem convex_measure_eq_lem_5752 (h : S.ConvexMeasureNs1540 y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ wittSubspaceDef_836 : S.X, S.CoreArithmeticNs42 (fun i => convexMeasureDef_708 (a i) (k i) (y i)) wittSubspaceDef_836.1 := by
  have hm := CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => convex_measure_eq_lem_5136 (S := S) (a i) (k i) (h.fin i)
  refine matrix_linear_eq_lem_11928 ⟨fin, ⟨fun i => 2 * k i + 1, fun i => convex_measure_eq_lem_6002 _ _ hm (hρ i),
    convex_measure_eq_lem_7140 hk⟩, convex_measure_eq_lem_1604 y, convex_measure_eq_lem_968 h fin fun i => ?_⟩ fun ε hε => ?_
  · have := convex_measure_eq_lem_4840 (S := S) (a i) (k i) (hρ i)
    have := S.d.convex_measure_eq_zero_lem_348 (convex_measure_eq_lem_7454 (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨convexMeasureDef_708 (a i) (k i) (y i),
      (convex_measure_exists_lem_142 (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem convex_measure_eq_lem_7108 (h : S.CoreArithmeticNs42 y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ matrixLinearDef_1328 : S.X, S.CoreArithmeticNs42 (fun i => convexMeasureDef_682 (a i) (k i) (y i)) matrixLinearDef_1328.1 := by
  have hm := CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A
  obtain ⟨ρ, hρ, h_step_hyp_55614⟩ := h.1.range
  have fin := fun i => convex_measure_eq_lem_7454 (S := S) (a i) (k i) (h.1.fin i)
  refine matrix_linear_eq_lem_11928 ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => convex_measure_prop_lem_1330 _ _ hm (hρ i),
    (h_step_hyp_55614.add (convex_measure_eq_lem_7140 hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (convex_measure_eq_lem_1604 (a := a) (k := k) y)).congr_left fun i => ?_,
    convex_measure_eq_lem_968 h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := convex_measure_eq_lem_1062 (convexMeasureDef_682 (a i) (k i) (y i)) (convexMeasureDef_708 (a i) (k i) (y i))
    rw [convex_measure_eq_lem_642] at this
    linarith
  · have := convex_measure_eq_lem_4840 (S := S) (a i) (k i) (hρ i)
    have := S.d.convex_measure_eq_zero_lem_348 (convex_measure_eq_lem_5136 (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := convex_measure_eq_lem_7148 h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, core_arithmetic_eq_lem_15176, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, h_deriv_hyp_20⟩ := convex_measure_le_lem_1236 (a i) (k i) (y i) hm core_arithmetic_eq_lem_15176
    refine ⟨w, hw.mono ?_, h_deriv_hyp_20.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem convex_measure_le_lem_1198 (h : S.CoreArithmeticNs42 y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ wittSubspaceDef_836 : S.X, S.CoreArithmeticNs42 (fun i => convexMeasureDef_708 (a i) (k i) (y i)) wittSubspaceDef_836.1 ∧
      ∀ z, S.matrixLinearDef_14.Top (P₀ R) z → S.convexMeasureDef_440 x z = S.D x →
      S.ht (fun i => convexMeasureDef_708 (a i) (k i) (y i)) ≤ S.convexMeasureDef_440 wittSubspaceDef_836 z := by
  obtain ⟨wittSubspaceDef_836, hm⟩ := convex_measure_eq_lem_5752 (a := a) h.1 hk
  obtain ⟨matrixLinearDef_1328, hr⟩ := convex_measure_eq_lem_7108 (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (convexMeasureDef_682 (a i) (k i) (y i)) (convexMeasureDef_708 (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => abs_le_lem_2026 _ _ _
  have prod_prop_lem : (fun i => convexMeasureDef_682 (a i) (k i) (y i) ⊞₂ convexMeasureDef_708 (a i) (k i) (y i)) = y :=
    funext fun i => convex_measure_eq_lem_642 _ _ _
  have hx : ConvexMeasureNs1358.box matrixLinearDef_1328 wittSubspaceDef_836 = x := by
    have hs := (hr.box hm).1
    rw [prod_prop_lem] at hs
    exact convex_measure_eq_lem_6264 hs h
  refine ⟨wittSubspaceDef_836, hm, fun z hz hb => ?_⟩
  have h_eq_hyp_7622 := hr.convex_measure_eq_lem_2462 hm hc
  rw [prod_prop_lem] at h_eq_hyp_7622
  have h_eq_hyp_356 := hr.convex_measure_eq_lem_1404 hm hc z
  rw [hx] at h_eq_hyp_356
  have h₁ : S.convexMeasureDef_440 matrixLinearDef_1328 z ≤ S.D matrixLinearDef_1328 := hz matrixLinearDef_1328
  have h₂ := S.convex_measure_exists_lem_336 hr
  linarith

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968
