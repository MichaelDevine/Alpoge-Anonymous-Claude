module

public import Proofs.ConvexMeasure.HeightsConvexMeasure686
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart27

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs3422
open CoreArithmeticNs1618
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' : S.convexMeasureDef_686} {y y' : ℕ → S.A.M.F}

theorem core_arithmetic_le_of_tendsto_lem_8 (h : S.CoreArithmeticNs42 y x) (fin : ∀ i, S.A.ConvexMeasureReductionNs2 (y' i)) {ρ : ℕ → ℕ} (convexMeasureDef_462 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (sum_ne_zero_of_abs_lem : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).integrable_integral_eq_of_tendsto_lem - (y' i).integrable_integral_eq_of_tendsto_lem) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (FilteredRingGrading.abs_le_lem_2170 (convex_measure_eq_lem_1214 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (core_arithmetic_eq_of_tendsto_lem_4 S sum_ne_zero_of_abs_lem))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, convex_measure_eventually_lem_100 S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.ConvexMeasureNs1540 y' := ⟨fin, ⟨ρ, convexMeasureDef_462, hρ⟩, mean, bound⟩
  exact ⟨h.tensor_liouville_prop_lem_4 adm sum_ne_zero_of_abs_lem,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 adm).1 (height ε hε)⟩

theorem tendsto_eventually_lem_28 (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendsto_eq_lem_554 h') (by simpa only [dist_self, zero_div] using
               tendsto_const_nhds))

theorem tendsto_eq_lem_94 (h : S.CoreArithmeticNs42 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.ConvexMeasureCalculusNs a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).convex_measure_le_lem_8 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, convexMeasureDef_462⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [convexMeasureDef_462, range, (h.tendsto_eq_lem_554 rep).eventually_lt_const close] with i hb hn hi
  have tail := FilteredRingGrading.convex_measure_le_lem_3614 (x := y i) (R := n i) (hb.core_arithmetic_le_lem_78 hn).computable_exists_lem_38
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem core_arithmetic_exists_lem_240 (h : S.CoreArithmeticNs42 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.ConvexMeasureCalculusNs a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (n i) := by
  obtain ⟨ρ, convexMeasureDef_462, -⟩ := h.1.range
  have IsCombinatoricsGraphLtPred34 := fun i => convex_measure_iff_lem_282 (convexMeasureDef_462 i) (n i)
  have main := core_arithmetic_le_of_tendsto_lem_8 h (fun i => (h.1.fin i).convex_measure_le_lem_8 (n i)) IsCombinatoricsGraphLtPred34 hn (tendsto_eq_lem_94 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), convex_measure_eventually_lem_100 S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.convex_measure_eventually_lem_166 (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, IsCombinatoricsGraphLtPred34⟩

variable (S) in
theorem core_arithmetic_eq_lem_20126 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem core_arithmetic_exists_lem_1126 (hx : x ∈ S.ArtinGaloisNs2378) (h : S.CoreArithmeticNs42 y x) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (S.lam i ^ 2) := by
  refine core_arithmetic_exists_lem_240 h (core_arithmetic_eq_lem_20126 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendsto_eventually_lem_44 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem core_arithmetic_exists_lem_934 (h : S.CoreArithmeticNs42 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.ArtinGaloisNs2378, ∃ y', S.CoreArithmeticNs42 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.ConvexMeasureReductionNs2 (w i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', core_arithmetic_prop_of_prime_lem_8, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, coeff_deg_le_of_mvpoly_poly_lem, le, convexMeasureDef_462⟩ := core_arithmetic_exists_lem_1126 core_arithmetic_prop_of_prime_lem_8 rep
    exact ⟨w, fun i => ⟨coeff_deg_le_of_mvpoly_poly_lem.1.fin i, convexMeasureDef_462 i⟩, ((h.tendsto_eq_lem_554 coeff_deg_le_of_mvpoly_poly_lem).eventually_lt_const close).and
      ((ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 coeff_deg_le_of_mvpoly_poly_lem.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := core_arithmetic_prop_lem_3372 R.U R.hU _ small
  have polynomial_rings_le_lem_78 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, core_arithmetic_le_of_tendsto_lem_8 h (fun i => (good _ i).1) (fun i => (good _ i).2) (core_arithmetic_eq_lem_20126 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) polynomial_rings_le_lem_78)
    fun ε hε => ?_⟩
  filter_upwards [diag, polynomial_rings_le_lem_78.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem core_arithmetic_eventually_lem_36 (a : ℝ≥0) : LipschitzWith 1 (S.convexMeasureDef_188 a) :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose_spec.1

theorem core_arithmetic_eq_lem_9316 {a : ℝ≥0} (h : S.CoreArithmeticNs42 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).convex_measure_le_lem_8 (a * S.lam i) = y i) : S.convexMeasureDef_188 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.convex_measure_le_lem_8 a
  refine tendsto_eventually_lem_28 rep (h.tensor_liouville_prop_lem_4 rep.1 ?_)
  have bound := h.tendsto_eq_lem_524.2.2.add (tendsto_eq_of_abs_lem_12 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).matrix_linear_eq_lem_3254).trans (by linarith)) (Nat.cast_nonneg _)

theorem core_arithmetic_eq_lem_22722 {a a' : ℝ≥0} (h : x ∈ S.ConvexMeasureCalculusNs a) (ha : a + 1 ≤ a') : S.convexMeasureDef_188 a' x = x := by
  obtain ⟨y, rep, convexMeasureDef_462⟩ := h
  refine core_arithmetic_eq_lem_9316 rep ?_
  filter_upwards [convexMeasureDef_462, convex_measure_eventually_lem_86 S] with i hi h₁
  refine FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (hi.computable_exists_lem_38.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs3422
