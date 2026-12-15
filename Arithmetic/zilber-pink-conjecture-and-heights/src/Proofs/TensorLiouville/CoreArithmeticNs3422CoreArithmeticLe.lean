module
public import Proofs.ConvexMeasure.HeightsConvexMeasure686Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart58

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
  have mean : (fun i => (y' i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (core_arithmetic_eq_of_tendsto_lem_4 S sum_ne_zero_of_abs_lem))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).integrable_integral_eq_of_tendsto_lem (y i).integrable_integral_eq_of_tendsto_lem
    have h₂ := FilteredRingGrading.abs_le_lem_2170 (convex_measure_eq_lem_1214 S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, convex_measure_eventually_lem_100 S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.ConvexMeasureNs1540 y' := ⟨fin, ⟨ρ, convexMeasureDef_462, hρ⟩, mean, matrix_linear_mem_of_mvpoly_poly_lem_134⟩
  exact ⟨h.tensor_liouville_prop_lem_4 adm sum_ne_zero_of_abs_lem, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 adm).1 (height ε hε)⟩

theorem tendsto_eventually_lem_28 (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem tendsto_eq_lem_94 (h : S.CoreArithmeticNs42 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.ConvexMeasureCalculusNs a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).convex_measure_le_lem_8 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, separable_eq_lem_16, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.tendsto_eq_lem_554 separable_eq_lem_16).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).ConvexMeasureNs78 ((n i : ℝ≥0) : ℝ) :=
    h₂.computable_exists_lem_38.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := FilteredRingGrading.convex_measure_le_lem_3614 (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem core_arithmetic_exists_lem_240 (h : S.CoreArithmeticNs42 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.ConvexMeasureCalculusNs a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (n i) := by
  obtain ⟨ρ, convexMeasureDef_462, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).convex_measure_le_lem_8 (n i : ℝ≥0)
  have IsCombinatoricsGraphLtPred34 := fun i => convex_measure_iff_lem_282 (convexMeasureDef_462 i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).convex_measure_le_lem_8 (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), convex_measure_eventually_lem_100 S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.convex_measure_eventually_lem_166 (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := core_arithmetic_le_of_tendsto_lem_8 h fin IsCombinatoricsGraphLtPred34 hn (tendsto_eq_lem_94 h approx) low
  exact ⟨_, rep, le, IsCombinatoricsGraphLtPred34⟩

variable (S) in
theorem core_arithmetic_eq_lem_20126 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem core_arithmetic_exists_lem_1126 (hx : x ∈ S.ArtinGaloisNs2378) (h : S.CoreArithmeticNs42 y x) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, polynomial_rings_eq_lem_148⟩ := hx
  refine core_arithmetic_exists_lem_240 h (n := fun i => S.lam i ^ 2) (core_arithmetic_eq_lem_20126 S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 polynomial_rings_eq_lem_148 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(tendsto_eventually_lem_44 S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem core_arithmetic_prop_lem_3372 {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi h_eq_hyp_2782
  exact ⟨Nat.le_findGreatest h_eq_hyp_2782 hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) h_eq_hyp_2782 hi _ le_rfl⟩

theorem core_arithmetic_exists_lem_934 (h : S.CoreArithmeticNs42 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.ArtinGaloisNs2378, ∃ y', S.CoreArithmeticNs42 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' core_arithmetic_prop_of_prime_lem_8 y'' rep close low using fun k => approx _ (ε_pos k)
  choose z separable_eq_lem_16 hz convexMeasureDef_462 using fun k => core_arithmetic_exists_lem_1126 (core_arithmetic_prop_of_prime_lem_8 k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.tendsto_eq_lem_554 (separable_eq_lem_16 k)).eventually (gt_mem_nhds (close k))).and
      ((ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 (S := S) (separable_eq_lem_16 k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := core_arithmetic_prop_lem_3372 R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, core_arithmetic_le_of_tendsto_lem_8 h (fun i => (separable_eq_lem_16 (κ i)).1.fin i) (fun i => convexMeasureDef_462 (κ i) i) (core_arithmetic_eq_lem_20126 S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem core_arithmetic_eventually_lem_36 (a : ℝ≥0) : LipschitzWith 1 (S.convexMeasureDef_188 a) :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose_spec.1

theorem core_arithmetic_eq_lem_9316 {a : ℝ≥0} (h : S.CoreArithmeticNs42 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).convex_measure_le_lem_8 (a * S.lam i) = y i) : S.convexMeasureDef_188 a x = x := by
  have centre := h.tendsto_eq_lem_524.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [CoreArithmeticNs1618.abs_eq_zero_lem_132, FilteredRingGrading.convex_measure_eq_zero_lem_720] using (S.abs_integral_eq_lem_10 a i).dist_le_mul (y i) 0
  have e : S.convexMeasureDef_188 a (TensorLiouvilleNs162.mk ⟨y, ⟨C, hC⟩⟩) = TensorLiouvilleNs162.mk ⟨_, bdd⟩ :=
    (TensorLiouvilleNs162.convex_measure_eq_lem_2872 _ 1 (S.abs_integral_eq_lem_10 a) (S.abs_eq_zero_lem_132 a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (TensorLiouvilleNs162.tendsto_abs_iff_lem.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).matrix_linear_eq_lem_3254 / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254 (y i)
  rw [hi, abs_eq_lem_392, dist_comm]

theorem core_arithmetic_eq_lem_22722 {a a' : ℝ≥0} (h : x ∈ S.ConvexMeasureCalculusNs a) (ha : a + 1 ≤ a') : S.convexMeasureDef_188 a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine core_arithmetic_eq_lem_9316 rep ?_
  filter_upwards [hy, convex_measure_eventually_lem_86 S] with i hi hl
  refine (hi.computable_exists_lem_38.mono ?_).convex_measure_le_lem_2782
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs3422
