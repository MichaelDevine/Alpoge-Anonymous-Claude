module

public import Proofs.ConvexMeasure.ConvexMeasureNs1968Shift
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1968
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def IsConvexMeasureEventuallyPred10 (S : ConvexMeasureNs30 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.ConvexMeasureNs78 (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem convex_measure_eq_lem_7148 (h : S.CoreArithmeticNs42 y x.1) : IsConvexMeasureEventuallyPred10 S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.convex_measure_eq_lem_3210.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.convex_measure_eventually_lem_86] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.matrix_linear_eq_lem_11786 y i).convex_measure_le_lem_8 c, mul_comm (c : ℝ) _ ▸ (convex_measure_prop_lem_1338 _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem matrix_linear_eq_lem_11928 (h : S.ConvexMeasureNs1540 y) (ht : IsConvexMeasureEventuallyPred10 S y) : ∃ x : S.X, S.CoreArithmeticNs42 y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.CoreArithmeticNs42 y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine ConvexMeasureNs1540.core_arithmetic_exists_of_abs_lem h ⟨1 + c, hc.mono fun i ⟨v, core_arithmetic_eq_lem_15176, sum_ne_zero_of_abs_lem⟩ => ?_⟩
    have short := core_arithmetic_eq_lem_15176.abs_le_lem_2132 (by positivity) (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add sum_ne_zero_of_abs_lem short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.core_arithmetic_prop_of_prime_lem_8 fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, core_arithmetic_eq_lem_15176, sum_ne_zero_of_abs_lem⟩ => (witt_subspace_le_lem_1156 core_arithmetic_eq_lem_15176 _).trans (by linarith)⟩

theorem convex_measure_eq_lem_6264 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendsto_eq_lem_344 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).matrix_linear_eq_lem_3254 (t • (y' i).matrix_linear_eq_lem_3254) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, sum_ne_zero_of_abs_lem, -⟩ := h'.smul t
  have err := (h.tendsto_eq_lem_524.2.2.add (h'.tendsto_eq_lem_524.2.2.const_mul (t : ℝ))).add
    (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendsto_eq_lem_554 rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).matrix_linear_eq_lem_3254), sum_ne_zero_of_abs_lem i, CoreArithmeticNs3666.convex_measure_eq_zero_lem t (y' i) (y' i).matrix_linear_eq_lem_3254]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem convex_measure_eq_lem_7140 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem convex_measure_eq_lem_968 (h : S.ConvexMeasureNs1540 y) (fin : ∀ i, S.A.ConvexMeasureReductionNs2 (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem convex_measure_eq_lem_1604 (y : ℕ → S.A.M.F) :
    (fun i => (convexMeasureDef_708 (a i) (k i) (y i)).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (.of_forall fun _ => abs_le_lem_1978 _ _ _ (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A)))

theorem convex_measure_eq_lem_5752 (h : S.ConvexMeasureNs1540 y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ wittSubspaceDef_836 : S.X, S.CoreArithmeticNs42 (fun i => convexMeasureDef_708 (a i) (k i) (y i)) wittSubspaceDef_836.1 := by
  obtain ⟨ρ, convexMeasureDef_462, -⟩ := h.range
  have fin := fun i => convex_measure_eq_lem_5136 (a i) (k i) (h.fin i)
  refine matrix_linear_eq_lem_11928 ⟨fin, ⟨_, fun i => convex_measure_eq_lem_6002 _ _ (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A) (convexMeasureDef_462 i), convex_measure_eq_lem_7140 hk⟩,
    convex_measure_eq_lem_1604 y, convex_measure_eq_lem_968 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (convex_measure_exists_lem_142 _ (k i) _ (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [convex_measure_eq_lem_4840 (a i) (k i) (convexMeasureDef_462 i), S.d.convex_measure_eq_zero_lem_348 (convex_measure_eq_lem_7454 (a i) (k i) (h.fin i))]

theorem convex_measure_eq_lem_7108 (h : S.CoreArithmeticNs42 y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ matrixLinearDef_1328 : S.X, S.CoreArithmeticNs42 (fun i => convexMeasureDef_682 (a i) (k i) (y i)) matrixLinearDef_1328.1 := by
  obtain ⟨ρ, convexMeasureDef_462, hρ⟩ := h.1.range
  have fin := fun i => convex_measure_eq_lem_7454 (a i) (k i) (h.1.fin i)
  refine matrix_linear_eq_lem_11928 ⟨fin, ⟨_, fun i => convex_measure_prop_lem_1330 _ _ (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A) (convexMeasureDef_462 i), ?_⟩, ?_,
    convex_measure_eq_lem_968 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (convex_measure_eq_lem_7140 hk)
  · refine (h.1.mean.sub (convex_measure_eq_lem_1604 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← convex_measure_eq_lem_1062, convex_measure_eq_lem_642]
  · linarith [convex_measure_eq_lem_4840 (a i) (k i) (convexMeasureDef_462 i), S.d.convex_measure_eq_zero_lem_348 (convex_measure_eq_lem_5136 (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := convex_measure_eq_lem_7148 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, core_arithmetic_eq_lem_15176, sum_ne_zero_of_abs_lem⟩ hi
    obtain ⟨w, hw, mvpoly_poly_val_iff_lem_2⟩ := convex_measure_le_lem_1236 (a i) (k i) (y i) (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A) core_arithmetic_eq_lem_15176
    exact ⟨w, hw.mono (by push_cast; linarith), mvpoly_poly_val_iff_lem_2.trans sum_ne_zero_of_abs_lem⟩

theorem convex_measure_le_lem_1198 (h : S.CoreArithmeticNs42 y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ wittSubspaceDef_836 : S.X, S.CoreArithmeticNs42 (fun i => convexMeasureDef_708 (a i) (k i) (y i)) wittSubspaceDef_836.1 ∧ ∀ z, S.matrixLinearDef_14.Top (P₀ R) z → S.convexMeasureDef_440 x z = S.D x →
      S.ht (fun i => convexMeasureDef_708 (a i) (k i) (y i)) ≤ S.convexMeasureDef_440 wittSubspaceDef_836 z := by
  obtain ⟨wittSubspaceDef_836, hm⟩ := convex_measure_eq_lem_5752 (a := a) h.1 hk
  obtain ⟨matrixLinearDef_1328, hr⟩ := convex_measure_eq_lem_7108 (a := a) h hk
  refine ⟨wittSubspaceDef_836, hm, fun z top matrix_linear_eq_zero_lem_1696 => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (convexMeasureDef_682 (a i) (k i) (y i)) (convexMeasureDef_708 (a i) (k i) (y i)) :=
    .of_forall fun i => abs_le_lem_2026 _ _ _
  have matrixDef_584 := hr.convex_measure_eq_lem_2462 hm chain
  have sum := (hr.box hm).1
  simp only [convex_measure_eq_lem_642] at matrixDef_584 sum
  obtain rfl : x = matrixLinearDef_1328 ⊞ wittSubspaceDef_836 := convex_measure_eq_lem_6264 h sum
  have IsCombinatoricsGraphLtPred14 : S.convexMeasureDef_440 matrixLinearDef_1328 z ≤ S.D matrixLinearDef_1328 := top matrixLinearDef_1328
  linarith [hr.convex_measure_eq_lem_1404 hm chain z, S.convex_measure_exists_lem_336 hr, show S.ht (fun i => y i) = S.ht y from rfl]

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968
