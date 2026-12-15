module

public import Proofs.ConvexMeasure.ConvexMeasureNs110ConvexMeasureEqPart2
public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem tendsto_eq_lem_50 {M : ConvexMeasureNs826.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, norm_integral_eq_of_measurable_lem (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => tensorLiouvilleDef_126 (y n) (u n) - tensorLiouvilleDef_126 (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := convex_measure_le_lem_486 (y n) 0 (u n) v
  have h₂ := convex_measure_le_lem_486 (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [convex_measure_eq_zero_lem_578, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section ConvexMeasureNs1194
variable {M : ConvexMeasureNs826.{0} K} {b b' : M.F} {c : ℕ → ConvexMeasureNs2026.ConvexMeasureNs20 M}
  (hc : ∀ n, ConvexMeasureNs538 b b' (n + 1) (c n))
include hc
theorem tendsto_eq_lem_294 :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have submodule_mem_lem_284 := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.mass_2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((FilteredRingGrading.tendsto_abs_integral_eq_lem b).comp submodule_mem_lem_284))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).integral_le_lem n.succ_ne_zero) lim
theorem tendsto_eq_lem_310 (h : FilteredRingGrading.ConvexMeasureShiftNs b b') (x : M.F) :
    Tendsto (fun n => tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) b) atTop (𝓝 (tensorLiouvilleDef_126 x b)) ∧
      Tendsto (fun n => tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) b') atTop (𝓝 (-tensorLiouvilleDef_126 x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendsto_eq_lem_294 hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((tendsto_eq_lem_294 hc).congr fun n => ((hc n).dist_le' h).symm)
  have IsMvpolyPolyCardExistsPred10 n : norm_integral_eq_of_measurable_lem ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) ≤ norm_integral_eq_of_measurable_lem x := ((c n).core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048 x).le
  have sum n := ((c n).matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (convex_measure_eq_lem_2986 (c n) x)
  have sum_ne_zero_of_abs_lem := (tendsto_eq_lem_50 (y := fun _ => x) (fun _ => le_rfl) hw).add_const (tensorLiouvilleDef_126 x b)
  simp only [sub_add_cancel, zero_add] at sum_ne_zero_of_abs_lem
  have l₁ := sum_ne_zero_of_abs_lem.sub (tendsto_eq_lem_50 IsMvpolyPolyCardExistsPred10 hw)
  have l₂ := sum_ne_zero_of_abs_lem.neg.sub (tendsto_eq_lem_50 IsMvpolyPolyCardExistsPred10 hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [convex_measure_eq_lem_5064, eq_neg_of_add_eq_zero_right (sum n), (c n).convex_measure_eq_lem_5296] <;> ring
theorem convex_measure_le_lem_2360 (h : FilteredRingGrading.ConvexMeasureShiftNs b b') {N : ConvexMeasureNs826.{0} K} {g : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V' : N.F}
    (hg : ConvexMeasureNs826.TensorLiouvilleNs98 g b V') (n : ℕ) (x y : M.F) :
    dist (g.convexMeasureDef_370 x) (g.convexMeasureDef_370 y) ≤ dist ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) := by
  have matrix_linear_eq_lem_3368 := convex_measure_prop_lem_106 g h (by rw [convex_measure_eq_lem_500, hg.integral_eq_lem_164, convex_measure_eq_lem_500])
  have statement_type_bridge z : g.convexMeasureDef_370 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 z) = g.convexMeasureDef_370 z := (hc n).convex_measure_eq_lem_4542 n.succ_ne_zero g matrix_linear_eq_lem_3368
    (hg.integral_eq_lem_164 z).le (convex_measure_eq_lem_5682 hg.matrix_linear_eq_lem_3368 matrix_linear_eq_lem_3368 (hg.polynomial_rings_prop_lem_2038 b') ▸ hg.polynomial_rings_prop_lem_2038 z)
  simpa [statement_type_bridge] using g.convex_measure_le_lem_844.dist_le_mul ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y)

end ConvexMeasureNs1194

theorem convex_measure_prop_lem_744 {M N P : ConvexMeasureNs826.{0} K} {g : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {D : ConvexMeasureNs826.ConvexMeasureNs2184 M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : ConvexMeasureNs826.TensorLiouvilleNs98 g V V') (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 V) W)
    (polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 (D.convexMeasureDef_370 V) W (D.convexMeasureDef_370 x)) (integral_eq_lem_164 : ∀ x, tensorLiouvilleDef_126 (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 V) = tensorLiouvilleDef_126 x V)
    (le : ∀ x y, dist (g.convexMeasureDef_370 x) (g.convexMeasureDef_370 y) ≤ dist (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 y)) :
    ConvexMeasureNs826.TensorLiouvilleNs98 D V W := by
  have shift (t : ℝ≥0) z : D.convexMeasureDef_370 (z ⊞₂ t • V) = D.convexMeasureDef_370 z ⊞₂ t • D.convexMeasureDef_370 V := by
    rw [D.core_arithmetic_eq_lem_24402, D.core_arithmetic_eq_lem_14476]
    rw [D.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, integral_eq_lem_164]
  have ge x y : dist (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 y) ≤ dist (g.convexMeasureDef_370 x) (g.convexMeasureDef_370 y) := by
    refine hg.tensor_liouville_eq_lem_672 x y ▸ le_ciInf fun t => ?_
    rw [← (matrix_linear_eq_lem_3368.smul t).convex_measure_eq_lem_7224 (matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (polynomial_rings_prop_lem_2038 x) t) (matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (polynomial_rings_prop_lem_2038 y) t),
      ← shift, ← shift]
    simpa using D.convex_measure_le_lem_844.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038, integral_eq_lem_164, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem convex_measure_exists_lem_406 (S : MatrixLinearNs1402 K G) (b b' : S.src.M.F) (h : FilteredRingGrading.ConvexMeasureShiftNs (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b'))
    (hb : ∀ g, S.src.a.convexMeasureDef_370 g b = b) (hb' : ∀ g, S.src.a.convexMeasureDef_370 g b' = b') :
    ∃ (T : MatrixLinearNs1402 K G) (E : Ext S T) (c : ConvexMeasureNs552 S.src.a T.src.a),
      ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 b (E.i.convexMeasureDef_370 b') ∧ (∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → c.convexMeasureDef_370 x = E.i.convexMeasureDef_370 x) ∧
      ∀ x, tensorLiouvilleDef_126 (S.d.convexMeasureDef_370 x) (S.d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b → FilteredRingGrading.WittSubspacePointsNs4 (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b') (S.d.convexMeasureDef_370 x) →
        T.d.convexMeasureDef_370 (c.convexMeasureDef_370 x) = E.i'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x) := by
  have complex_analytic_eq_lem_858 := convex_measure_eq_lem_2786 S.d.toConvexMeasureNs2184 h
  choose c hc using fun n : ℕ => convex_measure_exists_lem_200 complex_analytic_eq_lem_858 n.succ_ne_zero
  have mvpoly_poly_eventually_lem_2 := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass_2 = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, h_eq_hyp_1016⟩ := E.U.tendsto_eq_lem_138 one Set.univ univ_mem fun n _ => (c n).core_arithmetic_le_of_poly_lem_2
  have lim x := h_eq_hyp_1016 x _ fun _ _ => rfl
  have abs_le_lem_984 x (hx : FilteredRingGrading.WittSubspacePointsNs4 b b' x) : D.convexMeasureDef_370 x = E.i.convexMeasureDef_370 x := by
    rw [(lim x).2, E.tensor_liouville_eq_lem_556]
    exact congrArg _ (funext fun n => convex_measure_ne_zero_lem_220 (c n) ((hc n).polynomial_rings_prop_lem_2038 x hx))
  have h_eq_hyp_2392 := abs_le_lem_984 b complex_analytic_eq_lem_858.convex_measure_eq_lem_3640
  have core_arithmetic_eq_lem_12872 x : tensorLiouvilleDef_126 (D.convexMeasureDef_370 x) (E.i.convexMeasureDef_370 b) = tensorLiouvilleDef_126 x b ∧ tensorLiouvilleDef_126 (D.convexMeasureDef_370 x) (E.i.convexMeasureDef_370 b') = -tensorLiouvilleDef_126 x b := by
    have l := tendsto_eq_lem_310 hc complex_analytic_eq_lem_858 x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left mvpoly_poly_eventually_lem_2),
      tendsto_nhds_unique ?_ (l.2.mono_left mvpoly_poly_eventually_lem_2)⟩ <;>
      rw [(lim x).2, E.tensor_liouville_eq_lem_556] <;> exact E.U.tendsto_eq_lem_540 one (lim x).1 (CoreArithmeticNs236.const _)
  obtain ⟨N, g, V', hg⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 S.src.M b
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 b) (E.i.convexMeasureDef_370 b') := h_eq_hyp_2392 ▸ (convex_measure_eq_lem_2072 _ _).2 complex_analytic_eq_lem_858
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    convex_measure_prop_lem_744 hg matrix_linear_eq_lem_3368 (fun x => (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 ?_) (fun x => h_eq_hyp_2392 ▸ (core_arithmetic_eq_lem_12872 x).1)
      (fun x y => ?_), abs_le_lem_984, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).finrank_abs_zmod_ne_zero_lem complex_analytic_eq_lem_858 _ g (hb g) (hb' g)
    exact convex_measure_eq_lem_4930 _ _ g fix.1 fix.2 ι A
  · rw [h_eq_hyp_2392, (core_arithmetic_eq_lem_12872 x).1, (core_arithmetic_eq_lem_12872 x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.tendsto_eq_lem_554 one (lim x).1 (lim y).1)
      (.of_forall fun n => convex_measure_le_lem_2360 hc complex_analytic_eq_lem_858 hg n x y)
  · show T.d.convexMeasureDef_370 (D.convexMeasureDef_370 x) = _
    rw [(lim x).2, E.tensor_liouville_eq_lem_362 (lim x).1, E.tensor_liouville_eq_lem_164]
    exact congrArg _ (funext fun n => (hc n).convex_measure_eq_lem_4542 n.succ_ne_zero S.d.toConvexMeasureNs2184 h hip hk)
theorem convex_measure_exists_lem_358 (O : ConvexMeasureNs4 K G) (V : O.M.F) (hV : ∀ g, O.a.convexMeasureDef_370 g V = V) :
    ∃ (O' : ConvexMeasureNs4 K G) (c : ConvexMeasureNs552 O.a O'.a) (V' : O'.M.F),
      ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 V V' ∧ ∀ g, O'.a.convexMeasureDef_370 g V' = V' := by
  obtain ⟨N, d, V', a', matrixLinearDef_1292, zmod_eq_lem_226, fix, -⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_10 O.M V ⟨O.a.toConvexMeasureNs1594, O.a.matrixLinearDef_900⟩ hV
  exact ⟨⟨N, ⟨a'.toConvexMeasureNs1594, a'.matrixLinearDef_900⟩, (convex_measure_eq_lem_6134 d).trans O.one⟩, ⟨d, zmod_eq_lem_226⟩, V', matrixLinearDef_1292, fix⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
