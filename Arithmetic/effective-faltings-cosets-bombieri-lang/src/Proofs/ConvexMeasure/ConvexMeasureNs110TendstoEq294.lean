module

public import Proofs.ConvexMeasure.ConvexMeasureNs110ConvexMeasureEq
public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {G : Type} [Group G]

section ConvexMeasureNs1194
variable {M : ConvexMeasureNs826.{0} K} {b b' : M.F} {c : ℕ → ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : ∀ n, ConvexMeasureNs538 b b' (n + 1) (c n))
include hc

theorem tendsto_eq_lem_294 : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.mass_2)).add (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).integral_le_lem n.succ_ne_zero) lim

theorem tendsto_eq_lem_310 (h : FilteredRingGrading.ConvexMeasureShiftNs b b') (x : M.F) :
    Tendsto (fun n => tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) b) atTop (𝓝 (tensorLiouvilleDef_126 x b)) ∧
      Tendsto (fun n => tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) b') atTop (𝓝 (-tensorLiouvilleDef_126 x b)) := by
  have lim := (tendsto_eq_lem_294 hc).const_mul (2 * norm_integral_eq_of_measurable_lem x)
  rw [mul_zero] at lim
  have norm_le_lem_740 : ∀ n, |tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) b - tensorLiouvilleDef_126 x b| ≤ 2 * norm_integral_eq_of_measurable_lem x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) b' - -tensorLiouvilleDef_126 x b| ≤ 2 * norm_integral_eq_of_measurable_lem x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (abs_le_lem_896 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (abs_le_lem_896 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (abs_le_lem_896 x (δ • (c n).z) b)
    have h₄ := (((c n).matrix_linear_eq_lem_3368.smul δ).polynomial_rings_iff_lem_330 _).1 ((c n).matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (convex_measure_eq_lem_2986 (c n) x) δ)
    have h₅ : tensorLiouvilleDef_126 ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) (δ • (c n).z) = tensorLiouvilleDef_126 x (δ • (c n).z) := by
      rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, (c n).convex_measure_eq_lem_5296]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (norm_le_lem_740 n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (norm_le_lem_740 n).2) lim)⟩

theorem convex_measure_le_lem_2360 (h : FilteredRingGrading.ConvexMeasureShiftNs b b') {N : ConvexMeasureNs826.{0} K} {g : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V' : N.F} (hg : ConvexMeasureNs826.TensorLiouvilleNs98 g b V')
    (n : ℕ) (x y : M.F) : dist (g.convexMeasureDef_370 x) (g.convexMeasureDef_370 y) ≤ dist ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) ((c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) := by
  obtain rfl := convex_measure_eq_lem_4538 hg h
  have factor := fun w => (hc n).convex_measure_eq_lem_4542 n.succ_ne_zero g hg.matrix_linear_eq_lem_3368 (hg.integral_eq_lem_164 w).le (hg.polynomial_rings_prop_lem_2038 w)
  rw [← factor x, ← factor y]
  simpa using g.convex_measure_le_lem_844.dist_le_mul _ _
end ConvexMeasureNs1194

theorem convex_measure_prop_lem_744 {M N P : ConvexMeasureNs826.{0} K} {g : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {D : ConvexMeasureNs826.ConvexMeasureNs2184 M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : ConvexMeasureNs826.TensorLiouvilleNs98 g V V') (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (D.convexMeasureDef_370 V) W) (polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 (D.convexMeasureDef_370 V) W (D.convexMeasureDef_370 x))
    (integral_eq_lem_164 : ∀ x, tensorLiouvilleDef_126 (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 V) = tensorLiouvilleDef_126 x V)
    (le : ∀ x y, dist (g.convexMeasureDef_370 x) (g.convexMeasureDef_370 y) ≤ dist (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 y)) : ConvexMeasureNs826.TensorLiouvilleNs98 D V W := by
  refine ⟨matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038, integral_eq_lem_164, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.convexMeasureDef_370 (r • V ⊞₂ w) = D.convexMeasureDef_370 w ⊞₂ r • D.convexMeasureDef_370 V := fun r w => by
    rw [convex_measure_eq_lem_5090, D.core_arithmetic_eq_lem_24402, D.core_arithmetic_eq_lem_14476]
    rw [D.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, integral_eq_lem_164]
  have ge : dist (D.convexMeasureDef_370 x) (D.convexMeasureDef_370 y) ≤ dist (g.convexMeasureDef_370 x) (g.convexMeasureDef_370 y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (matrix_linear_eq_lem_3368.smul r).convex_measure_eq_lem_7224 (matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (polynomial_rings_prop_lem_2038 x) r) (matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (polynomial_rings_prop_lem_2038 y) r), ← box, ← box]
    simpa using D.convex_measure_le_lem_844.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem convex_measure_exists_lem_406 (S : MatrixLinearNs1402 K G) (b b' : S.src.M.F) (h : FilteredRingGrading.ConvexMeasureShiftNs (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b'))
    (hb : ∀ g, S.src.a.convexMeasureDef_370 g b = b) (hb' : ∀ g, S.src.a.convexMeasureDef_370 g b' = b') :
    ∃ (T : MatrixLinearNs1402 K G) (E : Ext S T) (c : ConvexMeasureNs552 S.src.a T.src.a), ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 b (E.i.convexMeasureDef_370 b') ∧
      (∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → c.convexMeasureDef_370 x = E.i.convexMeasureDef_370 x) ∧
      ∀ x, tensorLiouvilleDef_126 (S.d.convexMeasureDef_370 x) (S.d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b → FilteredRingGrading.WittSubspacePointsNs4 (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b') (S.d.convexMeasureDef_370 x) →
        T.d.convexMeasureDef_370 (c.convexMeasureDef_370 x) = E.i'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x) := by
  have ho : FilteredRingGrading.ConvexMeasureShiftNs b b' := convex_measure_eq_lem_2786 S.d.toConvexMeasureNs2184 h
  choose c hc using fun n : ℕ => convex_measure_exists_lem_200 ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass_2 = 1 := fun _ => S.src.one
  obtain ⟨D, matrixLinearDef_1292, convexMeasureDef_370⟩ := E.U.tendsto_eq_lem_138 one Set.univ univ_mem fun n _ => (c n).core_arithmetic_le_of_poly_lem_2
  have matrix_linear_eq_zero_lem_1696 := fun x => (convexMeasureDef_370 x (fun n => (c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) fun _ _ => rfl).1
  have lim := fun x => (convexMeasureDef_370 x (fun n => (c n).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) fun _ _ => rfl).2
  have zmod_eq_lem_226 : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.matrixLinearDef_1292 ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.matrixLinearDef_1292 ι A) := fun g ι _ A => by
    rw [matrixLinearDef_1292 ι A _ fun _ _ => rfl, E.act]
    symm
    refine (matrixLinearDef_1292 ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).finrank_abs_zmod_ne_zero_lem ho S.src.a g (hb g) (hb' g)
    exact (convex_measure_eq_lem_4930 (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → D.convexMeasureDef_370 x = E.i.convexMeasureDef_370 x := fun x hx => by
    rw [lim, E.tensor_liouville_eq_lem_556]
    exact congrArg _ (funext fun n => convex_measure_ne_zero_lem_220 (c n) ((hc n).polynomial_rings_prop_lem_2038 x hx))
  have prod : ∀ x, tensorLiouvilleDef_126 (D.convexMeasureDef_370 x) (E.i.convexMeasureDef_370 b) = tensorLiouvilleDef_126 x b ∧ tensorLiouvilleDef_126 (D.convexMeasureDef_370 x) (E.i.convexMeasureDef_370 b') = -tensorLiouvilleDef_126 x b := fun x => by
    rw [lim, E.tensor_liouville_eq_lem_556, E.tensor_liouville_eq_lem_556]
    exact ⟨tendsto_nhds_unique (E.U.tendsto_eq_lem_540 one (matrix_linear_eq_zero_lem_1696 x) (CoreArithmeticNs236.const b))
        ((tendsto_eq_lem_310 hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendsto_eq_lem_540 one (matrix_linear_eq_zero_lem_1696 x) (CoreArithmeticNs236.const b'))
        ((tendsto_eq_lem_310 hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (E.i.convexMeasureDef_370 b) (E.i.convexMeasureDef_370 b') := (convex_measure_eq_lem_2072 _ _).2 ho
  rw [← fix b ho.convex_measure_eq_lem_3640] at prod matrix_linear_eq_lem_3368
  obtain ⟨N, g, V', hg⟩ := S.src.M.tensor_liouville_exists_lem_64 b
  refine ⟨T, E.toExt, ⟨D, zmod_eq_lem_226⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine convex_measure_prop_lem_744 hg matrix_linear_eq_lem_3368 (fun x => (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendsto_eq_lem_554 one (matrix_linear_eq_zero_lem_1696 x) (matrix_linear_eq_zero_lem_1696 y)) fun n => convex_measure_le_lem_2360 hc ho hg n x y
  · refine (congrArg T.d.convexMeasureDef_370 (lim x)).trans ?_
    rw [E.tensor_liouville_eq_lem_362 (matrix_linear_eq_zero_lem_1696 x), E.tensor_liouville_eq_lem_164]
    exact congrArg _ (funext fun n => (hc n).convex_measure_eq_lem_4542 n.succ_ne_zero S.d.toConvexMeasureNs2184 h hip hx)

theorem convex_measure_exists_lem_358 (O : ConvexMeasureNs4 K G) (V : O.M.F) (hV : ∀ g, O.a.convexMeasureDef_370 g V = V) :
    ∃ (O' : ConvexMeasureNs4 K G) (c : ConvexMeasureNs552 O.a O'.a) (V' : O'.M.F),
      ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 V V' ∧ ∀ g, O'.a.convexMeasureDef_370 g V' = V' := by
  obtain ⟨N, d, V', a', matrixLinearDef_1292, zmod_eq_lem_226, fix, -⟩ := O.M.tensor_liouville_exists_lem_10 V ⟨O.a.toConvexMeasureNs1594, O.a.matrixLinearDef_900⟩ hV
  exact ⟨⟨N, ⟨a'.toConvexMeasureNs1594, a'.matrixLinearDef_900⟩, d.mass_2.trans O.one⟩, ⟨d, zmod_eq_lem_226⟩, V', matrixLinearDef_1292, fix⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
