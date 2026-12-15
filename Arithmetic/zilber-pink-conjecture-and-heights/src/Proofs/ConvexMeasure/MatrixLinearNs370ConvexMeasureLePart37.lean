module

public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part4
import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs2124)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

theorem convex_measure_le_lem_1206 {A B B' : towerBound → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem B' := by
  calc card_abs_prod_le_lem A ≤ card_abs_prod_le_lem fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem B' := measureReal_union_le _ _

theorem core_arithmetic_eq_lem_12090 {Γ : Type} (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := by
  funext ω; simp [convex_measure_eq_lem_1760, Equiv.Perm.inv_def]

theorem convex_measure_eq_lem_7176 {m : ℕ} [NeZero m] {E₁ E₂ : towerBound → ZMod m} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (c : ℤ) :
    MatrixLinearNs1134 (mvpolyPolyDef_42 E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (convex_measure_iff_lem_102.1 (h.comp (convex_measure_eq_lem_4216 e) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ c) E₂))).1

theorem convex_measure_prop_of_zmod_lem_34 {s : Sc} {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} {g : convexMeasureDef_312}
    (h : ConvexMeasureNs1482 s E (convex_measure_eq_lem_1760 g V)) (hV : Loc V) : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g⁻¹ E) V := by
  simpa [core_arithmetic_eq_lem_12090] using h.convex_measure_eq_lem_1760 (hV.convex_measure_eq_lem_1760 g) g⁻¹

theorem convex_measure_prop_of_zmod_lem_120 {s : Sc} (matrix_eq_zero_lem_168 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : towerBound → ZMod m} {X Y : towerBound → ℤ}
    {g : convexMeasureDef_312} {v : ℤ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (h : card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    ConvexMeasureNs1482 s (mvpolyPolyDef_42 E₁ E₂ v) (convex_measure_eq_lem_1760 g X) ∧ ConvexMeasureNs1482 s E₂ (convex_measure_eq_lem_1760 g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have core_arithmetic_lt_lem_330 : ∀ A : towerBound → Prop, (∀ ω, A ω → (E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ∨
      convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Y) ω ≠ (X ω + v * Y ω, Y ω)) → card_abs_prod_le_lem A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (convex_measure_le_lem_1206 hA).trans (by linarith)
  refine ⟨⟨convex_measure_eq_lem_7176 hE v, core_arithmetic_lt_lem_330 _ fun ω hω => ?_⟩, ⟨(convex_measure_iff_lem_102.1 hE).2.1, core_arithmetic_lt_lem_330 _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [convex_measure_eq_lem_1760, mvpoly_poly_eq_lem_28, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [mvpolyPolyDef_42, matrixLinearDef_666, convex_measure_eq_lem_1760, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem convex_measure_ne_lem_22 {C₀ : ℕ} {J ε : ℝ} {Q : PolynomialRingsNs922 C₀ J → Prop} (h : ConvexMeasureNs2124 ε Q) (hn : 0 < IsPrimeCardLePred C₀ J) :
    0 ≤ ε := by
  obtain ⟨schemes_curves_prop_lem_1272, hb, -⟩ := h
  have : (0 : ℝ) < IsPrimeCardLePred C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg schemes_curves_prop_lem_1272.card : (0 : ℝ) ≤ _)]

theorem convex_measure_le_lem_1508 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  simpa [norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 x y 0 0

theorem abs_le_lem_786 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) :
    |norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem abs_le_lem_2408 {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1) (y : FilteredRingGrading L) :
    dist y.matrix_linear_eq_lem_3254 y = |y.integrable_integral_eq_of_tendsto_lem| := by
  have h := FilteredRingGrading.convex_measure_le_lem_2794 hm y.matrix_linear_eq_lem_3254 y
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, dist_self, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure ConvexMeasureNs1968 (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  prop_fld_1486 : η / 2 ≤ absDef_16 η
  core_arithmetic_le_lem_3084 : absDef_16 η ≤ η
  exp_le_of_log_lem_10 : Real.exp (absDef_16 η) ≤ 1 + η
  convex_measure_le_lem_1784 : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : polynomial_rings_prop_lem_12 η l - lo η l ≤ (1 + η) * lo η l * absDef_16 η

theorem coreArithmeticDef_804 {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : ConvexMeasureNs1968 η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : absDef_16 η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have deriv_norm_integral_le_lem_2 := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at deriv_norm_integral_le_lem_2
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ absDef_16 η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [polynomial_rings_prop_lem_12, lo]
    nlinarith [mul_le_mul_of_nonneg_left deriv_norm_integral_le_lem_2 hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem convex_measure_le_lem_3912 : ∀ᶠ s : Sc in val_eq_lem_8, ConvexMeasureNs1968 s.IsConvexMeasureLePred s.lam := by
  filter_upwards [convex_measure_eventually_lem_10 3, convex_measure_eventually_lem_46 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.IsConvexMeasureLePred = s.t⁻¹ ^ 2 := rfl
  exact coreArithmeticDef_804 (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem convex_measure_le_lem_2142 : ∀ᶠ s : Sc in val_eq_lem_8, s.t⁻¹ / 2 ≤ √(absDef_16 s.IsConvexMeasureLePred) ∧ √(absDef_16 s.IsConvexMeasureLePred) ≤ s.t⁻¹ := by
  filter_upwards [convex_measure_le_lem_3912, convex_measure_eventually_lem_10 3] with s w ht
  have matrix_linear_exists_lem_1318 : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.IsConvexMeasureLePred = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.prop_fld_1486])
  · rw [← Real.sqrt_sq matrix_linear_exists_lem_1318, ← he]; exact Real.sqrt_le_sqrt w.core_arithmetic_le_lem_3084

theorem convex_measure_le_lem_2676 : ∀ᶠ s : Sc in val_eq_lem_8, 0 ≤ (1 + 3 / √s.t) * lo s.IsConvexMeasureLePred s.lam * absDef_16 s.IsConvexMeasureLePred ∧
    (1 + 3 / √s.t) * lo s.IsConvexMeasureLePred s.lam * absDef_16 s.IsConvexMeasureLePred ≤ s.lam := by
  filter_upwards [convex_measure_le_lem_3912, convex_measure_eventually_lem_10 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.IsConvexMeasureLePred ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.convex_measure_le_lem_1784, w.lo_le]
  have h_ne_zero_hyp_608 : 0 ≤ lo s.IsConvexMeasureLePred s.lam := by linarith [w.convex_measure_le_lem_1784]
  have hw0 : 0 ≤ absDef_16 s.IsConvexMeasureLePred := by linarith [w.prop_fld_1486, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.IsConvexMeasureLePred s.lam * absDef_16 s.IsConvexMeasureLePred ≤ 4 * s.lam * s.IsConvexMeasureLePred := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.core_arithmetic_le_lem_3084
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section PolynomialRingsNs2238
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n j : ℕ} {lam η α : ℝ}
  (T : TowerConstants W n lam η)

theorem convex_measure_lt_lem_374 (j : ℕ) : T.PolynomialRingsNs2238 j 1 = T.G (j + 1) := by
  funext E; simp [TowerConstants.PolynomialRingsNs2238, primeDef_64]

theorem convex_measure_lt_lem_284 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : ConvexMeasureStruct116 (T.PolynomialRingsNs2238 j α) :=
  T.convex_measure_prop_lem_406 j hj α hα

theorem convex_measure_le_lem_1298 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.PolynomialRingsNs2238 j α) (IsMvpolyPolyIdealEqZeroPred12 W) :=
  T.zmod_eq_lem_122 j hj α hα

theorem convex_measure_le_lem_390 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ absDef_16 η) {E} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (T.PolynomialRingsNs2238 j α E) ≤ √(n * absDef_16 η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).2.1.trans (by nlinarith))

theorem convex_measure_le_of_zmod_lem_48 (hj : j ≤ n) (hw : 0 ≤ absDef_16 η) {E} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (T.G j E) ≤ √(n * absDef_16 η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.prop_fld_1926 j hj E hE).1])

theorem convex_measure_eq_lem_4128 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : MatrixLinearNs1134 E) :
    dist (T.PolynomialRingsNs2238 j α E) (T.G (j + 1) E) = (1 - α) * √(absDef_16 η) := by
  rw [← Real.sqrt_sq dist_nonneg, TowerConstants.PolynomialRingsNs2238, (T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end PolynomialRingsNs2238

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
