module

public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part2
import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open CoreArithmeticNs3666

theorem convex_measure_le_lem_1206 {A B B' : towerBound → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem core_arithmetic_eq_lem_12090 {Γ : Type} (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem convex_measure_eq_lem_7176 {m : ℕ} [NeZero m] {E₁ E₂ : towerBound → ZMod m} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (c : ℤ) : MatrixLinearNs1134 (mvpolyPolyDef_42 E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := convex_measure_iff_lem_102.1 h
  exact (Indep.wittSubspaceDef_454 h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem convex_measure_prop_of_zmod_lem_34 {s : Sc} {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} {g : convexMeasureDef_312} (h : ConvexMeasureNs1482 s E (convex_measure_eq_lem_1760 g V))
    (hV : Loc V) : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g⁻¹ E) V := by
  simpa only [core_arithmetic_eq_lem_12090] using h.convex_measure_eq_lem_1760 (hV.convex_measure_eq_lem_1760 g) g⁻¹

theorem convex_measure_prop_of_zmod_lem_120 {s : Sc} (matrix_eq_zero_lem_168 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : towerBound → ZMod m} {X Y : towerBound → ℤ} {g : convexMeasureDef_312} {v : ℤ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (h : card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    ConvexMeasureNs1482 s (mvpolyPolyDef_42 E₁ E₂ v) (convex_measure_eq_lem_1760 g X) ∧ ConvexMeasureNs1482 s E₂ (convex_measure_eq_lem_1760 g Y) := by
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ h_lt_hyp_1466.ne', one_mul]
  have key : ∀ B : towerBound → Prop, (∀ ω, E₁ ω = matrixLinearDef_666 m X ω → E₂ ω = matrixLinearDef_666 m Y ω → convex_measure_eq_lem_1760 g X ω = X ω + v * Y ω →
      convex_measure_eq_lem_1760 g Y ω = Y ω → ¬ B ω) → card_abs_prod_le_lem B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (convex_measure_le_lem_1206 fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_or, not_not, Prod.ext_iff] at coeff_ne_zero_of_val_lem
    exact hB ω coeff_ne_zero_of_val_lem.1.1 coeff_ne_zero_of_val_lem.1.2 coeff_ne_zero_of_val_lem.2.1 coeff_ne_zero_of_val_lem.2.2 hω
  refine ⟨⟨convex_measure_eq_lem_7176 hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (convex_measure_iff_lem_102.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [mvpolyPolyDef_42, matrixLinearDef_666, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [matrixLinearDef_666, h₂, h₄, not_not]

theorem convex_measure_ne_lem_22 {C₀ : ℕ} {J ε : ℝ} {Q : PolynomialRingsNs922 C₀ J → Prop} (h : ConvexMeasureNs2124 ε Q) (hn : 0 < IsPrimeCardLePred C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem convex_measure_le_lem_1508 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  simpa only [convex_measure_eq_lem_2852, norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 x y 0 0

theorem abs_le_lem_786 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : |norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem abs_le_lem_2408 {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1) (y : FilteredRingGrading L) : dist y.matrix_linear_eq_lem_3254 y = |y.integrable_integral_eq_of_tendsto_lem| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), FilteredRingGrading.convex_measure_le_lem_2794 hm, FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm]
  simp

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
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := ConvexMeasureNs1122.core_arithmetic_le_lem_3084 (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ absDef_16 η := by linarith
  have hhi : polynomial_rings_prop_lem_12 η l = lo η l * Real.exp (absDef_16 η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [absDef_16, Real.exp_log (by positivity), polynomial_rings_prop_lem_12, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have matrix_linear_eq_lem_5150 : Real.exp (absDef_16 η) - 1 ≤ Real.exp (absDef_16 η) * absDef_16 η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-absDef_16 η)) (Real.exp_pos (absDef_16 η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc polynomial_rings_prop_lem_12 η l - lo η l = lo η l * (Real.exp (absDef_16 η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * absDef_16 η) := by
        gcongr
        · linarith
        · exact matrix_linear_eq_lem_5150.trans (by gcongr)
    _ = _ := by ring

theorem convex_measure_le_lem_3912 : ∀ᶠ s : Sc in val_eq_lem_8, ConvexMeasureNs1968 s.IsConvexMeasureLePred s.lam := by
  filter_upwards [convex_measure_eventually_lem_10 3, convex_measure_eventually_lem_46 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine coreArithmeticDef_804 (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem convex_measure_le_lem_2142 : ∀ᶠ s : Sc in val_eq_lem_8, s.t⁻¹ / 2 ≤ √(absDef_16 s.IsConvexMeasureLePred) ∧ √(absDef_16 s.IsConvexMeasureLePred) ≤ s.t⁻¹ := by
  filter_upwards [convex_measure_le_lem_3912, convex_measure_eventually_lem_10 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.IsConvexMeasureLePred = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.core_arithmetic_le_lem_3084⟩⟩
  have := h.prop_fld_1486
  rw [e] at this ⊢
  nlinarith

theorem convex_measure_le_lem_2676 : ∀ᶠ s : Sc in val_eq_lem_8, 0 ≤ (1 + 3 / √s.t) * lo s.IsConvexMeasureLePred s.lam * absDef_16 s.IsConvexMeasureLePred ∧
    (1 + 3 / √s.t) * lo s.IsConvexMeasureLePred s.lam * absDef_16 s.IsConvexMeasureLePred ≤ s.lam := by
  filter_upwards [convex_measure_le_lem_3912, convex_measure_eventually_lem_10 1, convex_measure_eventually_lem_46 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.IsConvexMeasureLePred s.lam := by linarith [h.convex_measure_le_lem_1784]
  have h₄ : 0 ≤ absDef_16 s.IsConvexMeasureLePred := by linarith [h.prop_fld_1486, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.IsConvexMeasureLePred s.lam * absDef_16 s.IsConvexMeasureLePred ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.core_arithmetic_le_lem_3084, h.small]
    _ = s.lam := by ring

section PolynomialRingsNs2238
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstants W n lam η)

theorem convex_measure_lt_lem_374 (j : ℕ) : T.PolynomialRingsNs2238 j 1 = T.G (j + 1) := by
  funext E
  simp [TowerConstants.PolynomialRingsNs2238, primeDef_64]

theorem convex_measure_lt_lem_284 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : ConvexMeasureStruct116 (T.PolynomialRingsNs2238 j α) := T.convex_measure_prop_lem_406 j hj α hα
theorem convex_measure_le_lem_1298 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.PolynomialRingsNs2238 j α) (IsMvpolyPolyIdealEqZeroPred12 W) := T.zmod_eq_lem_122 j hj α hα

theorem convex_measure_le_lem_390 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ absDef_16 η) {E} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (T.PolynomialRingsNs2238 j α E) ≤ √(n * absDef_16 η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).2.1.trans (by gcongr))

theorem convex_measure_le_of_zmod_lem_48 (hj : j ≤ n) (hw : 0 ≤ absDef_16 η) {E} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (T.G j E) ≤ √(n * absDef_16 η) :=
  Real.le_sqrt_of_sq_le ((T.prop_fld_1926 j hj E hE).1.trans_le (by gcongr))

theorem convex_measure_eq_lem_4128 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : MatrixLinearNs1134 E) :
    dist (T.PolynomialRingsNs2238 j α E) (T.G (j + 1) E) = (1 - α) * √(absDef_16 η) := by
  have h := congrArg (√·) (T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [TowerConstants.PolynomialRingsNs2238, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end PolynomialRingsNs2238

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
