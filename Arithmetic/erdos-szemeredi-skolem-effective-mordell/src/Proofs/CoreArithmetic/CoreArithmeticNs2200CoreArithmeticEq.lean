module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1822

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
open CoreArithmeticNs3666 CoreArithmeticNs3634
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ} {η l : ℝ}

theorem core_arithmetic_eq_of_zmod_lem_158 (x y : ConvexMeasureNs1340 W n) {α : ℝ} (hα : 0 ≤ α) (E : towerBound → ZMod (p ^ n)) :
    primeDef_64 α (x E) (y E) = coreArithmeticDef_1216 x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [primeDef_64, coreArithmeticDef_1216, Real.toNNReal_coe]
  rfl
theorem zmod_exists_lem_20 (x y : ConvexMeasureNs1340 W n) : coreArithmeticDef_1216 x y 1 = y := funext fun E => by simp [coreArithmeticDef_1216]

theorem core_arithmetic_le_lem_1182 {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ∃ E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') :=
  let ⟨E', u, ind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) hE.1
  ⟨E', convex_measure_iff_lem_102.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : ConvexMeasureNs90 W}
theorem core_arithmetic_eq_lem_18658 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) : ConvexMeasureExactNs2 (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 (Empty → ZMod p) ∅
  simpa [core_arithmetic_prop_lem_1546] using D.convex_measure_prop_lem_1822 hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem convex_measure_eq_lem_6354 {x y : ConvexMeasureNs1340 W n} (hx : ConvexMeasureStruct116 x) (hy : Eqv y) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (s : ℤ) : norm_integral_eq_of_measurable_lem (x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂) ^ 2 = norm_integral_eq_of_measurable_lem (x E₁) ^ 2 + norm_integral_eq_of_measurable_lem (y E₂) ^ 2 := by
  obtain ⟨u₁, tensorLiouvilleDef_56, ind⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE s)
  rw [convex_measure_le_lem_3988, convex_measure_eq_zero_lem_192 ind (hx.coreArithmeticDef_824 _ u₁) (hx.eqv.polynomial_rings_exists_lem u₁) (hy.polynomial_rings_exists_lem tensorLiouvilleDef_56),
    core_arithmetic_eq_lem_25186 hx.eqv u₁ (convex_measure_iff_lem_102.1 hE).1, mul_zero, add_zero]

variable (T : CoreArithmeticNs106 D n η l) {j : ℕ}

theorem abs_eq_of_zmod_lem_2 (hp : 3 ≤ p) (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureExactNs2 (T.G j E) := by
  obtain _ | j := j
  · exact T.convex_measure_eq_zero_lem_32 E ▸ core_arithmetic_eq_lem_18658 D hp
  · obtain ⟨E', h_exp_le_hyp_114⟩ := core_arithmetic_le_lem_1182 hE
    exact zmod_exists_lem_20 (T.G j) (T.G (j + 1)) ▸ (T.convex_measure_prop_lem_1822 j hj 1 le_rfl E E' h_exp_le_hyp_114).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem core_arithmetic_le_of_zmod_lem_14 (h : ConvexMeasureNs1122 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureExactNs2 (primeDef_64 α (T.G j E) (T.G (j + 1) E)) ∧ norm_integral_eq_of_measurable_lem (primeDef_64 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * absDef_16 η ∧
      dist (primeDef_64 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * absDef_16 η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]
  obtain ⟨E', h_exp_le_hyp_114⟩ := core_arithmetic_le_lem_1182 hE
  have self := T.convex_measure_eq_lem_6164 j hj _ le _ le E hE
  have top := T.convex_measure_eq_lem_6164 j hj _ le 1 le_rfl E hE
  rw [convex_measure_eq_zero_lem_266, Real.coe_toNNReal _ hα.1] at self
  rw [zmod_exists_lem_20, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1, abs_le_lem_16, self, top, (T.convex_measure_eq_lem_2468 (j + 1) hj E hE).2]
  refine ⟨(T.convex_measure_prop_lem_1822 j hj _ le E E' h_exp_le_hyp_114).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
include hE

omit [W.IsDense] in
theorem core_arithmetic_prop_lem_3838 (hp : 7 ≤ p) {r : ConvexMeasureNs1340 W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6
    ConvexMeasureConeNs14 u ∧ core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) u = T.q j (mvpolyPolyDef_42 E₁ E₂ 6) ⊞₂ convexMeasureDef_912 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : towerBound → Δ) (y : Fin 3 → W.M.F), Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z → (∀ v, ConvexMeasureConeNs2 Z (y v)) →
      IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6 := by
  intro x u
  have shift : CombinatoricsGraphNs282 r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.convex_measure_eq_of_zmod_lem_124 j hj, T.prop_fld_660 j hj]
  have label : ∀ v, convexMeasureDef_462 (ConvexMeasureNs1340.mul l.toNNReal r) (ConvexMeasureNs1340.mul l.toNNReal (T.G j)) E₁ E₂ (coreArithmeticDef_22 p (convexMeasureDef_106 v)) = x v := fun v =>
    (shift.smul l.toNNReal).core_arithmetic_eq_of_zmod_lem_110 hE _
  have complex_analytic_ne_zero_lem_6 : coreArithmeticDef_22 p 6 = (6 : ZMod p) := by simp [coreArithmeticDef_22]
  obtain ⟨split, coreArithmeticDef_824, cut⟩ := T.convex_measure_prop_lem_1452 j hj r hr E₁ E₂ hE
  have hu := combinatorics_graph_eq_of_zmod_lem_4 label 6
  refine ⟨?_, ?_, fun Z y IsConvexMeasureExistsPred82 hy => ?_⟩
  · rwa [← combinatorics_graph_eq_lem_990, ← complex_analytic_ne_zero_lem_6, ← hu] at coreArithmeticDef_824
  · rwa [← combinatorics_graph_eq_lem_990, ← complex_analytic_ne_zero_lem_6, ← hu, CombinatoricsGraphNs282.core_arithmetic_eq_of_zmod_lem_110 (T.prop_fld_2078 j hj) hE] at cut
  · have ext := (inj_eq_lem_146 (inj_zmod_lt_lem hp)).extend_apply y fun _ => 0
    rw [combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), combinatorics_graph_eq_of_zmod_lem_4 ext]
    refine (split Z _ _ _ IsConvexMeasureExistsPred82 fun v core_arithmetic_eq_lem_15176 => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, coreArithmeticDef_22 p (convexMeasureDef_106 i) = v := by simpa [convexMeasureDef_14] using core_arithmetic_eq_lem_15176
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem core_arithmetic_prop_of_exp_lem_12 (h : ConvexMeasureNs1122 p η l) {α : ℝ} (hα : 2 * Real.exp (absDef_16 η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      zmodDef_76 η l • (primeDef_64 α (T.G j (mvpolyPolyDef_42 E₁ E₂ (c v))) (T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * norm_integral_eq_of_measurable_lem (x v)) ^ 2 - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p c x s) ^ 2 ≤ 2 * k * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)) ∧
    dist (((k : ℝ≥0) * zmodDef_76 η l)⁻¹ • IsConvexMeasureExistsPred82 p c x s)
      (primeDef_64 (α - 1 / k) (T.G j (mvpolyPolyDef_42 E₁ E₂ s)) (T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ s)) ⊞₂
        primeDef_64 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * absDef_16 η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have h_le_hyp_13120 : 0 ≤ lo η l := mul_nonneg (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_1200])
  have h_le_hyp_3614 : lo η l ≤ polynomial_rings_prop_lem_12 η l := by rw [lo, polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528, h.sqrtNormIntegralDef]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ absDef_16 η by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨convex_measure_eq_lem_1910, -, -⟩ := T.convex_measure_prop_lem_406 j hj α le
  have low := T.convex_measure_le_lem_3974 j hj.le
  have label : ∀ t, convexMeasureDef_462 (coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (coreArithmeticDef_22 p t) =
      coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α (mvpolyPolyDef_42 E₁ E₂ t) ⊞₂ T.G j E₂ := CombinatoricsGraphNs282.core_arithmetic_eq_of_zmod_lem_110 (T.convex_measure_eq_lem_5984 j hj α le) hE
  have hx : ∀ v, x v = zmodDef_76 η l • (coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α (mvpolyPolyDef_42 E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, core_arithmetic_eq_of_zmod_lem_158 _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, sum_ne_zero_of_abs_lem⟩ := T.convex_measure_prop_of_exp_card_lem_6 j hj α le (convexMeasureDef_14 p c) E₁ E₂ (coreArithmeticDef_22 p s) hE
    (by rw [card_zmod_eq_lem_24 hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← combinatorics_graph_eq_of_zmod_lem_4 (z := x) fun v => by rw [hx, label]; rfl, card_zmod_eq_lem_24 hc] at norm sum_ne_zero_of_abs_lem
  refine ⟨fun v => ?_, ?_⟩
  · have statement_type_bridge : norm_integral_eq_of_measurable_lem (x v) ^ 2 = norm_integral_eq_of_measurable_lem ((lo η l).toNNReal •
        convexMeasureDef_462 (coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (coreArithmeticDef_22 p s)) ^ 2 := by
      rw [hx, label, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, mul_pow, mul_pow, convex_measure_eq_lem_6354 convex_measure_eq_lem_1910 low.eqv hE, convex_measure_eq_lem_6354 convex_measure_eq_lem_1910 low.eqv hE, zmodDef_76]
    have abelian_heights_eq_lem_3072 : 0 ≤ 2 * k * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) := by have := sub_nonneg.2 h_le_hyp_3614; positivity
    rw [mul_pow, statement_type_bridge, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ abelian_heights_eq_lem_3072, pow_le_pow_left₀ h_le_hyp_13120 h_le_hyp_3614 2]
  · obtain ⟨h_step_hyp_25982, -, -⟩ := T.convex_measure_prop_lem_406 j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨h_step_hyp_45100, -, above⟩ := T.convex_measure_prop_lem_406 j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := CombinatoricsGraphNs282.trans (T.convex_measure_eq_lem_5984 j hj _ (tsub_le_self.trans le)) h_step_hyp_25982.eqv low h_step_hyp_45100.eqv above
    rw [shift.core_arithmetic_eq_of_zmod_lem_110 hE] at sum_ne_zero_of_abs_lem
    rwa [coe_inv, ← NNReal.coe_sub inv', core_arithmetic_eq_of_zmod_lem_158 _ _ (NNReal.coe_nonneg _), core_arithmetic_eq_of_zmod_lem_158 _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem core_arithmetic_le_lem_6334 (s : ℤ) : dist (IsConvexMeasureExistsPred82 p c (fun v => T.q j (mvpolyPolyDef_42 E₁ E₂ (c v)) ⊞₂ convexMeasureDef_912 η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ convexMeasureDef_912 η l • T.G j E₂)) ≤ 7 * l * √(absDef_16 η) := by
  have label := CombinatoricsGraphNs282.core_arithmetic_eq_of_zmod_lem_110 (y := ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j)) (T.prop_fld_2078 j hj) hE
  have sum_ne_zero_of_abs_lem := T.convex_measure_prop_of_card_zmod_lem_12 j hj (convexMeasureDef_14 p c) E₁ E₂ (coreArithmeticDef_22 p s) hE ((card_zmod_eq_lem_24 hc).symm ▸ hk)
  dsimp only at sum_ne_zero_of_abs_lem
  rwa [← combinatorics_graph_eq_of_zmod_lem_4 fun v => label (c v), card_zmod_eq_lem_24 hc, label] at sum_ne_zero_of_abs_lem

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
