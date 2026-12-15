module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart9
import Proofs.ConvexMeasure.ConvexMeasureNs878ZmodNe10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} [W.IsDense]

private theorem integral_le_lem_56 (μ : ℝ) : (convexMeasureDef_566 η l μ * convexMeasureDef_566 η l μ : ℝ) = convexMeasureDef_566 η l μ := by
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
private theorem integral_le_lem_62 (D : ConvexMeasureNs90 W) (h : ConvexMeasureNs1122 p η l) :
    ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p ≤ (η * l / 2) ^ 2 * absDef_16 η := by
  have m := D.log_eq_zero_lem_28
  rw [D.convex_measure_eq_lem_2316 (by have := h.val_fld_5902; omega)] at m
  have := m.1
  rw [← h.integral_eq_lem_82.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((convex_measure_eq_lem_6614 η l).integrable_supp_eq_lem m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.convex_measure_le_lem_36 μ
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · simpa [convexMeasureDef_566, hμ, sq] using mul_self_le_mul_self (IsSuppAbsLePred η l μ).2 le
  · simp [convexMeasureDef_566, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {G' q x : ConvexMeasureNs1340 W (j + 1)}
include h hG
theorem convex_measure_eq_lem_1794 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • convexMeasureDef_566 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.matrix_linear_le_lem_282 h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem convex_measure_eq_lem_2882 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * absDef_16 η := by
  have prod : ∀ μ, ((α • convexMeasureDef_566 η l) μ * (α' • convexMeasureDef_566 η l) μ : ℝ) = α * α' * convexMeasureDef_566 η l μ := fun μ => by
    rw [← integral_le_lem_56 μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(convex_measure_eq_lem_1794 h hG hG' hα).integral_eq_lem_164 h hG (convex_measure_eq_lem_1794 h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.integral_eq_lem_82.1]
  push_cast
  ring
theorem log_sqrt_le_of_zmod_lem (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.sqrtNormIntegralDef]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]
  have w₁ : absDef_16 η ≤ 1 := by linarith [h.core_arithmetic_le_lem_3084.2.1, h.val_fld_1200]
  have R : (PolynomialRingsNs1156 η l * PolynomialRingsNs1156 η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (PolynomialRingsNs1156 η l).2 (by rw [ConvexMeasureNs878.convex_measure_eq_lem_292 h]; nlinarith [h.val_fld_1200])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.val_fld_3528; positivity) (by nlinarith [h.val_fld_1200]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← convex_measure_eq_zero_lem_266, hq.integral_eq_lem_164 h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((integral_le_lem_62 D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem measurable_exists_lem_12 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') (hx : x = convexMeasureDef_394 G ∨ x = G') : ∃ S, MeasurableSet S ∧ coreArithmeticDef_804 η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.convex_measure_prop_lem_18 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨coreArithmeticDef_804 η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
theorem zmod_eq_of_measurable_lem_6 (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : coreArithmeticDef_804 η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    ConvexMeasureConeNs14 (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.zmod_exists_of_measurable_lem h hG hS hA hx
  refine ⟨by simpa using (hx.convex_measure_eq_of_card_lem_6 h hG hE _ (ConvexMeasureNs878.card_zmod_ne_lem_8 h).ge (ConvexMeasureNs878.zmod_ne_zero_lem_44 h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [convexMeasureDef_462, convexMeasureDef_462, hq'.convex_measure_mem_lem_14 h hG hq .rfl (matrix_linear_prop_of_zmod_lem_22 hE _).1.computable_eq_lem_10]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
