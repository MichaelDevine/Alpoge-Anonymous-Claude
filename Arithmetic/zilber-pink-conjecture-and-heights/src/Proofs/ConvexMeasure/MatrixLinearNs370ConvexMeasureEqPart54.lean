module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart5

import Proofs.ConvexMeasure.MatrixLinearNs370ZmodNe10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (core_arithmetic_prop_lem_2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}
  [W.IsDense]

variable {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {G' q x : ConvexMeasureNs1340 W (j + 1)}

include h hG

theorem convex_measure_eq_lem_1794 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • convexMeasureDef_566 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (ConvexMeasureNs1798.matrix_linear_le_lem_282 (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem convex_measure_eq_lem_2882 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * absDef_16 η := by
  have i : ∫ μ, ((α • convexMeasureDef_566 η l) μ * (α' • convexMeasureDef_566 η l) μ : ℝ) ∂zmodDef_38 p =
      α * α' * absDef_16 η := by
    rw [← h.integral_eq_lem_82.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
  rw [(convex_measure_eq_lem_1794 h hG hG' hα).integral_eq_lem_164 h hG (convex_measure_eq_lem_1794 h hG hG' hα') hE, i]
  push_cast; ring

theorem log_sqrt_le_of_zmod_lem (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p ≤
      ∫ μ, (l / 8) ^ 2 * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.integral_eq_lem_82.1]; linarith [h.val_fld_3528, h.core_arithmetic_le_lem_3084.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.convex_measure_le_lem_36 μ
    rcases eq_zero_or_pos (IsSuppAbsLePred η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (IsSuppAbsLePred η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.val_fld_1200, h.sum_le_lem_8])
      simpa [convexMeasureDef_566, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.integral_eq_lem_82.1] at ψ
  have wpos : 0 ≤ absDef_16 η := by linarith [h.val_fld_3528, h.core_arithmetic_le_lem_3084.1]
  have sq : norm_integral_eq_of_measurable_lem (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.val_fld_1200, h.sum_le_lem_8]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.val_fld_3528, h.sum_le_lem_8]) a).trans_eq (by ring)
    have B : (j : ℝ) * absDef_16 η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.core_arithmetic_le_lem_3084.2.1, h.val_fld_1200]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← convex_measure_eq_zero_lem_266,
      hq.integral_eq_lem_164 h hG hq hE, ConvexMeasureNs878.convex_measure_eq_lem_292 h]
    nlinarith [h.sum_le_lem_8, ψ, h.core_arithmetic_le_lem_3084.2.1, h.val_fld_1200]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.sum_le_lem_8; positivity) sq

theorem measurable_exists_lem_12 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') (hx : x = convexMeasureDef_394 G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ coreArithmeticDef_804 η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.convex_measure_prop_lem_18 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [convexMeasureDef_566, coreArithmeticDef_804, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem zmod_eq_of_measurable_lem_6 (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : coreArithmeticDef_804 η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    ConvexMeasureConeNs14 (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l)
            (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.zmod_exists_of_measurable_lem h hG hS hA hx
  refine ⟨by simpa using (hx.convex_measure_eq_of_card_lem_6 h hG hE (zmodDef_28 p) (ConvexMeasureNs878.card_zmod_ne_lem_8 h).ge
    (ConvexMeasureNs878.zmod_ne_zero_lem_44 h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, convexMeasureDef_462, convexMeasureDef_462, hq'.convex_measure_mem_lem_14 h hG hq (ae_eq_refl _) (matrix_linear_prop_of_zmod_lem_22 hE _).1.computable_eq_lem_10]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282
