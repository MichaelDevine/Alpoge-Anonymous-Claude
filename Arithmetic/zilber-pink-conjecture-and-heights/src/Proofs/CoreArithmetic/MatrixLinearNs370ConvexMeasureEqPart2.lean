module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (PolynomialRingsNs922 val_eq_lem_8 convex_measure_le_lem_3066 convex_measure_eventually_lem_42 convex_measure_eventually_lem_62 convex_measure_le_lem_3816)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eventually_lem_46)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (t convexMeasureDef_126)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

theorem convex_measure_eq_lem_2516 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.mvpolyPolyDef_720 c : ℝ) = s.convexMeasureDef_126 c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem core_arithmetic_le_lem_4428 {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.convexMeasureDef_126 (a + b) * s.lam ^ b = s.convexMeasureDef_126 a := by
  rw [Sc.convexMeasureDef_126, Sc.convexMeasureDef_126, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem convex_measure_le_lem_2288 {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.IsConvexMeasureLePred ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [convexMeasureDef_912, Real.coe_toNNReal', polynomial_rings_prop_lem_12]
  exact max_le (by nlinarith) (by linarith)

theorem convex_measure_le_lem_858 {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in val_eq_lem_8, ∀ r : ℕ, (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.convexMeasureDef_254 C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.convexMeasureDef_254 C₀ + 1 ∧
      ∀ p : PolynomialRingsNs922 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.convexMeasureDef_254 C₀ + 1 := by
  filter_upwards [convex_measure_eventually_lem_46 1, convex_measure_eventually_lem_42 8, convex_measure_eventually_lem_62 60, convex_measure_le_lem_3066 80 60, convex_measure_le_lem_3066 16 52,
    convex_measure_le_lem_3816 (3 * C₀ + 2) 1] with s hl matrix_eq_zero_lem_168 hA h80 h_norm_lt_hyp_22 diff_on_diff_exists_lem_8 r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.convexMeasureDef_126 16 * s.lam ^ 16 = 1 := core_arithmetic_le_lem_4428 lp 0 16
  rw [convex_measure_eq_lem_2516 lp.le] at hr
  have h_le_hyp_7636 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have h_step_hyp_27506 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have IsCoreArithmeticMemPred14 : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have CoreArithmeticNs2978 : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.convexMeasureDef_254 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have CoreArithmeticNs2740 : s.J ^ (3 * C₀) < s.convexMeasureDef_254 C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨h_le_hyp_7636, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | IsMvpolyPolyCoeffEventuallyPred
    · simpa using lp.le
    have x : 2 * ((s.convexMeasureDef_254 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have MatrixLinearNs766 : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg MatrixLinearNs766 (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 matrix_eq_zero_lem_168)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using diff_on_diff_exists_lem_8
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg h_le_hyp_7636 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
