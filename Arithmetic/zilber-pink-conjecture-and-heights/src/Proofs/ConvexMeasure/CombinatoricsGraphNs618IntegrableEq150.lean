module
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureNs466
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1694

theorem integrable_eq_lem_150 {P Q : ℝ} (hP : 0 < P) :
    Integrable ((Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ)) := by
  have h : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Icc P Q) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hP hx.1)
    exact (continuousAt_const.div continuousAt_id hx0).continuousWithinAt
  exact h.integrable_indicator measurableSet_Icc

theorem log_integral_eq_lem_18 {P Q : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) :
    ∫ μ, (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ = Real.log Q - Real.log P := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hPQ, integral_one_div_of_pos hP (by linarith),
    Real.log_div (by linarith) (by linarith)]

theorem convex_measure_le_lem_2830 {P Q : ℝ} (hP : 0 < P) (μ : ℝ) :
    0 ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [Set.indicator_apply]
  split_ifs with h
  · exact le_of_lt (one_div_pos.2 (lt_of_lt_of_le hP h.1))
  · exact le_rfl

theorem integrable_eq_lem_48 (V : ℝ) : Integrable ((Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ))) := by
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 V) := continuousOn_const.integrableOn_Icc
  exact h.integrable_indicator measurableSet_Icc

theorem integral_eq_lem_188 {V : ℝ} (hV : 0 ≤ V) :
    ∫ μ, (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ = V := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hV,
    smul_eq_mul, mul_one, sub_zero]

theorem exp_le_lem_242 (V μ : ℝ) : 0 ≤ (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) μ

theorem exp_eq_lem_96 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    g.sumDef_520 i₀ i₁ 0 μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator 1 μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp [CoreArithmeticNs2422.sumDef_520]
  | succ n hn ih =>
    have hs : g.sumDef_520 i₀ (n + 1) 0 μ = g.sumDef_520 i₀ n 0 μ + (g.absDef_114 n).indicator 1 μ := by
      simp only [CoreArithmeticNs2422.sumDef_520]
      rw [Finset.sum_Ico_succ_top hn]
      simp
    have e1 : g.β * Real.exp (i₀ * g.η) ≤ g.β * Real.exp (n * g.η) := by
      have : (i₀ : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this g.val_fld_6058.le))
        g.val_fld_5168.le
    have e2 : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp ((n + 1 : ℕ) * g.η) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this g.val_fld_6058.le))
        g.val_fld_5168.le
    rw [hs, ih, CoreArithmeticNs2422.absDef_114, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    have hu := congrFun (Set.indicator_union_of_disjoint
      (Set.Ioc_disjoint_Ioc_of_le (le_refl (g.β * Real.exp (n * g.η))) (a := g.β * Real.exp (i₀ * g.η))
        (d := g.β * Real.exp ((n + 1 : ℕ) * g.η))) (1 : ℝ → ℝ≥0)) μ
    rw [← hu, Set.Ioc_union_Ioc_eq_Ioc e1 e2]

theorem abs_le_lem_1794 {a I S : ℝ} (ha : a ≤ 1) (hI : I = 0 ∨ I = 1) (hS : S = 0 ∨ S = 1) (h_integrable_hyp_130 : I ≤ a) :
    (a - S) ^ 2 ≤ (a - I) + |I - S| := by
  rcases hI with rfl | rfl <;> rcases hS with rfl | rfl <;> norm_num <;> nlinarith

theorem abs_le_lem_930 {u U v V μ : ℝ} {c d : Prop} [Decidable c] [Decidable d] (h_eq_hyp_4496 : u ≤ U) (h_mem_hyp_68 : v ≤ V)
    (hc : c ↔ u ≤ μ ∧ μ < v) (hd : d ↔ U < μ ∧ μ ≤ V) :
    |(if c then (1 : ℝ) else 0) - (if d then 1 else 0)| ≤
      (if u ≤ μ ∧ μ ≤ U then 1 else 0) + (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by
  have h0 : (0 : ℝ) ≤ (if u ≤ μ ∧ μ ≤ U then 1 else 0) := by split_ifs <;> norm_num
  have h_deriv_hyp_28 : (0 : ℝ) ≤ (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by split_ifs <;> norm_num
  by_cases h1 : c <;> by_cases h2 : d
  · rw [if_pos h1, if_pos h2]; norm_num; linarith
  · rw [if_pos h1, if_neg h2]
    have h3 := hc.1 h1
    have hμU : μ ≤ U := by
      by_contra hh
      push Not at hh
      exact h2 (hd.2 ⟨hh, by linarith [h3.2]⟩)
    rw [if_pos ⟨h3.1, hμU⟩]; norm_num; linarith
  · rw [if_neg h1, if_pos h2]
    have h3 := hd.1 h2
    have h_step_hyp_63228 : v ≤ μ := by
      by_contra hh
      push Not at hh
      exact h1 (hc.2 ⟨by linarith [h3.1], hh⟩)
    rw [if_pos (show v ≤ μ ∧ μ ≤ V from ⟨h_step_hyp_63228, h3.2⟩)]; norm_num; linarith
  · rw [if_neg h1, if_neg h2]; norm_num; linarith

theorem log_exp_iff_lem {β' h μ : ℝ} (hβ : 0 < β') (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β') / h⌋ ↔ β' * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ,
    mul_comm (Real.exp _)]

theorem log_exp_iff_lem_12 {β' h μ : ℝ} (hβ : 0 < β') (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    ⌊Real.log (μ / β') / h⌋ < s ↔ μ < β' * Real.exp (s * h) := by
  rw [← not_le, log_exp_iff_lem hβ hh hμ, not_le]

theorem exp_le_lem_228 {x : ℝ} (hx : x ≤ 1 / 10) : Real.exp x ≤ 10 / 9 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, Real.exp_pos (-x), mul_nonneg (Real.exp_pos x).le (by linarith : (0 : ℝ) ≤ Real.exp (-x) - 9 / 10)]

theorem exp_le_lem_434 {x : ℝ} (hx : -(1 / 10) ≤ x) : 9 / 10 ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

end ConvexMeasureNs1694
end AnalyticZeroFree
