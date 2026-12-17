module
public import Proofs.Finset.ExpLogFinsetDefs
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_9833
namespace AuxNs5281

theorem integrable_indicator_lem_5 {P Q : ℝ} (hP : 0 < P) :
    Integrable ((Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ)) := by
  have h : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Icc P Q) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hP hx.1)
    exact (continuousAt_const.div continuousAt_id hx0).continuousWithinAt
  exact h.integrable_indicator measurableSet_Icc

theorem integral_log_eq_lem_4 {P Q : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) :
    ∫ μ, (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ = Real.log Q - Real.log P := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hPQ, integral_one_div_of_pos hP (by linarith),
    Real.log_div (by linarith) (by linarith)]

theorem indicator_le_lem_7 {P Q : ℝ} (hP : 0 < P) (μ : ℝ) :
    0 ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [Set.indicator_apply]
  split_ifs with h
  · exact le_of_lt (one_div_pos.2 (lt_of_lt_of_le hP h.1))
  · exact le_rfl

theorem integrable_indicator_lem_2 (V : ℝ) : Integrable ((Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ))) := by
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 V) := continuousOn_const.integrableOn_Icc
  exact h.integrable_indicator measurableSet_Icc

theorem integral_indicator_eq_lem_4 {V : ℝ} (hV : 0 ≤ V) :
    ∫ μ, (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ = V := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hV,
    smul_eq_mul, mul_one, sub_zero]

theorem indicator_le_lem_4 (V μ : ℝ) : 0 ≤ (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) μ

theorem exp_indicator_lem (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    g.nnrealFinsetIndicatorDef_9 i₀ i₁ 0 μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator 1 μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp [aux_sym_6503.nnrealFinsetIndicatorDef_9]
  | succ n hn ih =>
    have hs : g.nnrealFinsetIndicatorDef_9 i₀ (n + 1) 0 μ = g.nnrealFinsetIndicatorDef_9 i₀ n 0 μ + (g.aux_sym_2084 n).indicator 1 μ := by
      simp only [aux_sym_6503.nnrealFinsetIndicatorDef_9]
      rw [Finset.sum_Ico_succ_top hn]
      simp
    have e1 : g.β * Real.exp (i₀ * g.η) ≤ g.β * Real.exp (n * g.η) := by
      have : (i₀ : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this g.fld_2681.le))
        g.fld_2271.le
    have e2 : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp ((n + 1 : ℕ) * g.η) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this g.fld_2681.le))
        g.fld_2271.le
    rw [hs, ih, aux_sym_6503.aux_sym_2084, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    have hu := congrFun (Set.indicator_union_of_disjoint
      (Set.Ioc_disjoint_Ioc_of_le (le_refl (g.β * Real.exp (n * g.η))) (a := g.β * Real.exp (i₀ * g.η))
        (d := g.β * Real.exp ((n + 1 : ℕ) * g.η))) (1 : ℝ → ℝ≥0)) μ
    rw [← hu, Set.Ioc_union_Ioc_eq_Ioc e1 e2]

theorem aux_le_lem_7842 {a I S : ℝ} (ha : a ≤ 1) (hI : I = 0 ∨ I = 1) (hS : S = 0 ∨ S = 1) (h_step_42568 : I ≤ a) :
    (a - S) ^ 2 ≤ (a - I) + |I - S| := by
  rcases hI with rfl | rfl <;> rcases hS with rfl | rfl <;> norm_num <;> nlinarith

theorem aux_le_lem_4150 {u U v V μ : ℝ} {c d : Prop} [Decidable c] [Decidable d] (h_step_25903 : u ≤ U) (h_step_699 : v ≤ V)
    (hc : c ↔ u ≤ μ ∧ μ < v) (hd : d ↔ U < μ ∧ μ ≤ V) :
    |(if c then (1 : ℝ) else 0) - (if d then 1 else 0)| ≤
      (if u ≤ μ ∧ μ ≤ U then 1 else 0) + (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by
  have h0 : (0 : ℝ) ≤ (if u ≤ μ ∧ μ ≤ U then 1 else 0) := by split_ifs <;> norm_num
  have h_step_51736 : (0 : ℝ) ≤ (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by split_ifs <;> norm_num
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
    have h_step_55998 : v ≤ μ := by
      by_contra hh
      push Not at hh
      exact h1 (hc.2 ⟨by linarith [h3.1], hh⟩)
    rw [if_pos (show v ≤ μ ∧ μ ≤ V from ⟨h_step_55998, h3.2⟩)]; norm_num; linarith
  · rw [if_neg h1, if_neg h2]; norm_num; linarith

theorem exp_log_iff_lem {β' h μ : ℝ} (hβ : 0 < β') (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β') / h⌋ ↔ β' * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ,
    mul_comm (Real.exp _)]

theorem exp_log_iff_lem_7 {β' h μ : ℝ} (hβ : 0 < β') (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    ⌊Real.log (μ / β') / h⌋ < s ↔ μ < β' * Real.exp (s * h) := by
  rw [← not_le, exp_log_iff_lem hβ hh hμ, not_le]

theorem exp_le_lem_119 {x : ℝ} (hx : x ≤ 1 / 10) : Real.exp x ≤ 10 / 9 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, Real.exp_pos (-x), mul_nonneg (Real.exp_pos x).le (by linarith : (0 : ℝ) ≤ Real.exp (-x) - 9 / 10)]

theorem exp_le_lem_222 {x : ℝ} (hx : -(1 / 10) ≤ x) : 9 / 10 ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

end AuxNs5281
end aux_sym_9833
