import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Measure.MeasureIntegralComplexEq13
import Proofs.Measure.MeasureIntegralComplexNeZero

namespace AuxNs288
namespace Core
namespace AuxNs147

open Complex Filter Topology MeasureTheory

private lemma finset_sum_eq_lem_20 (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    ring

private lemma finset_sum_le_lem_94 (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 := by
  rw [finset_sum_eq_lem_20]
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma sum_le_lem_342 (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      ∑' k : ℕ, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
  have hnn : ∀ k : ℕ, 0 ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k => by positivity
  have aux_sym_11019 : ∀ n : ℕ, ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
    intro n
    have h := finset_sum_le_lem_94 n
    have : ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        x * ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    nlinarith
  exact ⟨summable_of_sum_range_le hnn aux_sym_11019, Real.tsum_le_of_sum_range_le hnn aux_sym_11019⟩

private lemma complex_norm_le_lem_123 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) :
    ‖integralComplexDef_3 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set t : ℝ := 2 * ((k : ℝ) + 1) + r with h_step_26333
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht : 2 ≤ t := by rw [h_step_26333]; linarith
  have hs : (-(2 * (((k + 1 : ℕ)) : ℂ) + r)) = -((t : ℝ) : ℂ) := by
    rw [h_step_26333]; push_cast; ring
  rw [hs]
  have h0 : -((t : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; linarith
  have h1 : -((t : ℝ) : ℂ) ≠ -1 := by
    intro h
    have h' : ((t : ℝ) : ℂ) = 1 := neg_inj.mp h
    rw [Complex.ofReal_eq_one] at h'
    linarith
  rw [complex_eq_lem_291 x hx _ h0 h1]
  have he : -((t : ℝ) : ℂ) + 1 = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have h_step_53852 : (2 : ℂ) ^ (((1 - t : ℝ)) : ℂ) = (((2 : ℝ) ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hxc : (x : ℂ) ^ (((1 - t : ℝ)) : ℂ) = ((x ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ x)]
  rw [he, h_step_53852, hxc]
  set a : ℝ := (2 : ℝ) ^ (1 - t) with h_step_6211
  set b : ℝ := x ^ (1 - t) with h_step_42297
  have h_step_38824 : (((x : ℂ) - 2) - ((x : ℂ) - 1) * (a : ℂ) + (b : ℂ)) / (-((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ))
      = ((((x - 2) - (x - 1) * a + b) / (t * (t - 1)) : ℝ) : ℂ) := by
    push_cast
    have htc : ((t : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; linarith
    have h_step_8346 : ((t : ℝ) : ℂ) - 1 ≠ 0 := by
      intro h
      have : ((t : ℝ) : ℂ) = 1 := by linear_combination h
      rw [Complex.ofReal_eq_one] at this
      linarith
    have h_step_25057 : (1 : ℂ) - ((t : ℝ) : ℂ) ≠ 0 := by
      intro h; exact h_step_8346 (by linear_combination -h)
    field_simp
    ring
  rw [h_step_38824, Complex.norm_real, Real.norm_eq_abs]
  have ha0 : 0 ≤ a := by rw [h_step_6211]; positivity
  have aux_sym_989 : 0 ≤ b := by rw [h_step_42297]; exact Real.rpow_nonneg (by linarith) _
  have aux_sym_4153 : a ≤ 1 := by
    rw [h_step_6211]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hb1 : b ≤ 1 := by
    rw [h_step_42297]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hD : 0 < t * (t - 1) := by nlinarith
  have hE : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have h_step_10826 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ t * (t - 1) := by rw [h_step_26333]; nlinarith
  have hN : |(x - 2) - (x - 1) * a + b| ≤ x := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_div, abs_of_pos hD]
  exact div_le_div₀ (by linarith) hN hE h_step_10826

private lemma complex_norm_le_lem_47 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖integralComplexDef_3 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) ∧
      ∑' k : ℕ, ‖integralComplexDef_3 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x := by
  obtain ⟨hs, hle⟩ := sum_le_lem_342 x (by linarith)
  have hs' : Summable (fun k : ℕ => ‖integralComplexDef_3 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (complex_norm_le_lem_123 x hx r hr) hs
  refine ⟨hs', le_trans ?_ hle⟩
  exact Summable.tsum_le_tsum (complex_norm_le_lem_123 x hx r hr) hs' hs

theorem complex_norm_lem_15 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖integralComplexDef_3 x (-(2 * (k : ℂ) + r))‖) := by
  have h := (complex_norm_le_lem_47 x hx r hr).1
  exact (summable_nat_add_iff 1).mp h

theorem complex_norm_le_lem_144 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  have h_step_45126 := complex_norm_le_lem_47 x hx 0 (by norm_num)
  simp only [Nat.cast_zero, add_zero] at h_step_45126
  have hS : Summable (fun k : ℕ => integralComplexDef_3 x (-(2 * (k : ℂ)))) := by
    have h := complex_norm_lem_15 x hx 0 (by norm_num)
    simp only [Nat.cast_zero, add_zero] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, neg_zero]
  have h0 : ‖integralComplexDef_3 x 0‖ ≤ x * Real.log x := by
    rw [log_eq_lem_82 x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨a, b, _, _⟩ := log_le_lem_807 x hx
    constructor <;> nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  have h1 : ‖∑' k : ℕ, integralComplexDef_3 x (-(2 * (((k + 1 : ℕ)) : ℂ)))‖ ≤ x :=
    (norm_tsum_le_tsum_norm h_step_45126.1).trans h_step_45126.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

theorem complex_norm_le_lem_167 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  have h_step_45126 := complex_norm_le_lem_47 x hx 1 le_rfl
  simp only [Nat.cast_one] at h_step_45126
  have hS : Summable (fun k : ℕ => integralComplexDef_3 x (-(2 * (k : ℂ) + 1))) := by
    have h := complex_norm_lem_15 x hx 1 le_rfl
    simp only [Nat.cast_one] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h0 : ‖integralComplexDef_3 x (-1)‖ ≤ x := by
    rw [log_eq_lem_50 x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨_, _, a, b⟩ := log_le_lem_807 x hx
    constructor <;> linarith
  have h1 : ‖∑' k : ℕ, integralComplexDef_3 x (-(2 * (((k + 1 : ℕ)) : ℂ) + 1))‖ ≤ x :=
    (norm_tsum_le_tsum_norm h_step_45126.1).trans h_step_45126.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

end AuxNs147
end Core
end AuxNs288
