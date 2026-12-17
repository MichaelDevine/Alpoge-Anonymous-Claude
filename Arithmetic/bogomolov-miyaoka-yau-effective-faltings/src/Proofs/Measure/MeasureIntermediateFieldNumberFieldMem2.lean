import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

theorem aeval_mem_of_poly_subring_lem {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem aux_lem_3296 : AuxNs269 := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, aux_sym_6589⟩
  have h_step_31113 : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have h_step_24299 : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have aux_sym_446 : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    aeval_mem_of_poly_subring_lem (Subfield.closure _).toSubring p x h_step_31113
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (aeval_mem_of_poly_subring_lem O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have h_step_12033 : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases h_step_14152 : D x = 0
  · exact ⟨x, h_step_31113, by simp [h_step_14152]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, h_step_24299, ?_⟩
    have h_step_41701 : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← h_step_12033]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at aux_sym_6589
    have h_step_20705 : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, aux_sym_6589] at this
      exact lt_irrefl 1 this
    refine ⟨x, h_step_31113, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact h_step_14152 (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, h_step_20705, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at aux_sym_6589
    exact absurd (hc.trans_le hy1) (by rw [aux_sym_6589]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at aux_sym_6589
    have h_step_5815 : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have aux_sym_8036 : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at aux_sym_6589; exact zero_ne_one aux_sym_6589
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply h_step_14152
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← h_step_5815, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left aux_sym_8036
    have h_step_9735 : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), aux_sym_446 _, ?_⟩
    simp only [h_step_5815, map_div₀, map_mul, aux_sym_6589, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) h_step_9735).2 hc.le) _
  · omega

end aux_sym_5167.aux_sym_7962.AuxNs1254
