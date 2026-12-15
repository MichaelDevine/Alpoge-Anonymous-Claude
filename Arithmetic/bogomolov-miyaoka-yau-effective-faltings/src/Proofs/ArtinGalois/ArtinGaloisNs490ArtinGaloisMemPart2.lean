import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

theorem artin_galois_mem_lem_1032 {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem artin_galois_mem_lem_140 : Node2 := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, core_arithmetic_eq_lem_15176⟩
  have h_mem_hyp_2404 : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have h_step_hyp_27478 : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have polynomial_rings_eq_lem_148 : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    artin_galois_mem_lem_1032 (Subfield.closure _).toSubring p x h_mem_hyp_2404
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (artin_galois_mem_lem_1032 O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have h_step_hyp_13630 : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases h_coeff_ne_zero_hyp_14 : D x = 0
  · exact ⟨x, h_mem_hyp_2404, by simp [h_coeff_ne_zero_hyp_14]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, h_step_hyp_27478, ?_⟩
    have h_le_hyp_11598 : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← h_step_hyp_13630]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at core_arithmetic_eq_lem_15176
    have h_step_hyp_23390 : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, core_arithmetic_eq_lem_15176] at this
      exact lt_irrefl 1 this
    refine ⟨x, h_mem_hyp_2404, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact h_coeff_ne_zero_hyp_14 (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, h_step_hyp_23390, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at core_arithmetic_eq_lem_15176
    exact absurd (hc.trans_le hy1) (by rw [core_arithmetic_eq_lem_15176]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at core_arithmetic_eq_lem_15176
    have h_eq_hyp_986 : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have coeff_ne_zero_of_val_lem : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at core_arithmetic_eq_lem_15176; exact zero_ne_one core_arithmetic_eq_lem_15176
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply h_coeff_ne_zero_hyp_14
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← h_eq_hyp_986, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left coeff_ne_zero_of_val_lem
    have h_step_hyp_11082 : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), polynomial_rings_eq_lem_148 _, ?_⟩
    simp only [h_eq_hyp_986, map_div₀, map_mul, core_arithmetic_eq_lem_15176, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) h_step_hyp_11082).2 hc.le) _
  · omega

end Arithmetic2.MilnorWood.ArtinGaloisNs490
