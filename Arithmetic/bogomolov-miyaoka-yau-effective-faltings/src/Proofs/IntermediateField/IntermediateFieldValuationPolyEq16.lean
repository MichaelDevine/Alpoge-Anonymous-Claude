import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.IntermediateFieldValuationNs15

open aux_sym_5167.AuxNs6225 aux_sym_5167.AuxNs6225.Val Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal

variable {k : Type} [Field k]

theorem poly_prod_eq_of_valuation_lem {β : Valuation k ℝ≥0} {c : k} {ρ : ℝ} (h : aux_decl_931 β c ρ) {s : ℕ}
    (b : Fin s → k) :
    aux_sym_3533 (aux_decl_53 β) (∏ j, (Polynomial.X - C (b j))) c ρ = ∏ j, max ρ (aux_decl_53 β (c - b j)) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using h.const 1
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul, h.lin, ih]

theorem aux_lem_2448 {s : ℕ} (b r : Fin s → k) (c : k) (h : ∑ i, r i = 0) :
    aux_sym_4111 b (fun i => r i * (b i - c)) = (Polynomial.X - C c) * aux_sym_4111 b r := by
  have key : ∀ i, (Polynomial.X - C c) *
      (C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))) =
      C (r i) * ∏ j, (Polynomial.X - C (b j)) +
        C (r i * (b i - c)) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j)) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - C (b j)) (Finset.mem_univ i)]
    simp only [map_mul, map_sub]
    ring
  rw [aux_sym_4111, aux_sym_4111, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i, C (r i) = C (∑ i, r i) from (map_sum C _ _).symm,
    h, map_zero, zero_mul, zero_add]

end aux_sym_5167.AuxNs6225.Val.IntermediateFieldValuationNs15

namespace aux_sym_5167.AuxNs6225.Val

open IntermediateFieldValuationNs15 Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal

open scoped Classical in
theorem aux_lem_15839 : auxDef_13938 := by
  intro hPL h_step_12883 hRS h_step_41530 h_step_38737 k K _ _ _ _ X s b hb β η hη c ρ hρ
  have h_step_32314 := hPL k β c ρ hρ
  obtain ⟨-, -, aux_sym_8921, -⟩ := h_step_12883 k K X s b hb
  obtain ⟨hsum, -⟩ := hRS k K X s b hb η hη
  obtain ⟨-, -, aux_sym_6778, -⟩ := h_step_41530 k K X s b hb η hη
  set r : Fin s → k := fun i => aux_sym_4713 X (b i) η with hr
  set P : ℝ := ∏ j, max ρ (aux_decl_53 β (c - b j)) with h_step_45036
  set G : ℝ := aux_sym_3533 (aux_decl_53 β) (aux_sym_4111 b r) c ρ with hG
  have hP : 0 < P := Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  have h0 : G * P ≤ ⨆ i : Fin (aux_sym_377 X), aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((η * aux_sym_310 X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ)) := by
    have := le_ciSup (f := fun i : Fin (aux_sym_377 X) =>
      aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((η * aux_sym_310 X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) (Set.finite_range _).bddAbove ⟨0, aux_sym_8921⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, pow_one] at this
    rwa [aux_sym_6778, h_step_32314.mul, poly_prod_eq_of_valuation_lem h_step_32314] at this
  have hgs : G * ρ ^ 2 / P ≤ aux_sym_7356 (aux_decl_53 β) X b 2 η c ρ := by
    have e : G * ρ ^ 2 / P = G * P * (ρ / P) ^ 2 := by field_simp
    rw [e, aux_sym_7356]
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have hM := h_step_38737 k β s b r c ρ hρ
  constructor
  · calc (β (∑ i with β (b i - c) < ρ, r i) : ℝ) * ρ
        = (β (∑ i with β (b i - c) < ρ, r i) * P) * ρ / P := by field_simp
      _ ≤ (ρ * G) * ρ / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact mul_le_mul_of_nonneg_right hM hρ.le
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs
  · have hM' := h_step_38737 k β s b (fun i => r i * (b i - c)) c ρ hρ
    rw [aux_lem_2448 b r c hsum, h_step_32314.mul, h_step_32314.lin, sub_self, map_zero, NNReal.coe_zero,
      max_eq_left hρ.le] at hM'
    calc (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) : ℝ)
        = (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) * P) / P := by field_simp
      _ ≤ (ρ * (ρ * G)) / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact hM'
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs

end aux_sym_5167.AuxNs6225.Val
