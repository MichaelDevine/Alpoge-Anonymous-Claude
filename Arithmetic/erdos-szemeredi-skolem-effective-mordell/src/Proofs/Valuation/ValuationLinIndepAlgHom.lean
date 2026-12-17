module
public import Proofs.NumberField.NumberFieldMvpolyPoly20
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
open Module

public theorem aux_sym_2436 : auxDef_855 := by
  intro F E K _ _ _ _ f O δ hfin aux_sym_8921 y hy
  classical
  have h_step_32633 : ¬ LinearIndependent F (fun i : Fin (δ + 1) => y ^ (i : ℕ)) := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at h_step_32633
  obtain ⟨c, hc, i0, aux_sym_8999⟩ := h_step_32633
  set a : Fin (δ + 1) → K := fun i => f (algebraMap F E (c i)) * f y ^ (i : ℕ) with ha
  have hsum : ∑ i, a i = 0 := by
    have := congrArg f hc
    simp only [map_sum, map_zero, Algebra.smul_def, map_mul, map_pow] at this
    exact this
  have hy0 : O.valuation (f y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 hy)
  have aux_sym_1515 : ∀ i, O.valuation (a i) = O.valuation (f (algebraMap F E (c i))) * O.valuation (f y) ^ (i : ℕ) :=
    fun i => by rw [ha, map_mul, map_pow]
  have key : ∀ p q : Fin (δ + 1), (p : ℕ) < q → O.valuation (a p) = O.valuation (a q) →
      O.valuation (a q) ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ c : F, c ≠ 0 ∧
        O.valuation (f y) ^ k = O.valuation (f (algebraMap F E c)) := by
    intro p q hpq aux_sym_6589 aux_sym_2439
    have h_step_9736 : c q ≠ 0 := fun h => aux_sym_2439 (by rw [aux_sym_1515, h]; simp)
    have hcp : c p ≠ 0 := fun h => aux_sym_2439 (by rw [← aux_sym_6589, aux_sym_1515, h]; simp)
    have h_step_38287 : O.valuation (f (algebraMap F E (c q))) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 ((_root_.map_ne_zero _).2 h_step_9736))
    refine ⟨q - p, by omega, by have := q.2; omega, c p / c q, div_ne_zero hcp h_step_9736, ?_⟩
    rw [aux_sym_1515, aux_sym_1515] at aux_sym_6589
    rw [map_div₀, map_div₀, map_div₀, eq_div_iff h_step_38287]
    apply mul_right_cancel₀ (pow_ne_zero (p : ℕ) hy0)
    rw [aux_sym_6589, mul_comm (O.valuation (f y) ^ (q - p : ℕ)), mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (a i))
    ⟨i0, Finset.mem_univ _⟩
  have hj0 : O.valuation (a j) ≠ 0 := by
    have h1 := hj i0 (Finset.mem_univ _)
    have h2 : O.valuation (a i0) ≠ 0 := by
      rw [aux_sym_1515]
      exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 ((_root_.map_ne_zero _).2 aux_sym_8999)))
        (pow_ne_zero _ hy0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hex : ∃ i, i ≠ j ∧ O.valuation (a i) = O.valuation (a j) := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have := Valuation.map_sum_eq_of_lt O.valuation (Finset.mem_univ j) fun i hi =>
      lt_of_le_of_ne (hj i (Finset.mem_univ _)) (aux_sym_8036 i (by simpa using hi))
    rw [hsum, map_zero] at this
    exact hj0 this.symm
  obtain ⟨i, hij, aux_sym_6589⟩ := hex
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact key i j h aux_sym_6589 hj0
  · exact key j i h aux_sym_6589.symm (aux_sym_6589 ▸ hj0)

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
